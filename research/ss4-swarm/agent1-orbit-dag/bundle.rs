// Bundle the arithmetic replay source and its cover data for offline checking.
fn main() {
    let plan = include_str!("SS4-rank25.plan");
    assert!(!plan.contains("\"#"));
    let top = include_str!("top.rs")
        .replace(",env,fs", "")
        .replace(", env, fs", "")
        .replace("    env, fs,", "");
    let spans = include_str!("spans.rs");
    let source = include_str!("fresh.rs")
        .replace("include!(\"top.rs\");", &top)
        .replace("mod spans;", &format!("mod spans {{\n{spans}\n}}"))
        .replace("use std::io::Write;", "")
        .replace("fn data(path:&str)", "fn data()")
        .replace("fn data(path: &str)", "fn data()")
        .replace("fs::read_to_string(path).unwrap().lines()", "PLAN.lines()")
        .replace("&data(&path)", "&data()");
    let mut bundled = String::from(
        "// Standalone SS4 over F2 rank lower bound 25. No dependencies or network.\n// rustc --edition 2024 -O ss4_rank25.rs -o ss4_rank25\n// Run the executable. Every assertion is enabled in optimized builds.\n",
    );
    let mut skip = false;
    for line in source.lines() {
        if line.contains("#[rustfmt::skip]") {
            continue;
        }
        if line.contains("let path=env::args()") || line.contains("let path = env::args()") {
            continue;
        }
        if line.contains("if let Some(path)") {
            skip = true;
        }
        if skip {
            if line == "    }" {
                skip = false;
            }
            continue;
        }
        bundled.push_str(line);
        bundled.push('\n');
    }
    assert!(!bundled.contains("fs::"));
    bundled.push_str(&format!("\nconst PLAN: &str = r#\"{plan}\"#;\n"));
    std::fs::write("ss4_rank25.rs", bundled).unwrap();
    println!("embedded_records={}", plan.lines().count() - 1);
}
