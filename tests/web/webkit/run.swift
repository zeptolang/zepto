import WebKit
let a = CommandLine.arguments
let data = try! String(contentsOfFile: a[1], encoding: .utf8), js = try! String(contentsOfFile: a[2], encoding: .utf8)
let w = WKWebView(frame: .zero); _ = NSApplication.shared
class D: NSObject, WKNavigationDelegate { func webView(_ v: WKWebView, didFinish n: WKNavigation!) {
  let q = String(data: try! JSONSerialization.data(withJSONObject: [data]), encoding: .utf8)!
  v.evaluateJavaScript("var DATA=" + q + "[0];" + js) { r, e in print(r ?? e as Any); exit(0) } } }
let d = D(); w.navigationDelegate = d; w.loadHTMLString("<p>", baseURL: nil)
RunLoop.main.run(until: Date(timeIntervalSinceNow: 80)); print("timeout")
