import T24.AngAll
import T24.Cover
set_option Elab.async false
set_option maxRecDepth 100000
/-!
The angular cases belong to the graphs of the list `angular`, with the same numbering of the vertices.
149 graphs have one case each, over the full range of the edges and without any extra assumption; seven graphs have several cases.
-/
namespace T24
open Ang
noncomputable section
/-- all edges range over the whole interval, no pair and no angle is restricted -/
def Plain (b : Box) : Prop := b.LO = 0 ∧ b.HI = 0x191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919 ∧ b.R.fix = 0 ∧ b.R.hi10 = [] ∧ b.R.lo10 = [] ∧ b.R.ex = []
instance (b : Box) : Decidable (Plain b) := by unfold Plain; infer_instance
def plains : List (Nat × Box) := [(2400, box0), (2402, box1), (2544, box2), (2551, box3), (2769, box4), (2815, box5), (2841, box6), (2842, box7), (2844, box8), (3617, box9), (3708, box10), (3783, box11),
  (5529, box12), (6774, box13), (6900, box14), (6901, box15), (6913, box16), (6922, box17), (6924, box18), (6926, box19), (6931, box20), (6936, box21), (6943, box22), (7043, box23),
  (7050, box24), (8537, box25), (8572, box26), (8591, box27), (8605, box28), (8608, box29), (8611, box30), (8614, box31), (8624, box32), (8756, box33), (8797, box34), (8821, box35),
  (9326, box36), (9331, box37), (9335, box38), (9350, box39), (9351, box40), (9353, box41), (9354, box42), (9355, box43), (9370, box44), (9386, box45), (9388, box46), (9389, box47),
  (9400, box48), (9409, box49), (9415, box50), (9490, box51), (9686, box52), (11980, box53), (11982, box54), (11985, box55), (11987, box56), (11988, box57), (11996, box58), (11997, box59),
  (12001, box60), (12014, box61), (12023, box62), (12024, box63), (12848, box64), (12856, box65), (12857, box66), (12882, box67), (12884, box68), (13028, box69), (13297, box70), (13578, box71),
  (13656, box72), (13996, box73), (14002, box74), (14019, box75), (14045, box76), (14176, box77), (14182, box78), (14186, box79), (14187, box80), (14191, box81), (14195, box82), (14198, box83),
  (14219, box84), (14220, box85), (14631, box86), (14868, box87), (14921, box88), (15066, box89), (15068, box90), (15075, box91), (15081, box92), (15083, box93), (15084, box94), (15085, box95),
  (15086, box96), (16347, box97), (16349, box98), (16372, box99), (16374, box100), (18040, box101), (18461, box102), (20333, box103), (20336, box104), (21662, box105), (23707, box106), (23963, box107),
  (23980, box108), (23987, box109), (23988, box110), (23989, box111), (23993, box112), (25302, box113), (25303, box114), (25315, box115), (25336, box116), (25491, box117), (25854, box118), (25870, box119),
  (25877, box120), (25885, box121), (25908, box122), (25911, box123), (25913, box124), (25919, box125), (26506, box126), (27032, box127), (27109, box128), (27205, box129), (27411, box130), (27498, box131),
  (27605, box132), (27805, box133), (27806, box134), (29458, box135), (29478, box136), (30192, box137), (30193, box138), (30365, box139), (30396, box140), (32277, box141), (32282, box142), (32293, box143),
  (32295, box144), (33397, box145), (33407, box146), (33410, box147), (33428, box148)]
def specials : List (Nat × List Box) := [(6718, [box149, box150, box151, box152, box153, box301, box333, box334, box403, box404, box405]),
  (8819, [box154, box155, box156, box157, box158, box159, box160, box161, box162, box163, box164, box165,
  box166, box167, box168, box169, box170, box171, box172, box173, box174, box175, box176, box177,
  box178, box179, box180, box181, box182, box183, box184, box185, box186, box187, box188, box189,
  box190, box191, box192, box193, box194, box195, box196, box197, box198, box199, box200, box201,
  box202, box203, box204, box205, box206, box207, box208, box209, box210, box211, box212, box213,
  box302, box303, box304, box305, box306, box307, box308, box309, box310, box311, box312, box313,
  box335, box336, box337, box338, box339, box340, box341, box342, box343, box344, box345, box346,
  box347, box348, box349, box350, box351, box352, box353, box354, box355, box356, box357, box358,
  box406, box407, box408, box409, box410, box411, box412, box413, box414, box415, box416, box417,
  box418, box419, box420, box421, box422, box423, box424, box425, box426, box427, box428, box429,
  box430, box431, box432, box433, box434, box435, box436, box437, box438, box439, box440, box441]),
  (12025, [box214, box215, box216, box217, box218, box219, box220, box221, box222, box223, box224, box225,
  box226, box227, box228, box229, box230, box231, box232, box233, box234, box235, box236, box237,
  box238, box239, box240, box241, box242, box243, box314, box315, box316, box317, box318, box319,
  box359, box360, box361, box362, box363, box364, box365, box366, box367, box368, box369, box370,
  box442, box443, box444, box445, box446, box447, box448, box449, box450, box451, box452, box453,
  box454, box455, box456, box457, box458, box459]),
  (14218, [box244, box245, box246, box247, box248, box249, box250, box251, box252, box253, box254, box320,
  box321, box371, box372, box373, box374, box460, box461, box462, box463, box464, box465, box466]),
  (16390, [box255, box256, box257, box258, box259, box260, box261, box262, box263, box264, box265, box266,
  box267, box268, box269, box270, box322, box323, box324, box375, box376, box377, box378, box379,
  box380, box467, box468, box469, box470, box471, box472, box473, box474, box475, box476]),
  (25920, [box271, box272, box273, box274, box275, box276, box277, box278, box279, box280, box281, box282,
  box283, box284, box292, box293, box294, box295, box325, box326, box327, box328, box329, box330,
  box381, box382, box383, box384, box385, box386, box387, box388, box389, box390, box391, box392,
  box397, box398, box399, box400, box401, box477, box478, box479, box480, box481, box482, box483,
  box484, box485, box486, box487, box488, box489, box490, box491, box492, box499, box500, box501]),
  (30408, [box285, box286, box287, box288, box289, box290, box291, box296, box297, box298, box299, box300,
  box331, box332, box393, box394, box395, box396, box402, box493, box494, box495, box496, box497,
  box498, box502])]
theorem plains_keys : ∀ p ∈ plains, p.2.R.A = keyAt p.1 ∧ Plain p.2 := by decide +kernel
theorem specials_keys : ∀ p ∈ specials, ∀ b ∈ p.2, b.R.A = keyAt p.1 := by decide +kernel
theorem plains_passed : All (fun p => Passed p.2) plains := ⟨Ang.p0, Ang.p1, Ang.p2, Ang.p3, Ang.p4, Ang.p5, Ang.p6, Ang.p7, Ang.p8, Ang.p9, Ang.p10, Ang.p11,
  Ang.p12, Ang.p13, Ang.p14, Ang.p15, Ang.p16, Ang.p17, Ang.p18, Ang.p19, Ang.p20, Ang.p21, Ang.p22, Ang.p23,
  Ang.p24, Ang.p25, Ang.p26, Ang.p27, Ang.p28, Ang.p29, Ang.p30, Ang.p31, Ang.p32, Ang.p33, Ang.p34, Ang.p35,
  Ang.p36, Ang.p37, Ang.p38, Ang.p39, Ang.p40, Ang.p41, Ang.p42, Ang.p43, Ang.p44, Ang.p45, Ang.p46, Ang.p47,
  Ang.p48, Ang.p49, Ang.p50, Ang.p51, Ang.p52, Ang.p53, Ang.p54, Ang.p55, Ang.p56, Ang.p57, Ang.p58, Ang.p59,
  Ang.p60, Ang.p61, Ang.p62, Ang.p63, Ang.p64, Ang.p65, Ang.p66, Ang.p67, Ang.p68, Ang.p69, Ang.p70, Ang.p71,
  Ang.p72, Ang.p73, Ang.p74, Ang.p75, Ang.p76, Ang.p77, Ang.p78, Ang.p79, Ang.p80, Ang.p81, Ang.p82, Ang.p83,
  Ang.p84, Ang.p85, Ang.p86, Ang.p87, Ang.p88, Ang.p89, Ang.p90, Ang.p91, Ang.p92, Ang.p93, Ang.p94, Ang.p95,
  Ang.p96, Ang.p97, Ang.p98, Ang.p99, Ang.p100, Ang.p101, Ang.p102, Ang.p103, Ang.p104, Ang.p105, Ang.p106, Ang.p107,
  Ang.p108, Ang.p109, Ang.p110, Ang.p111, Ang.p112, Ang.p113, Ang.p114, Ang.p115, Ang.p116, Ang.p117, Ang.p118, Ang.p119,
  Ang.p120, Ang.p121, Ang.p122, Ang.p123, Ang.p124, Ang.p125, Ang.p126, Ang.p127, Ang.p128, Ang.p129, Ang.p130, Ang.p131,
  Ang.p132, Ang.p133, Ang.p134, Ang.p135, Ang.p136, Ang.p137, Ang.p138, Ang.p139, Ang.p140, Ang.p141, Ang.p142, Ang.p143,
  Ang.p144, Ang.p145, Ang.p146, Ang.p147, Ang.p148, trivial⟩
theorem specials_passed : All (fun p => All Passed p.2) specials := ⟨⟨Ang.p149, Ang.p150, Ang.p151, Ang.p152, Ang.p153, Ang.p301, Ang.p333, Ang.p334, Ang.p403, Ang.p404, Ang.p405, trivial⟩,
  ⟨Ang.p154, Ang.p155, Ang.p156, Ang.p157, Ang.p158, Ang.p159, Ang.p160, Ang.p161, Ang.p162, Ang.p163, Ang.p164, Ang.p165,
  Ang.p166, Ang.p167, Ang.p168, Ang.p169, Ang.p170, Ang.p171, Ang.p172, Ang.p173, Ang.p174, Ang.p175, Ang.p176, Ang.p177,
  Ang.p178, Ang.p179, Ang.p180, Ang.p181, Ang.p182, Ang.p183, Ang.p184, Ang.p185, Ang.p186, Ang.p187, Ang.p188, Ang.p189,
  Ang.p190, Ang.p191, Ang.p192, Ang.p193, Ang.p194, Ang.p195, Ang.p196, Ang.p197, Ang.p198, Ang.p199, Ang.p200, Ang.p201,
  Ang.p202, Ang.p203, Ang.p204, Ang.p205, Ang.p206, Ang.p207, Ang.p208, Ang.p209, Ang.p210, Ang.p211, Ang.p212, Ang.p213,
  Ang.p302, Ang.p303, Ang.p304, Ang.p305, Ang.p306, Ang.p307, Ang.p308, Ang.p309, Ang.p310, Ang.p311, Ang.p312, Ang.p313,
  Ang.p335, Ang.p336, Ang.p337, Ang.p338, Ang.p339, Ang.p340, Ang.p341, Ang.p342, Ang.p343, Ang.p344, Ang.p345, Ang.p346,
  Ang.p347, Ang.p348, Ang.p349, Ang.p350, Ang.p351, Ang.p352, Ang.p353, Ang.p354, Ang.p355, Ang.p356, Ang.p357, Ang.p358,
  Ang.p406, Ang.p407, Ang.p408, Ang.p409, Ang.p410, Ang.p411, Ang.p412, Ang.p413, Ang.p414, Ang.p415, Ang.p416, Ang.p417,
  Ang.p418, Ang.p419, Ang.p420, Ang.p421, Ang.p422, Ang.p423, Ang.p424, Ang.p425, Ang.p426, Ang.p427, Ang.p428, Ang.p429,
  Ang.p430, Ang.p431, Ang.p432, Ang.p433, Ang.p434, Ang.p435, Ang.p436, Ang.p437, Ang.p438, Ang.p439, Ang.p440, Ang.p441, trivial⟩,
  ⟨Ang.p214, Ang.p215, Ang.p216, Ang.p217, Ang.p218, Ang.p219, Ang.p220, Ang.p221, Ang.p222, Ang.p223, Ang.p224, Ang.p225,
  Ang.p226, Ang.p227, Ang.p228, Ang.p229, Ang.p230, Ang.p231, Ang.p232, Ang.p233, Ang.p234, Ang.p235, Ang.p236, Ang.p237,
  Ang.p238, Ang.p239, Ang.p240, Ang.p241, Ang.p242, Ang.p243, Ang.p314, Ang.p315, Ang.p316, Ang.p317, Ang.p318, Ang.p319,
  Ang.p359, Ang.p360, Ang.p361, Ang.p362, Ang.p363, Ang.p364, Ang.p365, Ang.p366, Ang.p367, Ang.p368, Ang.p369, Ang.p370,
  Ang.p442, Ang.p443, Ang.p444, Ang.p445, Ang.p446, Ang.p447, Ang.p448, Ang.p449, Ang.p450, Ang.p451, Ang.p452, Ang.p453,
  Ang.p454, Ang.p455, Ang.p456, Ang.p457, Ang.p458, Ang.p459, trivial⟩,
  ⟨Ang.p244, Ang.p245, Ang.p246, Ang.p247, Ang.p248, Ang.p249, Ang.p250, Ang.p251, Ang.p252, Ang.p253, Ang.p254, Ang.p320,
  Ang.p321, Ang.p371, Ang.p372, Ang.p373, Ang.p374, Ang.p460, Ang.p461, Ang.p462, Ang.p463, Ang.p464, Ang.p465, Ang.p466, trivial⟩,
  ⟨Ang.p255, Ang.p256, Ang.p257, Ang.p258, Ang.p259, Ang.p260, Ang.p261, Ang.p262, Ang.p263, Ang.p264, Ang.p265, Ang.p266,
  Ang.p267, Ang.p268, Ang.p269, Ang.p270, Ang.p322, Ang.p323, Ang.p324, Ang.p375, Ang.p376, Ang.p377, Ang.p378, Ang.p379,
  Ang.p380, Ang.p467, Ang.p468, Ang.p469, Ang.p470, Ang.p471, Ang.p472, Ang.p473, Ang.p474, Ang.p475, Ang.p476, trivial⟩,
  ⟨Ang.p271, Ang.p272, Ang.p273, Ang.p274, Ang.p275, Ang.p276, Ang.p277, Ang.p278, Ang.p279, Ang.p280, Ang.p281, Ang.p282,
  Ang.p283, Ang.p284, Ang.p292, Ang.p293, Ang.p294, Ang.p295, Ang.p325, Ang.p326, Ang.p327, Ang.p328, Ang.p329, Ang.p330,
  Ang.p381, Ang.p382, Ang.p383, Ang.p384, Ang.p385, Ang.p386, Ang.p387, Ang.p388, Ang.p389, Ang.p390, Ang.p391, Ang.p392,
  Ang.p397, Ang.p398, Ang.p399, Ang.p400, Ang.p401, Ang.p477, Ang.p478, Ang.p479, Ang.p480, Ang.p481, Ang.p482, Ang.p483,
  Ang.p484, Ang.p485, Ang.p486, Ang.p487, Ang.p488, Ang.p489, Ang.p490, Ang.p491, Ang.p492, Ang.p499, Ang.p500, Ang.p501, trivial⟩,
  ⟨Ang.p285, Ang.p286, Ang.p287, Ang.p288, Ang.p289, Ang.p290, Ang.p291, Ang.p296, Ang.p297, Ang.p298, Ang.p299, Ang.p300,
  Ang.p331, Ang.p332, Ang.p393, Ang.p394, Ang.p395, Ang.p396, Ang.p402, Ang.p493, Ang.p494, Ang.p495, Ang.p496, Ang.p497,
  Ang.p498, Ang.p502, trivial⟩, trivial⟩
theorem angular_split : ∀ i ∈ angular, i ∈ plains.map Prod.fst ∨ i ∈ specials.map Prod.fst := by decide +kernel
theorem specials_length : specials.map (fun p => (p.1, p.2.length)) = [(6718, 11), (8819, 132), (12025, 66), (14218, 24), (16390, 35), (25920, 60), (30408, 26)] := by decide +kernel
/-- **Angular cases.**  Each graph of the list `angular` is one of the seven graphs in `specials`, or its case over the full range is closed;
the cases of the seven graphs are closed too. -/
theorem angular_certified :
    (∀ i ∈ angular, (∃ b : Box, b.R.A = keyAt i ∧ Plain b ∧ Passed b) ∨ i ∈ specials.map Prod.fst) ∧
    (∀ p ∈ specials, ∀ b ∈ p.2, b.R.A = keyAt p.1 ∧ Passed b) := by
  refine ⟨fun i hi => ?_, fun p hp b hb => ⟨specials_keys p hp b hb, (specials_passed.mem p hp).mem b hb⟩⟩
  cases angular_split i hi with
  | inr h => exact Or.inr h
  | inl h =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨p.2, (plains_keys p hp).1, (plains_keys p hp).2, plains_passed.mem p hp⟩
end
end T24
