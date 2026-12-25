import T24.AngLink
import P24.AngFit.F000
import P24.AngFit.F001
import P24.AngFit.F002
import P24.AngFit.F003
import P24.AngFit.F004
import P24.AngFit.F005
import P24.AngFit.F006
import P24.AngFit.F007
import P24.AngFit.F008
import P24.AngFit.F009
import P24.AngFit.F010
import P24.AngFit.F011
import P24.AngFit.F012
import P24.AngFit.F013
import P24.AngFit.F014
import P24.AngFit.F015
import P24.AngFit.F016
import P24.AngFit.F017
import P24.AngFit.F018
import P24.AngFit.F019
import P24.AngFit.F020
import P24.AngFit.F021
import P24.AngFit.F022
import P24.AngFit.F023
import P24.AngFit.F024
import P24.AngFit.F025
import P24.AngFit.F026
import P24.AngFit.F027
import P24.AngFit.F028
import P24.AngFit.F029
import P24.AngFit.F030
import P24.AngFit.F031
import P24.AngFit.F032
import P24.AngFit.F033
import P24.AngFit.F034
import P24.AngFit.F035
import P24.AngFit.F036
import P24.AngFit.F037
import P24.AngFit.F038
import P24.AngFit.F039
import P24.AngFit.F040
import P24.AngFit.F041
import P24.AngFit.F042
import P24.AngFit.F043
import P24.AngFit.F044
import P24.AngFit.F045
import P24.AngFit.F046
import P24.AngFit.F047
import P24.AngFit.F048
import P24.AngFit.F049
import P24.AngFit.F050
import P24.AngFit.F051
import P24.AngFit.F052
import P24.AngFit.F053
import P24.AngFit.F054
import P24.AngFit.F055
import P24.AngFit.F056
import P24.AngFit.F057
import P24.AngFit.F058
import P24.AngFit.F059
import P24.AngFit.F060
import P24.AngFit.F061
import P24.AngFit.F062
import P24.AngFit.F063
import P24.AngFit.F064
import P24.AngFit.F065
import P24.AngFit.F066
import P24.AngFit.F067
import P24.AngFit.F068
import P24.AngFit.F069
import P24.AngFit.F070
import P24.AngFit.F071
import P24.AngFit.F072
import P24.AngFit.F073
import P24.AngFit.F074
import P24.AngFit.F075

/-! All angular cases are closed by certificates whose Gram matrices stay within their lanes. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang (All)
theorem plains_closed : All (fun p => Closed p.2) T24.plains := ⟨cl0, cl1, cl2, cl3, cl4, cl5, cl6, cl7, cl8, cl9, cl10, cl11,
  cl12, cl13, cl14, cl15, cl16, cl17, cl18, cl19, cl20, cl21, cl22, cl23,
  cl24, cl25, cl26, cl27, cl28, cl29, cl30, cl31, cl32, cl33, cl34, cl35,
  cl36, cl37, cl38, cl39, cl40, cl41, cl42, cl43, cl44, cl45, cl46, cl47,
  cl48, cl49, cl50, cl51, cl52, cl53, cl54, cl55, cl56, cl57, cl58, cl59,
  cl60, cl61, cl62, cl63, cl64, cl65, cl66, cl67, cl68, cl69, cl70, cl71,
  cl72, cl73, cl74, cl75, cl76, cl77, cl78, cl79, cl80, cl81, cl82, cl83,
  cl84, cl85, cl86, cl87, cl88, cl89, cl90, cl91, cl92, cl93, cl94, cl95,
  cl96, cl97, cl98, cl99, cl100, cl101, cl102, cl103, cl104, cl105, cl106, cl107,
  cl108, cl109, cl110, cl111, cl112, cl113, cl114, cl115, cl116, cl117, cl118, cl119,
  cl120, cl121, cl122, cl123, cl124, cl125, cl126, cl127, cl128, cl129, cl130, cl131,
  cl132, cl133, cl134, cl135, cl136, cl137, cl138, cl139, cl140, cl141, cl142, cl143,
  cl144, cl145, cl146, cl147, cl148, trivial⟩
theorem specials_closed : All (fun p => All Closed p.2) T24.specials := ⟨⟨cl149, cl150, cl151, cl152, cl153, cl301, cl333, cl334, cl403, cl404, cl405, trivial⟩,
  ⟨cl154, cl155, cl156, cl157, cl158, cl159, cl160, cl161, cl162, cl163, cl164, cl165,
  cl166, cl167, cl168, cl169, cl170, cl171, cl172, cl173, cl174, cl175, cl176, cl177,
  cl178, cl179, cl180, cl181, cl182, cl183, cl184, cl185, cl186, cl187, cl188, cl189,
  cl190, cl191, cl192, cl193, cl194, cl195, cl196, cl197, cl198, cl199, cl200, cl201,
  cl202, cl203, cl204, cl205, cl206, cl207, cl208, cl209, cl210, cl211, cl212, cl213,
  cl302, cl303, cl304, cl305, cl306, cl307, cl308, cl309, cl310, cl311, cl312, cl313,
  cl335, cl336, cl337, cl338, cl339, cl340, cl341, cl342, cl343, cl344, cl345, cl346,
  cl347, cl348, cl349, cl350, cl351, cl352, cl353, cl354, cl355, cl356, cl357, cl358,
  cl406, cl407, cl408, cl409, cl410, cl411, cl412, cl413, cl414, cl415, cl416, cl417,
  cl418, cl419, cl420, cl421, cl422, cl423, cl424, cl425, cl426, cl427, cl428, cl429,
  cl430, cl431, cl432, cl433, cl434, cl435, cl436, cl437, cl438, cl439, cl440, cl441, trivial⟩,
  ⟨cl214, cl215, cl216, cl217, cl218, cl219, cl220, cl221, cl222, cl223, cl224, cl225,
  cl226, cl227, cl228, cl229, cl230, cl231, cl232, cl233, cl234, cl235, cl236, cl237,
  cl238, cl239, cl240, cl241, cl242, cl243, cl314, cl315, cl316, cl317, cl318, cl319,
  cl359, cl360, cl361, cl362, cl363, cl364, cl365, cl366, cl367, cl368, cl369, cl370,
  cl442, cl443, cl444, cl445, cl446, cl447, cl448, cl449, cl450, cl451, cl452, cl453,
  cl454, cl455, cl456, cl457, cl458, cl459, trivial⟩,
  ⟨cl244, cl245, cl246, cl247, cl248, cl249, cl250, cl251, cl252, cl253, cl254, cl320,
  cl321, cl371, cl372, cl373, cl374, cl460, cl461, cl462, cl463, cl464, cl465, cl466, trivial⟩,
  ⟨cl255, cl256, cl257, cl258, cl259, cl260, cl261, cl262, cl263, cl264, cl265, cl266,
  cl267, cl268, cl269, cl270, cl322, cl323, cl324, cl375, cl376, cl377, cl378, cl379,
  cl380, cl467, cl468, cl469, cl470, cl471, cl472, cl473, cl474, cl475, cl476, trivial⟩,
  ⟨cl271, cl272, cl273, cl274, cl275, cl276, cl277, cl278, cl279, cl280, cl281, cl282,
  cl283, cl284, cl292, cl293, cl294, cl295, cl325, cl326, cl327, cl328, cl329, cl330,
  cl381, cl382, cl383, cl384, cl385, cl386, cl387, cl388, cl389, cl390, cl391, cl392,
  cl397, cl398, cl399, cl400, cl401, cl477, cl478, cl479, cl480, cl481, cl482, cl483,
  cl484, cl485, cl486, cl487, cl488, cl489, cl490, cl491, cl492, cl499, cl500, cl501, trivial⟩,
  ⟨cl285, cl286, cl287, cl288, cl289, cl290, cl291, cl296, cl297, cl298, cl299, cl300,
  cl331, cl332, cl393, cl394, cl395, cl396, cl402, cl493, cl494, cl495, cl496, cl497,
  cl498, cl502, trivial⟩, trivial⟩
end P24.Ang
