import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s23145 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 136354877866086) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 8559955859918876213260) (lf 6107553867) (lf 6107553867)) (lf 15906480301)) (node (node (lf 1812045835) (lf 783720902222528556) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849709) (lf 9150611993433217990732) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855378520966094717072) (lf 720657307998093332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800663)) (node (node (lf 10403094675) (lf 12214255644) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 1022420479036063758) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 747685502832132128) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 33537051025421) (lf 95669054717996) (lf 33537051025421) (lf 33537051025421)) (node (lf 499769) (lf 1022431475628900388) (lf 499769) (lf 499769)) (node (lf 9076870068535266394278) (lf 7969930285327948841008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955))) (node (node (node (lf 1335435) (lf 229381) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 9371783753541599313964) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 7231844329804901122060) (lf 114912724082829) (lf 114912724082829)) (lf 16040911055)) (node (node (lf 81000833945388945089052676) (lf 1135002772535476270) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 9150621006130030886998) (lf 12550856883) (lf 12550856883)) (node (lf 14832836805) (lf 1044916484390191124) (lf 14832836805) (lf 14832836805)) (lf 8121032793)) (node (node (lf 12147925139) (lf 1144008871808172060) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860077) (lf 1022425976996937748) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794255) (lf 8117423164328507850784) (lf 1794255) (lf 1794255)) (lf 3326223)) (node (node (lf 1297054836503805968) (lf 131953073193006) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8338874188302428700867) (lf 1022424879364341808) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404873) (lf 8117450201319434911804) (lf 132506789404873) (lf 132506789404873)) (lf 3342663))) (node (node (node (lf 319495) (lf 136347495137287) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 9372080992216517935150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 855760899175546892) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132506789224625)) (node (node (lf 783705509597364358) (lf 1135020364721520718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846776247694688404) (lf 9372026979807314968678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804250415303) (lf 8560136009401529499670) (lf 135804250415303) (lf 135804250415303)) (lf 2089211)) (node (node (lf 2214797335) (lf 1117004865827602460) (lf 2214797335) (lf 2214797335)) (node (lf 1135011022429913260) (lf 1044959918186889238) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 120960776274080) (lf 6936768496512700645414) (lf 120960776274080) (lf 120960776274080)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 125356808634426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1022425979681292348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909355) (lf 3211609))) (node (node (node (lf 1253511) (lf 14362386518) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 9372062982216054931510) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 6494001589552452780046) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023603)) (node (node (lf 9731956877) (lf 1080990363466727526) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 1022420478901846028) (lf 3825655861) (lf 3825655861)) (node (lf 1777865) (lf 990876586591322138) (lf 1777865) (lf 1777865)) (lf 17114718399)) (node (node (lf 1269787) (lf 1135026961187029020) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 1022413883174158368) (lf 140200551833775) (lf 140200551833775)) (node (lf 1062977070778040484) (lf 855780690384846896) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522861)) (node (node (lf 1384489) (lf 139651802185806) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1022435876628267088) (lf 5973352521) (lf 5973352521)) (lf 7584194605) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 138554572243056) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 5903651734897633214476) (lf 13758980235) (lf 13758980235)) (lf 7584210991)) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 9372026965513663807564) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761491) (lf 8117288049742616723476) (lf 1761491) (lf 1761491)) (lf 7986667575)) (node (node (lf 12013723795) (lf 14362001436) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1022435872199081998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 7674638256163890004000) (lf 68725718491165) (lf 68725718491165)) (lf 3260681)) (node (node (lf 33537319477269) (lf 125355869110316) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825606689) (lf 1022420480646676518) (lf 3825606689) (lf 3825606689)) (node (lf 66527500755045) (lf 936852081955274808) (lf 66527500755045) (lf 66527500755045)) (lf 3350935))) (node (node (node (lf 1597603) (lf 95666571690012) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 9371927868729675431980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 6493992581253686394892) (lf 121510062301325) (lf 121510062301325)) (lf 1974385)) (node (node (lf 774698310208405636) (lf 1144013270325116980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9372026973210245202010) (lf 1482805) (lf 1482805)) (node (lf 120960776290500) (lf 8117504222524730900500) (lf 120960776290500) (lf 120960776290500)) (lf 113643491687329514818043960)) (node (node (lf 10256632912558071889926) (lf 1080959575597105180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8389107765) (lf 1044959918052671508) (lf 8389107765) (lf 8389107765)) (node (lf 2089167) (lf 8117504229121800667168) (lf 2089167) (lf 2089167)) (lf 3277077)) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1022438073504071728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 8117459212916736180292) (lf 136905372803273) (lf 136905372803273)) (lf 3408207))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 8117414146134136815628) (lf 14027448519) (lf 14027448519)) (lf 1085498367919390896)) (node (node (lf 927837190347636870) (lf 1135026961791287386) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772698647) (lf 9298276037806919712880) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 720660606532976666) (lf 16577650887) (lf 16577650887)) (lf 8389501021)) (node (node (lf 3825410069) (lf 1026933971449659420) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 1022413882771505178) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 855775192826708006) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1044959920737026108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941731) (lf 3359067))) (node (node (node (lf 1253509) (lf 15301910628) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 9372062984415078187066) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 7010609502809062080526) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691)) (node (node (lf 10805715085) (lf 1135033558995271782) (lf 10805715085) (lf 10805715085)) (node (lf 8120639541) (lf 1022431474018287628) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 8117414153830718210074) (lf 16711884953) (lf 16711884953)) (lf 8523817073)) (node (node (lf 102264984453258) (lf 1135032458745249820) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 1022424878290599968) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1044931877552980016) (lf 1892455) (lf 1892455)) (lf 3522863)) (node (node (lf 7046766631) (lf 139652339056726) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1044959922616074328) (lf 14027399367) (lf 14027399367)) (lf 8389501005) (lf 3260777)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 139654889193596) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 7010456379322219577356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523735119)) (node (node (lf 13624270987) (lf 819750798618968110) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 8412679181188222074958) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 6936768486617095995412) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 7748434236364146507923) (lf 16107044892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1022405086275698708) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 855771894291824672) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 51131384602653) (lf 139649520484396) (lf 51131384602653) (lf 51131384602653)) (node (lf 11806195463340117327904) (lf 1022431475763118118) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 66527500754985) (lf 936853181466918968) (lf 66527500754985) (lf 66527500754985)) (lf 3178821))) (node (node (node (lf 303109) (lf 117656804573212) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 9371756733043346669614) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 747674507715854348) (lf 130306960629901) (lf 130306960629901)) (lf 62129454063665)) (node (node (lf 918828891648401540) (lf 1144014369836744758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538661720085) (lf 9298194966416557129828) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776175764) (lf 6936669408524805292054) (lf 120960776175764) (lf 120960776175764)) (lf 16712122584)) (node (node (lf 100615582834835) (lf 1035926877187244060) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399665325) (lf 1022413882503069718) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810593) (lf 747687701855387684) (lf 1810593) (lf 1810593)) (lf 3211543)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758963909) (lf 124807723647032) (lf 13758963909) (lf 13758963909)) (lf 8855486620552901755048) (lf 3211601))) (node (node (node (lf 335889) (lf 12214902838) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 9372062981116543303732) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 7674737324360576057356) (lf 13893197967) (lf 13893197967)) (lf 958547)) (node (node (lf 3288473615) (lf 1080989263955099748) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 1022398488668962828) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549287205854838808) (lf 8117288053041151606810) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 139104127525053)) (node (node (lf 5973155865) (lf 1135020364117164060) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 1022424877887946778) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 7010609516003201613862) (lf 57731139018789) (lf 57731139018789)) (lf 3211559)) (node (node (lf 88859811120682653817520134) (lf 131955086458956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1022425980218163268) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3490139))) (node (node (node (lf 1384593) (lf 16107233392) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 9150512914241415659596) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 5903651739295679725588) (lf 16174948559) (lf 16174948559)) (lf 8121131061)) (node (node (lf 14027071633) (lf 1144046255673950320) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 1022398488803180558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 8117459189826991996954) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1024121)) (node (node (lf 981886983751221386) (lf 1135033558256893980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325425) (lf 1022438072430329888) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 7969840213335401267248) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567)) (node (node (lf 3825606697) (lf 138553095848026) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 7674485122781442850828) (lf 14564270277) (lf 14564270277)) (lf 16980517101) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 6862999537914772619308) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 6493974566855176880140) (lf 51132727140365) (lf 51132727140365)) (lf 17114734831)) (node (node (lf 1155085) (lf 1026916381478387758) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 9372062995410194464846) (lf 3959873587) (lf 3959873587)) (node (lf 14564352197) (lf 846758097833099284) (lf 14564352197) (lf 14564352197)) (lf 16577781975)) (node (node (lf 10182836929063844724740) (lf 810742494416699420) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107771) (lf 124804502323220) (lf 8389107771) (lf 8389107771)) (node (lf 1810637) (lf 7674692299359418548256) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 51131384569869) (lf 113261375242286) (lf 51131384569869) (lf 51131384569869)) (node (lf 13624713411) (lf 846773493613166640) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205353373736) (lf 990910671452045368) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293509))) (node (node (node (lf 1351813) (lf 126452897726492) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 9371972905825460846638) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 7674638245168773726220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507191877809)) (node (node (lf 9961593089371192508422) (lf 1117004866700378188) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 9298276031209849946212) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 6936768487716607623190) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507)) (node (node (lf 7896026202252887867526) (lf 1135009369000722460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916332548268) (lf 1022425977131155478) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832836817) (lf 6936768495413189017636) (lf 14832836817) (lf 14832836817)) (lf 3375389)) (node (node (lf 99517413499043) (lf 131953610063926) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 120952923586616) (lf 1630279) (lf 1630279)) (lf 893027) (lf 3342673))) (node (node (node (lf 598057) (lf 13691297868) (lf 598057) (lf 598057)) (node (lf 97318524477583) (lf 9371927874227233570870) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 8117540246923703418892) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586)) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 1022407284762116108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777879) (lf 7674638252865355120666) (lf 1777879) (lf 1777879)) (lf 1139548160517701820)) (node (node (lf 10805780629) (lf 1135024762163740700) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 1022438072027676698) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 8117450189224807006246) (lf 130307766132933) (lf 130307766132933)) (lf 3375405)) (node (node (lf 8486285992611741450374) (lf 126457662455886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1044959921273897028) (lf 7047028807) (lf 7047028807)) (lf 2056363) (lf 3514795))) (node (node (node (lf 1646761) (lf 16912539772) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 9150566957436944203852) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 7010456383720266088468) (lf 14027432081) (lf 14027432081)) (lf 2023543)) (node (node (lf 1543675923) (lf 1144052852743716988) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559987) (lf 1022407284896333838) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388194831515674) (lf 8560280126788628873242) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260675)) (node (node (lf 51129505521691) (lf 1144046255204073500) (lf 51129505521691) (lf 51129505521691)) (node (lf 516145) (lf 124805576065060) (lf 516145) (lf 516145)) (node (lf 128108608413863) (lf 8117423173124600873008) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 11879653543) (lf 136354743648356) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 6936642381429482881036) (lf 15638143177) (lf 15638143177)) (lf 15906676941) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 138553901154406) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 7674521151578461880332) (lf 13893214411) (lf 13893214411)) (lf 9298240007367613317292)) (node (node (lf 1812062219) (lf 819749699107340332) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849705) (lf 8855473095452583051340) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 6936696429023057936404) (lf 1728595) (lf 1728595)) (lf 8523800631)) (node (node (lf 12013707411) (lf 12482723868) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1022424877082640398) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605901) (lf 792721499105919008) (lf 68725718605901) (lf 68725718605901)) (lf 3178761)) (node (node (lf 51129237069837) (lf 112161729380396) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094042145) (lf 1044959919126413348) (lf 4094042145) (lf 4094042145)) (node (lf 9076870067985174806694) (lf 8117504237917893689392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723))) (node (node (node (lf 1597579) (lf 1089564) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 8855419034664868462636) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 7674566187574735667212) (lf 121509793849485) (lf 121509793849485)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 1144009971790233646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 9150666042126304673878) (lf 12282388627) (lf 12282388627)) (node (lf 14832836757) (lf 7674692292762348781588) (lf 14832836757) (lf 14832836757)) (lf 8121032761)) (node (node (lf 12147957909) (lf 927837185984806940) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860061) (lf 1022431474555158548) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089179) (lf 7674728328156437577760) (lf 2089179) (lf 2089179)) (lf 3178773)) (node (node (lf 10805772432) (lf 136351119769646) (lf 10805772432) (lf 10805772432)) (node (lf 1613893) (lf 1022425978875985968) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 8117540273311982485564) (lf 132506789404841) (lf 132506789404841)) (lf 3375437))) (node (node (node (lf 581639) (lf 138547391594524) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 6863008549512073887796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 891789696731381772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1085498367919587536)) (node (node (lf 927820697673220230) (lf 1080981567373705302) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1499191) (lf 9298276032309361573990) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8117423158830949711894) (lf 119311441649815) (lf 119311441649815)) (lf 2056411)) (node (node (lf 3825410071) (lf 1135019264605519900) (lf 3825410071) (lf 3825410071)) (node (lf 138551150149804) (lf 1022405086678351898) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 7305703377987562766374) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1022431477239513148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811083) (lf 3227993))) (node (node (node (lf 1384583) (lf 14362402902) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 9372080996614564446262) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 8117315068041846112270) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056371)) (node (node (lf 10805715087) (lf 1117019159478976517) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813353) (lf 1022421578413490188) (lf 31339772813353) (lf 31339772813353)) (node (lf 2040025) (lf 7305757414586021543962) (lf 2040025) (lf 2040025)) (lf 1148555360443678910)) (node (node (lf 50031738724379) (lf 1144034160575987740) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192430) (lf 124805307629600) (lf 105015844192430) (lf 105015844192430)) (node (lf 8707908163813707907236) (lf 936845484885475376) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359023)) (node (node (lf 2751782949) (lf 131955757547606) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022438075651555408) (lf 7047094345) (lf 7047094345)) (lf 8389501029) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 139654083887216) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 6493947545257412608012) (lf 13893198019) (lf 13893198019)) (lf 8523735143)) (node (node (lf 13624254603) (lf 1116987274514333740) (lf 13624254603) (lf 13624254603)) (node (lf 797232803100295312) (lf 9298276018015710412876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1794259) (lf 8560009907512451268628) (lf 1794259) (lf 1794259)) (lf 17114800375)) (node (node (lf 14161207443) (lf 14630469660) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 1022438071222370318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846287601692) (lf 8117360113933724549152) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3293449)) (node (node (lf 51129505521685) (lf 131952938975276) (lf 51129505521685) (lf 51129505521685)) (node (lf 466993) (lf 1022421580158320678) (lf 466993) (lf 466993)) (node (lf 57731273498665) (lf 972880879511109688) (lf 57731273498665) (lf 57731273498665)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 102263507337244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 9372026947921477763116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 6936714439023520940044) (lf 130306155323533) (lf 130306155323533)) (lf 62129722695761)) (node (node (lf 918813498284261508) (lf 927841587856785462) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 9298276025712291807322) (lf 33538930286629) (lf 33538930286629)) (node (lf 120960776290452) (lf 8560226080294565445652) (lf 120960776290452) (lf 120960776290452)) (lf 136905775456473)) (node (node (lf 10256777027746147745798) (lf 1135002771930857500) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094009373) (lf 1022401787874983958) (lf 4094009373) (lf 4094009373)) (node (lf 139652608213198) (lf 8560226086891635212320) (lf 139652608213198) (lf 139652608213198)) (lf 3293461)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1044959919931719728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803241) (lf 8117504248913009967172) (lf 136905372803241) (lf 136905372803241)) (lf 3440975))) (node (node (node (lf 1630343) (lf 11678031918) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 9297996781644673400884) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 8560136003903971360780) (lf 114912858267791) (lf 114912858267791)) (lf 1085498367650955440)) (node (node (lf 1187857) (lf 1035953267547095140) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9372081028500401651824) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430036119) (lf 6936696432321592819738) (lf 14430036119) (lf 14430036119)) (lf 8389500989)) (node (node (lf 5972893717) (lf 1035941170838618140) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 124804904976410) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 882796790993584166) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1022424880303865918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941707) (lf 3391835))) (node (node (node (lf 1384581) (lf 15436128358) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 9372080998813587701818) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 8117423154432903200782) (lf 14027448525) (lf 14027448525)) (lf 1126035161941164210)) (node (node (lf 11879456909) (lf 1144040758115811430) (lf 11879456909) (lf 11879456909)) (node (lf 94300641405253634983526424) (lf 1022435872064864268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 8560136011600552755226) (lf 16711885001) (lf 16711885001)) (lf 1040505)) (node (node (lf 119857170497674) (lf 1144039658134208540) (lf 119857170497674) (lf 119857170497674)) (node (lf 139650796011694) (lf 1022425977802244128) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731273252903) (lf 7231970450385677025328) (lf 57731273252903) (lf 57731273252903)) (lf 3309873)) (node (node (lf 3288670245) (lf 125358956118106) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1044959922884509788) (lf 14564270279) (lf 14564270279)) (lf 8389500973) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 7527055302971760164908) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 7674539165976971395084) (lf 1679437) (lf 1679437)) (lf 8523735087)) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 1080961228892078224) (lf 8486466157483194499150) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 7674638249566820237332) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 1220629) (lf 16643981340) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 1022407285298987028) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 936836688792453152) (lf 14832853197) (lf 14832853197)) (lf 3244301)) (node (node (lf 33537050976269) (lf 100067235512366) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 990896377800671288) (lf 66528037642341) (lf 66528037642341)) (lf 3195205))) (node (node (node (lf 565253) (lf 125351036682247) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 9297996778346138517550) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 792710503989641228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7583965233)) (node (node (lf 1171471) (lf 1135009369605242938) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9371981942711529554020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8117261029244364079126) (lf 1761367) (lf 1761367)) (lf 136905708339416)) (node (node (lf 118209782145171) (lf 1116991671687872540) (lf 118209782145171) (lf 118209782145171)) (node (lf 139100906021045) (lf 124804636540950) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777873) (lf 7010510435711887654948) (lf 1777873) (lf 1777873)) (lf 3227927)) (node (node (lf 88253503491431971867082756) (lf 102266795671606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 124807857881144) (lf 125907840344261) (lf 125907840344261)) (lf 9150634525732254580904) (lf 3244369))) (node (node (node (lf 598033) (lf 12214919222) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 9372080995515052818484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 7969930265536739541004) (lf 13893165199) (lf 13893165199)) (lf 958515)) (node (node (lf 5435957263) (lf 1117018059967332357) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 1022399588180606988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248486510616) (lf 8560009910810986151962) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 139105000063196)) (node (node (lf 10268893333) (lf 1144027563506122780) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 1022425977399590938) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 7231979452087373643814) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)) (node (node (lf 100617059377319) (lf 136353133035596) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 1022431477776384068) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3539291))) (node (node (node (lf 1646737) (lf 16644087928) (lf 1646737) (lf 1646737)) (node (lf 3288719405) (lf 9298086866831360507980) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 6493947549655459119124) (lf 14027448465) (lf 14027448465)) (lf 8389566565)) (node (node (lf 14027202705) (lf 1144046255808168048) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 1022399588314824718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 8117504225823265783834) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1024113)) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228325409) (lf 1044959918857977888) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 8117414165925346115632) (lf 131407277777095) (lf 131407277777095)) (lf 3473719)) (node (node (lf 7046832169) (lf 139652607492186) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 5682263784414951669772) (lf 15638012101) (lf 15638012101)) (lf 16175177933) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 720652909951582220) (lf 51132458639373) (lf 51132458639373)) (lf 16175194319)) (node (node (lf 24740957921293) (lf 1035923580733145134) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 9372081009808703979598) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 936830091722686484) (lf 14564352149) (lf 14564352149)) (lf 16577781943)) (node (node (lf 10182836931263069331460) (lf 837764092583575580) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064504365) (lf 1022420479438716948) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 8117414157129253093408) (lf 2072797) (lf 2072797)) (lf 3211535)) (node (node (lf 85837127663781805736280076) (lf 117659421818926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 1022420481317765168) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 7231979464182001549372) (lf 132506789404901) (lf 132506789404901)) (lf 3342661))) (node (node (node (lf 1613957) (lf 131950321729564) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 9371981913024715604014) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 8117360102938608271372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057856721)) (node (node (lf 81605370723237347941498886) (lf 1135019265209892940) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103366241173668) (lf 9372063007504822370404) (lf 103366241173668) (lf 103366241173668)) (node (lf 119311441748119) (lf 7674638250666331865110) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 963870386017198214) (lf 1144016568389681180) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1135011022429913260) (lf 1022431474689376278) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832836769) (lf 846766893926121508) (lf 14832836769) (lf 14832836769)) (lf 3490077)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 124809334456376) (lf 56630687948871) (lf 56630687948871)) (lf 1007725) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 13691314252) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 8486529194683838267446) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 8560280119092047478796) (lf 62127843434569) (lf 62127843434569)) (lf 2056439)) (node (node (lf 3288604689) (lf 1144039658604183652) (lf 3288604689) (lf 3288604689)) (node (lf 1107986125593821334) (lf 1022408384273760268) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384969) (lf 8117360110635189665818) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529086)) (node (node (lf 14563877013) (lf 1144031961552699420) (lf 14563877013) (lf 14563877013)) (node (lf 105015911309487) (lf 1044959918455324698) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 7674737338654227218470) (lf 130307766132901) (lf 130307766132901)) (lf 3391789)) (node (node (lf 8486322021408760414342) (lf 131955220676686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1022435875957178438) (lf 5436416069) (lf 5436416069)) (lf 1663147) (lf 3375461))) (node (node (node (lf 7379454317793767374980) (lf 17046741118) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 9371927886321861476428) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579089) (lf 7674539170375017906196) (lf 132505178579089) (lf 132505178579089)) (lf 8121147479)) (node (node (lf 1812111379) (lf 1144052852877934716) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 1022408384407977998) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 6936714450018637217824) (lf 14832853147) (lf 14832853147)) (lf 3326211)) (node (node (lf 15944730714125) (lf 1135043453861691420) (lf 15944730714125) (lf 15944730714125)) (node (lf 516129) (lf 1022420480512458788) (lf 516129) (lf 516129)) (node (lf 131407143297191) (lf 7674728336952530599984) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 15637749927) (lf 138553766936676) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 7010429357724455305228) (lf 5302231115) (lf 5302231115)) (lf 15906676909) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 139653412798566) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 7969669056758351577100) (lf 13758980291) (lf 13758980291)) (lf 1957999)) (node (node (lf 9597722763) (lf 918828890909671468) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849681) (lf 9150621000632472748108) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 7010483405318030360596) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 14161191059) (lf 13690830876) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 1022425976594284558) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398229021) (lf 6936768493214165762080) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 51131384569883) (lf 113261241024556) (lf 51131384569883) (lf 51131384569883)) (node (lf 499761) (lf 1022413883576811558) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 8560280138883256778800) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 1335443) (lf 1105948) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9150566939844758159404) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 8117288045344570212364) (lf 121510062301381) (lf 121510062301381)) (lf 17114718383)) (node (node (lf 81000834017453136196747268) (lf 1144009971924451374) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824099) (lf 9298239994716249522262) (lf 12550824099) (lf 12550824099)) (node (lf 14564237461) (lf 8117414150532183326740) (lf 14564237461) (lf 14564237461)) (lf 8120901689)) (node (node (lf 810731505810817156) (lf 1026916379263352860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074925) (lf 1022435872601735188) (lf 4094074925) (lf 4094074925)) (node (lf 1761487) (lf 8117450185926272122912) (lf 1761487) (lf 1761487)) (lf 3195157)) (node (node (lf 2617548835) (lf 138550143057966) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1022431476434206768) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 8560262131081817030716) (lf 136905372803301) (lf 136905372803301)) (lf 3440973))) (node (node (node (lf 1171591) (lf 139646903238684) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 9150404814656219037748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 990868890009927692) (lf 14027448523) (lf 14027448523)) (lf 1085498367919587504)) (node (node (lf 7600842263877932630150) (lf 1135024762768031830) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638441930791) (lf 9372063008604333998182) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134471) (lf 8117504223624242528278) (lf 14430134471) (lf 14430134471)) (lf 2056379)) (node (node (lf 5972893719) (lf 1144026463994478620) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1022407285701640218) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 8117360117232259432486) (lf 843875) (lf 843875)) (lf 3326241)) (node (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393167559) (lf 1022435875286089788) (lf 118211393167559) (lf 118211393167559)) (lf 109412288176133264657432618) (lf 3277145))) (node (node (node (lf 1646727) (lf 14630821978) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 9371927876426256826426) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540220432) (lf 6936768483318561112078) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1859795)) (node (node (lf 11879456911) (lf 1117019159478976519) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 1022424876948422668) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777817) (lf 7674692296060883664922) (lf 1777817) (lf 1777817)) (lf 8523849841)) (node (node (lf 120409073868947) (lf 1080989262411497500) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196298414) (lf 1022420480244023328) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1044961022799544484) (lf 972874282441310256) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408175)) (node (node (lf 3288670247) (lf 136353804124246) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1044959922079203408) (lf 7047159881) (lf 7047159881)) (lf 7315693645) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 138555109113976) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 693631312187310092) (lf 13893197963) (lf 13893197963)) (lf 7449927759)) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 1080961229026328744) (lf 9372062994310682837068) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728707) (lf 6494001592850987663380) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 12013756563) (lf 15301640220) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 1044959917650018318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810651) (lf 8560081971703559094304) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 33537319477261) (lf 136350985551916) (lf 33537319477261) (lf 33537319477261)) (node (lf 466977) (lf 1022424878693253158) (lf 466977) (lf 466977)) (node (lf 66528037642343) (lf 990895278289027128) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 106501) (lf 113254932381701) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 9298276000423524368428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8117306059743079727116) (lf 121509793800333) (lf 121509793800333)) (lf 7584161873)) (node (node (lf 7527046280383705464964) (lf 1026920779524898870) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286613) (lf 9372063002007264231514) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761350267028) (lf 8560262109091584475156) (lf 118761350267028) (lf 118761350267028)) (lf 136905708339416)) (node (node (lf 84023517546404981246148614) (lf 1144009971319816220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107757) (lf 1022405086409916438) (lf 8389107757) (lf 8389107757)) (node (lf 1810649) (lf 8117540257918819696672) (lf 1810649) (lf 1810649)) (lf 3326229)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 124807186710584) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9150666052579048063176) (lf 8117540284307098763344) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359))) (node (node (node (lf 139271) (lf 11678048302) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 8486430114392524308532) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 8117423153333391573004) (lf 14027448463) (lf 14027448463)) (lf 1085497268139327664)) (node (node (lf 1140973581) (lf 1035953267681312868) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 9372081032898448162936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 7010483408616565243930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389369917)) (node (node (lf 3825475609) (lf 1080977167783411740) (lf 3825475609) (lf 3825475609)) (node (lf 4228309039) (lf 1022420479841370138) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 990883183661088806) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 88858040197222780681601030) (lf 113263388508236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 1022431477373730878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941675) (lf 3440987))) (node (node (node (lf 1646725) (lf 15436144742) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 8043708269816829296716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 8117450176030667472910) (lf 132505178595533) (lf 132505178595533)) (lf 8389599349)) (node (node (lf 14026940557) (lf 1135039056419192944) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 1022438071088152588) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 8117423161029972967450) (lf 16711884953) (lf 16711884953)) (lf 1040497)) (node (node (lf 119859250946194) (lf 1080990361923141660) (lf 119859250946194) (lf 119859250946194)) (node (lf 4228358201) (lf 1022431475360464928) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798918) (lf 7305757426680649449520) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565)) (node (node (lf 3825541157) (lf 131956025983066) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 5903597691702104670220) (lf 15638012103) (lf 15638012103)) (lf 7315497005) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7600842279266732589100) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 8117261023746805940236) (lf 51132727140421) (lf 51132727140421)) (lf 7449731119)) (node (node (lf 13624369291) (lf 918829990421299246) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 9150548944137946316878) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8117360107336654782484) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 83417800140907063963435012) (lf 16912449564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094124077) (lf 1022408384810631188) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 990879885126205472) (lf 16980353243) (lf 16980353243)) (lf 3260685)) (node (node (lf 51129237020685) (lf 102266258800686) (lf 51129237020685) (lf 51129237020685)) (node (lf 97322144410151951708749891) (lf 1044959919260631078) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738633) (lf 990900775847247928) (lf 66527500738633) (lf 66527500738633)) (lf 3227973))) (node (node (node (lf 1155205) (lf 125353386082332) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 9371783754641110941742) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 6936768482219049484300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449)) (node (node (lf 43433863553039) (lf 1144016568860000314) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995733) (lf 9298240002412830916708) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 8117288050842128351254) (lf 48934106488855) (lf 48934106488855)) (lf 16712007896)) (node (node (lf 819738705199775878) (lf 1144013269854748700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139100906021037) (lf 1022420479572934678) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777825) (lf 8117315080136474017828) (lf 1777825) (lf 1777825)) (lf 3277079)) (node (node (lf 88255274414891845003001860) (lf 113261912113206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 124808529051704) (lf 15369609413) (lf 15369609413)) (lf 9150666052579047833768) (lf 3260753))) (node (node (node (lf 335897) (lf 12483338298) (lf 335897) (lf 335897)) (node (lf 97318524510351) (lf 9297996782744185028662) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 8117504218126684389388) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 811059)) (node (node (lf 2214731789) (lf 1117018060839911524) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 1022401787203895308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691900403601495359512) (lf 747682204297248794) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139105000063164)) (node (node (lf 10805780631) (lf 1035945568885194780) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 1022431474957811738) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 7305766428382346068006) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711)) (node (node (lf 127005875364007) (lf 138552156323916) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 1022435875822960708) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3342685))) (node (node (node (lf 1384601) (lf 16644104312) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 8855401037858544992332) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 693635710233821204) (lf 132505178579145) (lf 132505178579145)) (lf 8389566517)) (node (node (lf 7674638256168252850316) (lf 1135043454465704056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124558541550600218) (lf 1022401787338113038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191309338) (lf 8560226083593100328986) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 991345)) (node (node (lf 18143888236557) (lf 1117024657037197340) (lf 18143888236557) (lf 18143888236557)) (node (lf 516153) (lf 1022408385884373028) (lf 516153) (lf 516153)) (node (lf 135805324288199) (lf 8560136023695180660784) (lf 135805324288199) (lf 135805324288199)) (lf 3522871)) (node (node (lf 7046897705) (lf 126459138850916) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 5903624713299868942348) (lf 14564335817) (lf 14564335817)) (lf 16175177901) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9371756731943835041836) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 6936696424625011425292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194287)) (node (node (lf 42334217805837) (lf 1080959577006932014) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 8855419057754612645974) (lf 12550840499) (lf 12550840499)) (node (lf 14832787653) (lf 972858889278521364) (lf 14832787653) (lf 14832787653)) (lf 16577650871)) (node (node (lf 99516071190675) (lf 918828887084204060) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860085) (lf 1022421578950361108) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 8560136014899087638560) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 85837127663780156267462668) (lf 119858445107246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 1130506872374657072) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 7674701321951836094524) (lf 136904835916005) (lf 136904835916005)) (lf 3162439))) (node (node (node (lf 122887) (lf 131948911755271) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 9372026949020989390894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 8560081960708442816524) (lf 1695823) (lf 1695823)) (lf 132507057856689)) (node (node (lf 9961593105863934074886) (lf 1144026464464650316) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103366241173652) (lf 9372081021903331885156) (lf 103366241173652) (lf 103366241173652)) (node (lf 14564384967) (lf 990874387568066582) (lf 14564384967) (lf 14564384967)) (lf 1007675)) (node (node (lf 963870385950048390) (lf 927853678659469340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551150198964) (lf 1022435872735952918) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832771233) (lf 891802890870915108) (lf 14832771233) (lf 14832771233)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 138550679928886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 127558583386168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 893003) (lf 3473751))) (node (node (node (lf 1106053) (lf 13825515598) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 9372026953419035902006) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 6936669404126758780942) (lf 62127843434513) (lf 62127843434513)) (lf 2023651)) (node (node (lf 5436088337) (lf 1144039658738401380) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 1022413881831981068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 8560081968405024210970) (lf 16711885015) (lf 16711885015)) (lf 17114783983)) (node (node (lf 14563942553) (lf 1080983764853276700) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866551) (lf 1022407286104293408) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108474179749) (lf 8117540261217354580006) (lf 128108474179749) (lf 128108474179749)) (lf 3440941)) (node (node (lf 8486322024707362447494) (lf 136353267253326) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 1022438074980466758) (lf 5973286981) (lf 5973286981)) (lf 9224444023323630321834) (lf 3424613))) (node (node (node (lf 1138699) (lf 17046757502) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 8486529206778466173004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948553) (lf 8117261028144852451348) (lf 16174948553) (lf 16174948553)) (lf 8121147447)) (node (node (lf 1812127763) (lf 11543085084) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 1022413881966198798) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698504347) (lf 8117306070738196004896) (lf 14698504347) (lf 14698504347)) (lf 3514795)) (node (node (lf 33537051025429) (lf 1144050653250650140) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094107697) (lf 1022421580024102948) (lf 4094107697) (lf 4094107697)) (node (lf 135805189808295) (lf 8117450194722365145136) (lf 135805189808295) (lf 135805189808295)) (lf 3359035)) (node (node (lf 11879653541) (lf 139653278580836) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 7674512144379207122956) (lf 5167996995) (lf 5167996995)) (lf 16980484301) (lf 3424627))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 136355548954736) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 8117243009348296425484) (lf 14698520779) (lf 14698520779)) (lf 7584211023)) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 9298239989218691383372) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151171) (lf 7674566191972782178324) (lf 5839151171) (lf 5839151171)) (lf 7986798647)) (node (node (lf 10403111059) (lf 13825064988) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 1022431474152505358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 7010555469509138186272) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 499745) (lf 124805710282790) (lf 499745) (lf 499745)) (node (lf 62129454243941) (lf 855787287454646328) (lf 62129454243941) (lf 62129454243941)) (lf 3522875))) (node (node (node (lf 1597587) (lf 95666437472284) (lf 1597587) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 9298140892434703007788) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 8560009903114404757516) (lf 114912724033677) (lf 114912724033677)) (lf 16040714415)) (node (node (lf 81000834017453136398098436) (lf 1135006071070359604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 9298239996915272777818) (lf 12550824083) (lf 12550824083)) (node (lf 14832672917) (lf 8117423157731438084116) (lf 14832672917) (lf 14832672917)) (lf 66527500640313)) (node (node (lf 1237015) (lf 1035923578652311580) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 1022438071625023508) (lf 4094074909) (lf 4094074909)) (node (lf 2089175) (lf 8117459193125526880288) (lf 2089175) (lf 2089175)) (lf 3227925)) (node (node (lf 11208532131) (lf 139649654702126) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 1022435874480783408) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789388489) (lf 8560280145480326545468) (lf 132506789388489) (lf 132506789388489)) (lf 3457357))) (node (node (node (lf 1237127) (lf 11543814188) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 9297978767246163886132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 7010609501709550452748) (lf 114912858300559) (lf 114912858300559)) (lf 8892402629997261095088)) (node (node (lf 927837190414786694) (lf 1117012563281772634) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638441930775) (lf 9372081023002843512934) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134423) (lf 6493974574551758274586) (lf 14430134423) (lf 14430134423)) (lf 2072701)) (node (node (lf 2214797333) (lf 981897974504865820) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 1022408385213284378) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 8560081975002093977638) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1022438074309378108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958125) (lf 3342681))) (node (node (node (lf 1187973) (lf 14630838362) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 9372026955618059157562) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 8117360104038119899150) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1859763)) (node (node (lf 14026940559) (lf 1135033558861054054) (lf 14026940559) (lf 14026940559)) (node (lf 8120639543) (lf 1022425976460066828) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 7969840201240773361690) (lf 16711885001) (lf 16711885001)) (lf 1040509)) (node (node (lf 120409073868939) (lf 1117018059967332380) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796044470) (lf 1022421579755667488) (lf 139650796044470) (lf 139650796044470)) (node (lf 1062975421309026468) (lf 990888681219227696) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457327)) (node (node (lf 3825541159) (lf 138552827412566) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022438076188426328) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 3539303)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 139654620758136) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 6936669403027247153164) (lf 14698504387) (lf 14698504387)) (lf 7449927727)) (node (node (lf 11476787339) (lf 1144008872278605868) (lf 11476787339) (lf 11476787339)) (node (lf 1080961229026328720) (lf 9372081008709192351820) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728659) (lf 747678905762365460) (lf 1728659) (lf 1728659)) (lf 16712130775)) (node (node (lf 14161240211) (lf 15435874332) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1022401787740766228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 846764694902865952) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 51129505521677) (lf 138550008840236) (lf 51129505521677) (lf 51129505521677)) (node (lf 401441) (lf 1022425978204897318) (lf 401441) (lf 401441)) (node (lf 62129454243881) (lf 1044938474622779448) (lf 62129454243881) (lf 62129454243881)) (lf 3424579))) (node (node (node (lf 172037) (lf 113258757996572) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 9372062976718496792620) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 6494001588452941152268) (lf 130305886822541) (lf 130305886822541)) (lf 7584161841)) (node (node (lf 918828891447050372) (lf 1135007170581987382) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 9372081016405773746266) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960373522580) (lf 8560280123490093989908) (lf 120960373522580) (lf 120960373522580)) (lf 16712122600)) (node (node (lf 10256777044238889312262) (lf 819754091852234780) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107741) (lf 1022408384944848918) (lf 8389107741) (lf 8389107741)) (node (lf 1810641) (lf 8560280130087163756576) (lf 1810641) (lf 1810641)) (lf 3162391)) (node (node (lf 55528357437477) (lf 138550545711156) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 124807320944696) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052579048063144) (lf 8560280156475442823248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178833))) (node (node (node (lf 204817) (lf 12080685108) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 9298276004821570879540) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 8117450174931155845132) (lf 13893198023) (lf 13893198023)) (lf 958563)) (node (node (lf 2214731791) (lf 1080989263820882020) (lf 2214731791) (lf 2214731791)) (node (lf 105015642841239) (lf 1022395190134030348) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7674566195271317061658) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 5972959257) (lf 1117005965339246620) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1022421579353014298) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1044926379994841126) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 88859811084653856798556166) (lf 119860458373196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1044959920871243838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958115) (lf 3473755))) (node (node (node (lf 1253521) (lf 16107217008) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 8855365009061525962828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 8117540248023215046670) (lf 132505178595529) (lf 132505178595529)) (lf 8121131109)) (node (node (lf 11879587985) (lf 1135039056553410672) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399003) (lf 1044959917515800588) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 8560145018799807512602) (lf 1794139) (lf 1794139)) (lf 8389599345)) (node (node (lf 119859250946186) (lf 1117019159478976540) (lf 119859250946186) (lf 119859250946186)) (node (lf 4228358177) (lf 1022435873407041568) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798886) (lf 7674692308155511570480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717)) (node (node (lf 7046766629) (lf 136354072559706) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 639588116658765836) (lf 14027399365) (lf 14027399365)) (lf 16175177957) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 9371729710346070769708) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 8559982881516640485388) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343)) (node (node (lf 7453250302387237781643) (lf 981880385204600878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 9298140911126400680014) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8560081965106489327636) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 10182728842672787832836) (lf 17046683676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124061) (lf 1022413882368851988) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766861) (lf 7231970441589584003104) (lf 139103053766861) (lf 139103053766861)) (lf 3326221)) (node (node (lf 51131384569877) (lf 112161863598126) (lf 51131384569877) (lf 51131384569877)) (node (lf 13356277955) (lf 124806381371440) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 990906273405468728) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741))) (node (node (node (lf 1220741) (lf 126450682527751) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 9298140893534214635566) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 7231916387398939181068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192074417)) (node (node (lf 9961448974183116652550) (lf 1026932874152804428) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 9372026978707803340900) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 8117315072439892623382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 1144014369366392860) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100905971885) (lf 1022424877619511318) (lf 139100905971885) (lf 139100905971885)) (node (lf 1712289) (lf 792723698129174564) (lf 1712289) (lf 1712289)) (lf 3326231)) (node (node (lf 88255274414894044227608580) (lf 119858981978166) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 124809065988152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150666052578913616040) (lf 3293521))) (node (node (node (lf 598041) (lf 12483354682) (lf 598041) (lf 598041)) (node (lf 105015240155303) (lf 9371783759039157452854) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (lf 679987)) (node (node (lf 3288473613) (lf 1117018059967332359) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 1022405085738827788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549304248486395928) (lf 6936768489915630878746) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 139104999932092)) (node (node (lf 14563877015) (lf 1080981565829988380) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 1022435873004388378) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 8117423167627042734118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863)) (node (node (lf 6715398561535624495238) (lf 139651667968076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 1022438074846249028) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3318163))) (node (node (node (lf 1646745) (lf 16912523388) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 8855419052257054507084) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 6936669407425293664276) (lf 16174948557) (lf 16174948557)) (lf 7852564533)) (node (node (lf 1204243) (lf 1144050653720461432) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 1022405085873045518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 8117540254620284813338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195139)) (node (node (lf 33537319477275) (lf 1135039055815114780) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228259873) (lf 1022413883442593828) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288167) (lf 7674701315354766327856) (lf 135805324288167) (lf 135805324288167)) (lf 3178809)) (node (node (lf 11342766245) (lf 131956697071716) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 666609714423037964) (lf 15638077641) (lf 15638077641)) (lf 16980484325) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 1105925) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9297996777246626889772) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 7010483400919983849484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114718439)) (node (node (lf 80999653353768227677749252) (lf 1116988374025961518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 9150611998930776129622) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 990873288056438804) (lf 14161584277) (lf 14161584277)) (lf 2039929)) (node (node (lf 10268876947) (lf 1135001672419213340) (lf 10268876947) (lf 10268876947)) (node (lf 33539064438813) (lf 1022424877485293588) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794263) (lf 7674701306558673305632) (lf 1794263) (lf 1794263)) (lf 3260687)) (node (node (lf 1318945) (lf 126455514972206) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1022421580829409328) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 8560145037491505184828) (lf 136905372803303) (lf 136905372803303)) (lf 3260743))) (node (node (node (lf 188423) (lf 136348368306204) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 9372062977818008420398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 846753699786588172) (lf 44535523106831) (lf 44535523106831)) (lf 132507057660081)) (node (node (lf 113811198713999) (lf 963883579015348302) (lf 113811198713999) (lf 113811198713999)) (node (lf 99517749035156) (lf 9298240003512342544486) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564384919) (lf 7010609507207108591638) (lf 14564384919) (lf 14564384919)) (lf 2072827)) (node (node (lf 1677910037) (lf 1080976068271767580) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198956) (lf 1022438071759241238) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564335777) (lf 792724797640802342) (lf 14564335777) (lf 14564335777)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 139650191573046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1022424880169648188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 892971) (lf 3178841))) (node (node (node (lf 1187975) (lf 13825531982) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 9298276005921082507318) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540220488) (lf 7674566188674247294990) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2023635)) (node (node (lf 5436219409) (lf 1080990363332509798) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 124803965452300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 846761396367982618) (lf 16711885015) (lf 16711885015)) (lf 17114783935)) (node (node (lf 972865490711134356) (lf 1117012562409111580) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551866543) (lf 1022408385615937568) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040516) (lf 846773490995888176) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 138552290541646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 1044959921408114758) (lf 7047028805) (lf 7047028805)) (lf 7584194661) (lf 3457381))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526737) (lf 8855464088253328293964) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948497) (lf 6493974571253223391252) (lf 16174948497) (lf 16174948497)) (lf 8523800679)) (node (node (lf 10134659219) (lf 11677319196) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 124804099670030) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 6494001599448057430048) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 51129237069845) (lf 1144052852273938460) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094107681) (lf 1022424878559035428) (lf 4094107681) (lf 4094107681)) (node (lf 9076870068535266394310) (lf 7674737344151785357360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 15637749925) (lf 131956831289446) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 8117234002149041668108) (lf 6107537483) (lf 6107537483)) (lf 16980484269) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p23145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a425c05d00d6005c70681d7191e196c4258cd511620d9445188eb069a352266ac68b06c639c2618c2071bf521ae1038db29097017403580171c1a075c64788770076157c03380150026196c425828b18621a2c30c8e710c8a16146e7886b113222443b7887e98633a8c46d484b80ba01ac00b81d7006a00e4107824518621a2c73882fd109621ae428886b006e0b840e58cd5104530c602e806b002e075c45888a3108a23ac17081cb1861323e2cf868d1cdd30c601b8035191e34040c38c3099ab335464781731a01383673b8e0c9d4f186c23886489d4b185c3224ea380ce01ac14582a90072228c447832904e606c41a18d389d430d747384e9f8fb6155474ec5850d5d383643b865b1c1a3a723d6c7f90f593a763488e711d371b9c43d4e0d90ee0aa43738e0d067a0ca401b8035002a004c0b48e9b18ee320c5fc817510453a6e00a801302d20ca401a88231d333a5c60e817b19953a5e0b98187181d38361ae887a888b111400980190a463832744c6911ccd1dbe0d8876e9d0f06c47444d4983960b846a447738ee63a1a74ac29d057d1f7e34583668edf179c2a18677064a0a54170855505661f7c3fc876e9d270d0c1834e91867e0b02747c205062a37ea746c6b90c161b6a745c03500720a0410582409d1319dc2a185e704e6080c192855504521f74403875c9cdb09cc7364e87852a0b841664e858ba619223b3c7670f053a0e01b803910330a6c15f476390321d8a740c6651cff00dc01d87189cfb078c5ca4e539ca6016a73dc25504b60c3a73cc05b1ca6029a73bc06900ce068a73ac61d04260d6c1374e7380ce01ac1454e718c321b8a6a5c039007634c46a785511a9539be30b85809cdb080c1294e6b8c3611c43214e698d1e137c3564e6789c61ab22afc5470abd1f8e3f188070f55399615082d68abf16942af4e638ff21f7a38cc4e3095902e601e880b0e3202e2730c03d01711c1e400870700b51d163dc81a10f121d123e8c4670fa2016a71ac05b1c6a06ca12bc25703b1397e71f86b09cbb1efc397c80b0e5d396e3f287ce8ff720443fd8658915710fc45548bf887e12d445f4e49834239243994e599caa045c72bc7c10e4b20343924e5587ba135a729ce410e09394607c812a8e7f055c09a47118e7e1c42727c4ed08fd28ce1a88a328ee3201c3b84a1b864e0cac50d4e4d8cee1ff640387fd0cb11f0e40087c29c97202c38c4e4990021d02723c36704cd39161a5834f14a9390e3f287828f7b1a1425b87bd0ad91ec63d88e41901a1c4271fc15d01de01ea71ec5a50d5d38ee078807a9c7313b4358465b8cb638de27186b09c6b1d243824e3389ae1c2602d87090f891f463e8870691bb1f0c3e8c8010f65170646d88dd00f511fe23f807a82df1a0424284f30fa21f643c2881d05ea170436d416d82de007c0b64e31850218741354e2f85ea1e1c27c4e2d873a0e5c2544409854e0a942044e118d82189470847878f0e1e343e94e2b8d821a4c30f86e29bf31b0c6fc4df78d7e37da70bce170dc51eee40387ba9b7b1af40b185051b7938a63c687868ee71dcc3f2c7f90fc937ee35e83471bf5389e3d385dc9bff15146ff4e2581ca030a711c5d50cca13fa710c3bb0ad9387e1f9807a8a27101c245851309fd387624284f09c371c2402d477b8fae1dea70cc5790b651c0638087589c2f198418347f38fe6171270ac2130bb91f2640c87c8827b041c09e428f891a123c015428d851e01c41464e138bea0d0a206c61b0bb9102e206840b005515c62a285709c230d7c371436186c21b8a707c5490a9a07623f6c7010fda17123f7c5c504a61fbc40887649c1b11dc20846fd8dfa1f423e5c8110f95382e04a8165081e00aa204c409080a00aa704c02702d50e7e04a839f021e00aa703c3350bfe08fa40dce0310351e9e2a5854d00551e8e3fc87a6883f1e8c20f4769842609aa37fc6ff0ed138161be82cc9c07201c3f14e01840e094a6ffc3bb0ae11ef63f287f90f7937f62e287cf0ff21fca6fdc29905e137e628a86d29bef146c36947a38f9220643d14df58f92206440747678ff21d9a6f9c1d70c46076a6f8c04903ae188c6e047098fee1c226f7c397079137b601c81f7034e0702054c035046e02a26f5c7250e7f203439f4de9820a040c3354de7853a0c1a6f2c1350d3a04da6f1c29b05b1378601b829b054604926efc5370c9113262bc83ed099115ee2a4857b0bb937760d381be9bb7012c1cd8403078d0836024820b041a07626ecc5470a960eda6ebc1f903ee08fa6eacb6b07aa2db2227c44f07360f1a6e9c6c5041e1772264c0490991374608081249b9f05a40b5830509fa1772264c1db00520f2a262c4c9098a19aa6e6c04b07da01ea695c62f0c6634aa6e5c5490d821a4c3354dc98476370a6e3cdc30156180411f4dc581d2068a6e1c03501511d2640687489b8307dc02481a703b536fe02481f903b91e76405879c8ca31adc2de84f505e61f243298701101e1b3a2dec6b70efa1e1438086fd101e1f4427984f50ca216f43674dbd85ee195c27b4dbb8d7e17dc36a4d9d87ee01ea2dcc5b90b7e196417887fd100e1e026cdc8190ef9311e6cd8c47082e36726dcc29d058136de2a3855e9b6b151c1da85668eff20443bf4db3852e0bc26d8c29905ed066e195809d033516be0378075052516b62d680790b5d) (q (ReplayFast.packedGroup 6 0x31a28ec5fd0a3a1b4a710c4850a0638761ff84f09c2f08042d84dc7880213c26dec5e30d9d36c610085b48f571eac3dd84b69a7703940634cfb84061f52647c397079521a633b886890d7010c73b4811805a39e2406c6bd1c5d202e0228e6e900f151c69d48058546323a3dec5450f79200623e8e4e8fff0ffc6de416f8d7a05ba2ddc0351b8d16e62dd85b88ff31a1471047f78d82385a3fac6c11d410d8636083608fe7062c67d47f18d8a39ea3f5c1891d2d1fa635e886a8fbb00fc72842578092095a3ecc6bb1c390bd635e82f48aa7150c2a94115805e04522b6c5450ad906d601881b4836700c40d943a980660ea21d3c033074d0eae01983aa814700b405140a5805a029204fc02d013d028601680a0814f00b4053412d807e04b2095c03f025504be01f812e825300fc0944119805e046205bc03d016d02ee01e80ba817b00f405e41cf8082073a0e8c04103a1073602081cc823700bc08d43ad80660eb20dbc031036d045e01781168faf1af46d843bf80860efa1e0c04307810ef602183bc8787010c1e1475b90221d6a37bc7f70ded1e5e3fb87968eab1fdc3aa474b8fee1d2a38ac7f70e291ed63fb87e88e3f1fdc38f479f8fee1ed23cac7f70f3d1e3640087948ea720043a9473390021cca393c8010e4d1dd63c687748ec31e343b0473b8fb21cea3eac7f90fe50e5640383948f8f201c402476d900e1db23dcc8070fb91e263c487d48f371e243cd47a18f121f1a3c9c7890f711e3e3c487a08ed71f5c3f547578fae1daa3a7c7d70ead1d363eb874c8db7203436d470d901a1e4a385c80b0e9d19663ff86588b8b1fd42e247058fe217121cac78f0729016e386805a8e071c2c02d46fb8e0a016a37cc70300b5004637d80108def1be400846db8dee0042178c6bd05e10bce35e82f285ef1af417b46cf8d6e1b3a35cc6b90db513d635d84f489f31aec27c44f18d7613c2279c6bb09e513de35d84f68aab150c2aa45578a86155a39fc0470e7d211636088449ce31b047384e25808a3892475c5f311d538c61058e309bcb011c6f24df183ee37c26f9c0491be502a607580a89bdf012c6f74e07841e381a09ec0470279379e3628de6889f012c2274ddd83ee3772264c1fb0991374601b8dd09b93021c6e441d78092075a0ecc04903b1076e02481da83bf01240ef43cb80960f2a1e7c04b079d0f2602583c8878f012c1e343cd80960f32371c6c10dc5077602481dc837f00e40df430f8d8a0c3a27fc6c309fd1b5e35f86d6815f00d405740ab806a02aa1d0c54b0741049601b8124818b011406240c9808a03222c1c5490b0504de02381368273011c09c413b808e04ea063c045018d030602280c08187011406140ad806a02b2058c035016104d602381348ac3151c2b045658a8e15922c0c5490b0115fe2a4857e837b00e40de41c5807207120e0c0390381070e01c81c2876f00ec1db43078d8a0c1a184c6c506110c2e362830a861b1b1418645638a8e158a2b3c5470acd1b6635f86d88dab1afc36a46d38d7e1b4a223c045088d144e36185128abf17bc2af4e8b8bea3a2a711c6c31c45383e0248e0e9bb300ec6ec4e918d1638da73bc0df1ced3a0627186b49cff1ecc2344e7787aa1f42737c0c1011e024604885dc9cb3148c0b64e4389f605b2249c5d70432085c3358493092a00aa6fdc5d71bf538360a580331cb137ee2ea80970f4d354e6a08d5f059232e269ecd3d1a1e0e2c6824d3d871a0e3c6af4d31804e007c208476f85c21dbc0d88d3d0ad634c2223c0e7088e354a6d9c65d0d59354e04880c29a97011402482688453179c0d882289a7715342eb81c1048134ce2a18545156133fe1c68d0a994f1a3c26e86b0989b313465381871a4133ee0b98187182933560ab86b0991f30bc012810703b20b7a646cc1f190a06546904c2f808e012416f48eb8c3611b432448b58c3616a423786428adf15143078687039615ba3bec037007622d2380c7010ef921a62a18e9e908f152464748458d1639c2222c4451d162114423884f10d219a473f48db9d3231da434c03700723a42422c847088a21dc43486e7108921a63458e10908f21dc15484451d16236c19d83291d1600ec2af884711d606c443448eb80d2019c01c8d3b071a068c67d475f8ff21d7a46dc87705521114745865b0426236c47586611d2523ae2228e111d3621da46dc35f1d3522d627184b0909705ec5a144459d0221dc32d884b0dce111402e806b002e352c0eb8c8f0076157c66a88b490570cbc18c882a916b0174035801703ae00e401d88b11146236c4758365116a0d342a1860f0d0e072c6a98d330632081c2a88dfb1c8615ba222c06b00ce00d400980190076111442286191bbe14c429b85230a520a2c21d84111ba5211601b80391d2a22a2222c05d00d6005c6a581d7191e21143458e710c3201ac03380370072213c14e82c106620bec14585dd088a1922422c05d00d6005c0eb8067006e00d401c88b1114622a4475829d03960b04198828b111e21141398c2f191a061c67f4d4b9d06213a425c8770dce017403580171c1a075c647803b0abe019c01a80130032196c4258d4b0d16186473885311bbe148c29b8529051610ec2088dd306c5352e035805d002e075c45888a311b635264758d01869a0a5417085430c1e1a1c0e58d4b059a16143ba856f0f1a) (ReplayFast.packedGroup 6 0xf8c1ef8bd29c6b069471a4fe181aa03745744fdf805e00cc58f4fdd8036017c0554fdb808200f457d40c5810a03123abc6310ead3f667ec8bab03ca2e527ecc1f303d22e1225ec3eb09793f5e5b4817316a13e660aa81a29cbb019c7cc496782563974268496592ce1bd44b24fd582a63f52388c71103413f5607f81249fa717fc6fb4fd1976a2ec420b8ade9f9f007c0554fcd96962d141578b0e9f9715445b44fc9828204aa7e3c7970e693f16021803f16713f0e32e86650a92152c266844907913f067e086a10d462eda7e0cbbd0d4a2fa27dfc3f90b6525962a3854912da16244b24fbd8a8e15340ff81c09f7711347904dd985121922414c51d1bb11dce2a385491c2e3e9a25ec5490a9612f41e54757849a1d5a2b7c687069a15bc0e58772904f209c414807a9f7310947dbc3ef076d3ed62ff86d29f430b245964975806e3e824b7cb8316520abc5de49678a8e15244b389750b0e25ba7d9cad115da061c5934ad18316063c5684fb1977a0e245d54ba996e22eec1c48ba89f472fac0bc8fa29f5f076c1334fad97ca18cc5d54fab8b52190a7d4cb6316ba0abc5884fa79f4a2d8c1c58b609f4b0e341c78b9690d710fc4354fa396b62fac0c5818f16522bbc7d0c1011f3f021c3d34f9d8a8e15247cdc07700ea16c27ccc07101de03a440342f38fa638a41794e1987da3862384c70909a13e5e2e385cd04d53e563ca87c49c3307ec70c4f938f2e1f127c8c0eb1b853e3e1528217060d3e360ac81249f17160c756857e9f13159c0ff8db69f0f056c6e84f8581d603cc21b4f838be611ec07484389f03038c7514f7f895a10b42554f7d8be20ccc36a4f7b891219aa6face210a0637d2326c59f1da9192e32685c70c953b962f984770c851fe62a287f89a3f1a5c77243719a12347c1b88d129ef31a44772c6c51dc93dde0fe828a9eeb0a841834f738be237da7b8c59b0c2e190a7b7c7ed0eb119663ea86589edb197c24686ad1ed70fcc1db4f6989523d9e32f86b09ecb169435a47bd87761ef27b0c6c10d2e378e14d866a85e30814178473f8d3619aa10cc6691e76086418644bb8d22378a167cf6102ae04dc39f84bb059e3d7a7b1c5ab088a01ea7b0c10902163d7e355866a9ebb060c7924eff855e06ca6edc3cb078e376c77f4f5b821604243354f59810a03846e180ab1e42030420186270c0137960a981351bca37843354f5781c6068a21dc0f9023110d621d85cb08693d5621884230bb91d1606e874508c13cee152821706190f4e1e98393022e3cec1d34f538bf615827a8c0dd0f6611847a7c43d1e413d3638581cd049203027a5c02d01b21be2260c57509820f2a7a4c5cd0bb610e231ac63b0c6a17727a3c0fb02e6045a2acc3f30be615627a2c5ef0b6504be02c8055087e0ef409787378f1e1cda7a1c393074d1d5e381875704f93be603a8ef89e8304a400681cc9e7f0a4410086b49e7b197c2554ed78b8e174421c46018c023b5a052ce4101493cee3cd872c9543161c55040b9810602e279cc3d90e0d3c6e14d8f1a85bb17fc36c41d38092054c07f807b03a604d216ac2dd0cc20b5279bc14b01f212d40964f35834a013c028874f0ef61d340e882eb0b1206d2799c4990cd53cc622580c48ab315641db4f2f821a19aa796c0f9022d11ce23983c6856f0adc0924f2b810e02aa793c4491e4d3ca6049816a9e4f0f242cd84809e4b01fc73080a11c821c6a688c07f0175341e688838b1a0d3c8e25e83c69e43021407080c29e3f199c32e82da9e3b07f40e042b3852a0b841594f1b8d220b5a78cc71d0e6604aa70fc03b1c3d3c5e1f080dd0fa13c5614784ac88cb020c730445f88be014c2324f1387c22f92647c3e7191d3c460d281b29e1f08d40df4f0d86260c94193891a9e17096c072828a9e130cb418c832914313bde1508ef69e0f03a40584f0582aa04ea781c0e3018d3c0639287309dff18842ee46b9811a05aa340c2a105b1184630886810d713bf61af82131c2219841874ee785420d747738ee89df70c2418586610ba61b8a77cc06f05213bde1ad8ef584260c3a779ce1b1de51ce63e487389c4f0d7c7134ef38f8a1352778c5ff066a1b52777c68d0d61028e06c84690f62028a776c2d91dd7041c09b4805900a0764010816a9dd31a5c1ae86e29dcf174c1874ee5854219aa771c6910d613b861fc85b69dbf0a543fe4edd85360af21b0c6970c4a0d8276dc20b04853b66105826a9daf082c2ee4ed58d16399a769c4010c2a110a768c40b0bb91ede3ab87b68927124c18645c38b8613c2767c085005505be0b1816e9beb17a46fa4ecd82a604d2765c1cb04a53b2615281d699f7185467d4ec785320bca713c62504261fda0b2c16702ca0c147134ec580e60eda761c29d05793b0617e816c9d7f055409a4ebd8bf6159a75dc29d0cd53ae6186821306d5379e1078de6843308641474eb78112370a75ac48b09513ace1cb83c69d63187c34985830afe07ec2db4eaf876e12a2756c1fb03ad3aae1d3879b00b53aa62fb86d2876717e41d98db69d4702340604ea187f21ac2273c4e70d613a7e07f81349d37146c2554e9784d609b410881da9d2b12dc3dd87cc9d27084c1834e7b9bea13d2064c08d019139e66f481249cef14642a04df59bea1b3a737c5fd0da5394604680c28a2f17f428b86d29c9f17dc6fb4e2f81ce))) (q (ReplayFast.packedGroup 6 0x91a106c13f1a72015407b801f003a009480980e91b8605742dd821b1ae2357c10582af02321c8c394872f0e963c446a081d7041a0b0c2bc8f371ad904c600e810719ae05cc0bd8d05186a0554809405980e60f441f683f707f20fcc6b68d6f1ae235ac0a58059026232e202cc3f91ae20fcc6b583ed1ada0e4c1fb8d6f07a201cc00f84b500b21e7481a81bd887a10fc8204131805e015400f8b9b173a041c66b817b186a3d640558c650826156a097cc91005e015400f801d17362e740de8cb9020e335c09781311a0a05541d4842502f605fc61a8d73202603a47ac80ab085241241f68c65082635bc6b58d6d0ab7034c7554425992206f465c83a9053e04c46828155025e015407b801f003a00542bb8fed1ad6032c03d8dcd07ee35b46b783d301b2104c81e43a98296416214fc025004e010c02084251ada350409983ed0af20f2a098cc91037a32e40838cd702e6051c097805501ee007400a802517362e7414f83a91ade0fdc03d8131084a3fb406a80cf08e740b461a4425808601046b690571a810ea614f812f037a32e40838cd7192203740b9814700aa03dc00f8fed008600f46b6904b18c90a7e64881bd1972041c66b8173028e04bc02a80f7004e01cc0658fed008600f46b68c650996401a097c1bd1972009c1e8812f1ada15dc6b583dd07b635c46b78157098611cc81241bd804e0ea46b685771ad606f41ee83db1ae23c8c6b7423182ba03c481241bda0560ea46b685771ad632440128d71084a0a7c0de8d5f0e7e156c2a783ed027e00fc017805501ee007c0138b9b173a1e541d687910e1a1e6c39787c10df61cb421d8f15046202ac6ed84b3025a0b9426a4f15986a090c06c80cd041635bc7988c648f2b0fb400f8027082602ac61a84171e4e35ba39fc13f007e00bc02a80f701961be402d8e1b0e5e1e84394843b02520b9426b4425804a109238fc01f003a00540128f148aef00942ae8425853e07021d4cc91027e00fc017805501ee007c00e8015004a009c097902b1ae20b8c6b583f30aba408414781c1055204642558f7f0e52109461a8e1b01b235ba171c13f01ee00941c982d308760aa40e0854f0756097c3c842d381ee1c8c12fc72f0b7d04be1eb9058823b319422680c280b304fc01f8055003e0fdc1f98d6f1ad63d2c8078c3480ab00940f0805905a632e46af81ed03ea34e46ba811d07da0fe41f98d6d1ae235ac02a8c9120120aa417181c10a9e3f1a02ac2d31972357c0fa8d75023a0fb46b683f91ae212d41f98d6b07260fdc6b7807303ce350402c805503c203dc00f802517362e746f4857703b60b0c0968735025e1e5463283bd087a030a08ecd5f03ea35d40f68d3903ce35041698cb900b2015402881e101ee00940138b9b173a417408081051bd2335c2bb873f03b6092416186910d3a16cc1e5854f0ab615746b68d6b072604a439887350e1a1c7c1d48ffb0826319412f9029186a090c20b81bd1ade047407390249f8f0e4c79b8fc70755417e0ae9012a0bb417414fc29f0579417600e8015004a007c1478d5f03ea35d40f68d3903c207042ae902b09591cfe01281d703b20a8c39f505b8aba16ca82cd02b1ae1402625a805900aa402421d4f939f26134282bc57903b541563168a06a0a7075c6a0505182f640da827c3ed0795413635084d4a097114c061504982f630d40749043885a02aa169cd5f20862e6c5ce81e71a820b4c7ad5043a086357a71dc01d002a0fbc71d5047874e30d4209904581d202aa821c1e1004a2e6c5ce81e703ea35046ba81db0aee3d6a820c0c318c940fe2098417207b02ac61a503b83b6350281cc0d9082e028281bc081014140d61ea83bc9c930504724812aa067122c27f50318d2e1b8a817c0d5019e30d47dd8c64a05b3d64632502b8a6a34f2800c0f9200140a604280e10155409e21380aa90fb21f443d807a9e73010c79c5025802a007403d439987320eda2b8c7fb0fc215c2791c3f508923c8a811c68f0d1a0f2a755c04307263aaa7a3c1471e8d05c6087848b02e10226044808b0bb9405e25f9016a04315741db450b8d9a142a80fc43f1cc13fb60178feca03b00bc0a583e11fd9406e1c9856b077d37662fa8dd8a033146c36b501782ae3baa80ac0e11b85404e01a80e900f51fa618983490fd1404619b82dc84bb17bc735425584aa09742ee500f87a201cc3c88f43082602aa2dfc4b5025508b607d82af0229089e11385bf045940360ab84bf026d402e02083d90ad61c0c3a781d0a013395c26844c7898e042c09b500788a60f1a802c1e3034a06d2801c48909ba12b2780cf01022d40060c58deb834237ac08b4fff87ce114c7594d9d81e636727fec03307ba386a7fdc083016d1fae3f58bf302ee2fe211fc23f048a03ac0554ff18bae151c2a68ff1015601c407581c1047d3fe625a8b409baf375c12b82d903b53fde04687a69f3f3f747cf4ff18bae3fc27fac04700923c7a7f4cfe916f22eb41588b189fe7033c5834ff1848a2a841214fe3874612b2526c56b14992a162c38a849cfb3f8c5ec83db17c92dd65ba8e7d17053fbe1588f109fdb386c39481169fd702140604f1d975a063456f4aa38102027a550c5470a9a3c7254fc5470a922a8c5508a9e9fd33fa458d82ab16253fa615682af16f53f9e21480aa96eb07bc0f48b749fcb00cc0188b7e9fc7) (q (ReplayFast.packedGroup 6 0xc07f8cb9007e01540138145000235b41f683e71aea35ac019805909660a3c70d87c50749016601980ff1972051401f805501ee04ac39a83951c35000600180ff197205140078d6f01ee026c000825f01fe32e40a283d100b1026e001800f1ade04746b583f31aea03fc65c84b5028a0f4404d87bf2099047607f8cb9096a0f44039801f072604743ce81bd0779047601980ff1972051402cc03f00aa0e5437c400f8006056407f8cb9003a005402c80f11c7635c403d8d6b028a0f441fb83e91aea35b425a839301361e44007409b800603fc65c80f7004a1e7439783c1025a0b0c05e400f800600941d5854f0aa234e4003c1210381000e02a80f7003e007400a8c91005e003c6ba812f205635c41f2809b020e335c08e82a302aa000c6b780f11c7601ec6b583e91ada010c7558fed082605ec81e40038546047404d810719ae003c6ba902b1ae20f940978c91005e015407b801f004a2e6c5ce8003026205ec0bf8073186a35cc8228f592086104c6328d6b007a386c37d87290e1a0ea408c400381360a8c0aa811d001e35d48158d7107ca04bc648805501ee007c00e80151fda045c021803d0006001c3948d6d18ca1c543cb80e300f60f9c6b59039208d0a8e08e809b020e335c0078d75205635c40978c9101ee34140b982a31ad638343538d5e8547041c66b817307ca015407b8fed008600f46b68c6509963ffa08ecb9b173a04741518d6e874b1a8426b411d803e047461a8fbb18ca033c29b8d04823b032c066811c85c70fa422583c68137003c6ba902b1ae20f940978c9100aa03dc0138cb9007e026c7f682e3096612d46b6828f851e0fa46b780d901a630d463284531e410b8e1f286a1022e395c26a40bd8ad215ac81d409b997200fc0078d75205635c41f2812f192200bc02a80f7004a02f46b684b5013634141718d6b074a032c07480e301e23ce437c8c3518ca35bc38e879d0e5e10fc68883c3025a09242b582c320a50b8e8158d71096a003c6ba83e5025e32441c982e31a7215441d5870d0f8241321d2cc91003e0e946b79027186a065429e8d72874b003c6ba902b1ae204bc64883e500aa0e9204dcd751ae20f9404d40bd9972007c05e807307d20f9c6b78d6b207e0e548158d71192200fc0078d7507ca04bc0178055004a386c37d87290e1a10ec1d4c3ad0552153c2a881c11a710e9601f802f0e120e565cd8b9d054703640698472817b32e401f800f1aea40ac6b883e5025e324405e84b301360a8c682409b805e01540b981870316335c61a8d7301361c22151c0bd096632e415182d38a6235ca151c03f001e35d48158d7107ca04bc648802f00aa03dc00f801d004a2e6c5ce8195186a3d6480980e918ca370c0558d5f0d4e13543df87c50e5e386c09680d305860b4c6b78df303ae108430040bd997202f4013803f001e35d48158d7107ca04bc648802f00aa1cd470d828f878e11248038d6f01a6319205ec02707960f1c310843d197200fc0078d75205635c41f2812f192200bc02a80f7004a04a41618449200e35bc63280d30df2392c05e824903ae1604811864b048f1a8482a42319c361d0c0d04225830e062c61a8d73041b03b47f341b7889a039c061412f8752324202cc3f50461003e648801d025e003c0a3814b1a0a06dc6b8400fa0b20894097820d00b2324402a80f7002a045c39187290e161e5c14782a30826091c6b583dd1ffa3d0c1d683a71ada153c00783ed1b9a38642d98d410ad2073c0e8824905a6341406780dd18ca35bc22580c485a705546a942a399220164106812f1f9e0a3e02a80f7019603b480e8d6e848f03dc08b872d0f42083402a801d084e35bc80e83e101a6032c06e8c6509a2387c68284b302aa32e425a8fff1ad90896097801d044a35c40db8d3c844b016407b8c91022e1cb43d0869f025e009c1128d6b07e6135c26983d707c212cc6b68d6f209e109c2ce83b6844b324402c80f7022e133c394812f041a01547fe80cb003e007400a802501560a3c7bf412f99220ea461a8059192203dc00e8015022e04bc06580d501b203346828d6f18ca0fdc118807b1ae2055412382251ad9091e1698cb8844b007c22580c2825f30d402c80f71922045c39487150e461cbc106812f1a7200bc02a801f003a0054012802717322e6c5ce8fed07a2091c82c84cf203a0f741eb8d6d051e12ac28083a51eb619ac65c810d0546335c82b80811a82027c0d282250dee0ff420e87a5072a121c09543a597362e743308575098a0f2a14fc41307a2153c1d283b71ad5091e10680f700aa3fb41e881170e521d2c38a801f004e2e6c5ce80a10016020403f8cd718ca041c087810d197219ac1238d711ebe13046b683d307aa35ac6b780e71abe0abc0da854f0b6e0edc23680c2848f03dc02a8fed07a2045c013901d05a635bc6b6844b0aea0f22106c03f053e32e20dbc3f920bd016602c8d3c8137032c06e8f2b085235ba02ccc9100b204c465c812f1a72083461a81951ae6026c81281b70a7635c20dbc0f11ade032c09f803f005e015407b83e11c361ca408c82af1abd026e648812f00b204c465c820d186a06546b9813f007e34e4017805501ee00940ae8d711abe0abc08c87290e561d2c3bd809b036e3c442a78d4105a635b482b8e1905861a7c175409b80aa026c70d83e10a7a35ba11ec23d0b9a) (ReplayFast.packedGroup 6 0x1b1424941658d8a05923a0c1471bd51cfe0a090008e6307a4805449989323db2396c14f1e2d0ff61f283fc8e3f17247f8471581fe37920e9c03703a51c462e488068a9f187c2a743bf87ca0efa1d4c149075108b60a4822c825710a4095411d81a60472207c3df2035042620781088e1b078c7f746f7806a3e7a36cc0cd1e491b0e0f68efe893f03ac24f443b83fe10ea311c44d1c5d0a8e1fb82a28c43048438f460187e640822fcc1e31e2116fe2e48e5c8b7718343fc45a78bde3dc22ccc0cd1a2115f60fe8f0e84af07e412b45798d2e1fd22bbc085202915d61f38eb2834f069c6f8456987ce37ba2adc0391bb9153e3498f8a89a70d747ba44c5830e3262260c2811db50ece2d383b2893f07f411a8292892f0fdc32082010b6d121e07680b088e70f7431685991caa1ed43e2443b87e6416a218c49f0cd510ae7ca84d0884b00fc0a28706884736dc0df4263842a098c048442181ce1134728441d8c4e11521fec1f507a7054438343c38bea191a1dfc1510d4e135a1dec0eb00a90eb60728ea287530abc08d43a781da10a479543a59d6216b21cac0f305250b8e1008d9c85a7025404985dc854719046d8429f805206fa147c61b080617cc2ee426d8bd20ffc281841c84cb0f6c20a8f93074d097e3628eba84ab0954072880a844b0fa41e441f782b2068a0dec26d0ba60992097c5cd0db104ae361842b010e388c044411785423a4a087c0e31ca1042e0aa84c71dd613fa084c023004e125c0b484fe80ab021c6e1400f8be608043208e1f0865000e09f8f2c8003416400080031972043c07f8c9101ee003c08b872d0f42135c3528d5e801f000c65c80ff1922041c66b817302fe0b4c6824001800235d41f290588003009c0018cb9021604240078d6f00a6043c07f8c91020e335c000807100aa03dc00f81fb03fe350469c8d5f055e40ac6b881190e521c543a58f11200a086c14f905107ba30d46b584270159043e0018cb901fe04ba001c003028a4162001c00320b104360878f2e817b01fc05e4003800612d46b68027000201e425983c7089235bc1f08055007e0a3c0958cd7020232440178e1b0e6a043408783cb024e03dc5cd8b9d0252354c2be866a8257000c25a8d6d004e000403c84b3078e11246b783e1200e319421e828f007e049c02a80f708ca1c743998707025200c469c81f71aa5047e2d680c58bf236d205ec0cd0141000e0018d050002026e03a800780e2068a001c03f00aa009c0a0800319ae043c0868101192200bc0038d6f01ba003c70d87350fb9001e0018cd7020232440a080f7003e08947808fc88007001c6b7902f007e050407b8fc90e6a000c7244007807e050407b8fc90e6a000c06e8e48800700040388055003e009c0b9817502f2324461a8d730206041405e80ab1ad610a40198d6f01ba003c70d4001a0b204ac0008d05018a3194067800301fe32e40a0810119ae00fc02a80f7004e001c6b6811f1ae6129c6b5803307ba3ff437c87351c96026a08fc0cf028203dc01381790342392439e84b31c960f1c21e8464800f000468280c518ca033c0038d6f000603fc65c8141007e015407b85bf07ae1cd470d8ffd005a35ac61a80ed023d04ae0008d05018a319406780071ade000c07f8cb9028200fc02a80f707d20fd41f78d6d1ae235ac2df8ffd0e6903160038d6f00062e6c5ce80e7023e35ac12f8d71037a30d409587310e1a03146b6839320520f7420983a6818b039c00f802707d2112c81483c9018a108431186011b8504ae00180071ade039c12f8d7101fe32e40008d05028203dc013812b0b7e12cc1718d6c837b000c07f8cb9000234140a0810119ae03540ba81bd0341097e00e801502b60fd403d41bd823e35ac019800301fe32e40008d05028200fc02a87410e861c1c7fe83d11ae2056c812411f800e35bc00183ef023e4092098c711014102f60bc90431ae5001e00380331ad6000468280030202335c2538d7302f22082003c0270006040c082800f0002341406e80ff197205040808cd7007e015407b80250df2392c39781290586001c6328ffb0492075c6a9400781ee0154001810119ae03fc65c80011a0a009c0818105001e016461a80e1028200fc06e86f9000e35b4397812b0966386c3a1801f17362e740d0817908a602ac6e18d73079e0314218820b0846188c2ee4007800603fc65c80f7000234140a0810119ae1cbc09482c31c961e740038d7500aa009c0818105001e016461a80dd003a005401285bf017a35c40ad811d18ca038403d83f11ad60e4c7a783be823b020c80f4007804e000c0818105001e000468280dd01fe32e40a0803f00aa03dc00386f90e5e04746b685bf20b1001e0018025006600c46b58d390aba001a08ec0f7000603fc65c80011a0a0504012872f02520b0c82b8d52801f0f441f183d51aea003c6b6405982ea00b406e8141007e08c2007cb9b173a0f8408e8d708003000c0828103003a009c5cd8b9d02b2003c6b78001204a404c61a805907c60f841ea8d751ae235b408ec4c10cd501660808cd701fe32e40718c65010200b4065803f00aa04746b6843f203e016438e8d730e0e05142518d70823b040466b80ff197200b401f805501ee009c29a8d71028a1be4725872f01371194095843d09660f1a02cc4191eb9000600085351ae100061e8800f1ade)))) (q (q (ReplayFast.packedGroup 6 0x45c19986f112fd396e3488e369c1b1bcc4bc4ac78c920fdc3294abd957a1bc45634abd8b121bc455e4e058912136474d4acd8eca3d6456647658de61dfa3adc75b0ec90c2670683089c030d0c74588ec9bff23dc37888f88fcf1bac37388f48eab16a42d5807a8c3f187c34987548eff1bc450340ab815602c42fa80888eeb03fc76646ff8c2a0a641a3868903961e143f087e70efe1bfc3ba8c311c0a38023ecc4010fb2396c3c24a4f8fd21c0411442538c1e094a3fec485149d0fa61f483ca8f2316142dd47858d0a37fa343c6870ff919fe33f8e8c8ca715242a385b286430c842f582050f0a205c28381630d9e194c17b47678bca19cc28186ce8b8b150c35e82050b8916062c1858107361e42129c3531862072c3b382529f3f07fc0df4739811202a20cdc3ff033513d610182730fdd066e28284f50e72066a7cac21f15ad37fe3068dfe9f2719847084f75810e00aa0b2c33102c93b7e798893b065e29aa67dc039006e0afa0b2c29d1dbe05924c0c27b1301195e32b84f282cb059456445e78a86179a260c5f5098105960b28a5e86af0d5c4d245e78bce33ea7b8c61d05023862705c53109fd049e09384b89bd7081c6f54de58a0e0c8c3284b9b8b0e28020dccde50f9d05961828165173606e4705463d8c7a17727b7c58d0b0e2ae271ec68b1c793db61f583ca82d302340b44f5b8a4a1e6a7a0c477086938d628382ec8ea7078c71a47338e661d4c7a04f5180fe02da1dec0411c350cd611b83bc85bb0cd416e4a2b82b237423b8c0af01621e945238f07003e01bc092835a8ebf306c0ca8c808cfb007c037812485db12146e342cd8de21bac50886f505ce0d1c375829905da19f41618f730a3a37dc80c8f5d1eb6171c2e685ff062228ac1028e8f0f061e043af87711a8208ac1668a3d04e2071c7234315862e0c544904e198be63d423d1c4b1091a0eda136c7a304d91fb635d87ec9c2b1b1470a4d41865638623dfc1871a81085e10b87be9b3b0c646ce4eb98bde3ae2755c5f31d553d8e03885b69ebf162455b47fd85321ff46184f5d8dea25e27adc6f5151139763498e5c9eb31bd45654f5188ee192279bc0771e6d06ae0d581de9e9f0d4c4d04e498bee39222b1c59b0ac53cde03784809e630c5c18c897e9d8f0c5c7634397872e0eda797c72700053cb630d84549d73185c75c4ed18c363b424b3c14512cd117622e84409e4b12a425583b11e493c9e25584af09c20eda2abc3a30aad1f5635e8613040e1f52792c12300f53b1e0b18ec689ef141427b4cdf987e343c0ba8cde9e47082c134413982a604e2788c20f0515204e30b8f108ffb072c3c087710599170e409880f0ffa1f242e14f17837a07ec74b4f118bde3c422e2c5e70b893c5604390449e23166c3224deb880237aa787c5ef1b6d0ebe2fa824087430ebc1d046d58bea090a19bc5ff066e1b52780c487148e192277fc6950cd53bd62f886d29d97080c1398eca9dbf00e401b82c08f37054c3cd47ef8a8a183c0e587ee9c2b187470a47958c3a1e523f6c54508021fb276dc6c10c4a385275dc2010c853836706830e86030c042ee4eb98b36191a759c5f308da35c2755c46d080610da749c19318111d863b087d29cf70d7c7494e5d8c3e15fa72bc5f70acd392601d80390acd345e60e8d19082e345a6f7c6151bdd101e20384389c77151430684010fa9389630e836a9c33080c139822a9c1b083c1a14127824e071c16f430b861e0c2c14e83429be3394c05e4d219be23482704c17b184937c617e8d1a9bdf0fec3ea4deb8c2a1f523aac0490096160a39ac1cd0eaa1cd23d8c7b108c1379e1ae8a5e8263020406a817502610bd60b18349040e0bd26f2c7e50b7537761a38ec68787185c1e147ed8c1a1fb234dc1750fd5075634d81d505b536b66d6841718b133860b98ce09bb7058c4f94dcd8c3e1a4c2c04db58e0e3d426cec317062a247a6bac46b1ae3100c21c4d6b8cfa3b7a115c09d0bda08aa6afc07500de0a2a6a9cca51892061c68d4d418326065468d4d39864e26ba564c20f053a0cc41864a5f8662379a527c40109f117ee2fd8a4f05c2297a2fdc2e70bf52afe195898e956b2b2455a8589157d2b0e2c98ac29a23280c4de81cb134934161af8ef499af338468a8175188932e677c8a4889ef0ffc27b4c95811202aa626c189031a2fda5cdc23f010e0912523c0eb016104be097830c943b0cac1938a1c86b7291c5cd818b1899045e1ad8116991b008c7044c7f9d720c22639c07300ee068a626cb9b02fe331a5cecc4d191a062c0c78bfa973731cc0bc8c7e948f342c64a817319b51fd652387f51455294664f8ce102f631123fcc7f914a20b845304b9982ae04da559c5af149303bc0d14a4784f609cc51e408b8116370a410c58d1565201e04a808708712016086816a8ff30ba41738a488feb09dc50b4275813a09d23eec2671c4a09ba3dfc2a50ef60c3a3dac9bd069a26922fdc2e9148d15862fd82330ac2159c1f98db08f4b021c057479d8bea19223cdc0ff026d174e20385f302c915562f186730aa908a61928273040608a2269cee90ba6134a3cbc68b0dc51e5610585f50bb91e461f683c68ef70084012816a88ff0ffc2818e7a84eb09d41018f6f04550c6e23e847e85e30a5c18d82f083bb20140ee44738d4211ca2b8c5450ae11d0e2d48f628927) (q (ReplayFast.packedGroup 6 0xaa47af8315158e28e67e68a3185fa0cf2452cddb122d21a62e785d704ce294c5e747f59b3621a21b2cb8b0a8e173c2e4854d06ca22947cf86450fea28ec5d548a597160d945188f5f001e199c15f88a507160dac5cf4a1785922cc2452ca17114622945cb8b1d0e761fd47d3815901d21d548074a31942e151c51c854d03863c74518436586ca2e2c0078315066228c4170836b175d0d960078365175e0e2c5cf4a6b963a15dc1344a538a92153451ac1fb03b50c5618a8bad05c2003c4d88667175a152415d82bd1b822cd250ec6670a8e153467d82bb057a15f45654315862a28d47e98a1d126a0c944904a35946a294c193897e946b0cbc194893492df2cbc5a0856b16711fb65a38b2b05922d2a18ac00f0a92199c15d8dc11716173c2eb85470a9a0c540328063008a22940df82691fa60a0470b8ff0862b199c15e8b8b0bae2d2418683150d8e0c643f6896f146a13043798a66862b199c2eb8b8b16920c340078549057637042e78315146a29ac7e98a411c8d2d267ca8b49062b0c547e98f309693199c00785d71f462d2451a4fa38cce33ec15e81010f4e02340078549057637042e785d704d229047e98a109f433e845af4f958cce0af44ba832f065a24b449084c11c192cd63ba8b349e3b0b840d88b78971715242a6800f0492077c78e836b17153c762a481cb14092e265d68b6303123c744ba8b18966b2cd41648b88947b197471b4a3b8a8e152451d8a3d0b0e28e27afc5c91bed3a6e74d8b6a958310f42b448219042151c2a48a071ebe2b02789cf1307ca0f8c5f04f139e262fa275dc3d907ae2fa2759c5470a963ee274dcb5f0ad62dca1efc3df07ca2f5273acb7f200a2e32731c53b0da52df67e58b7296930dac1834ad187f22aea0e9c1d3030e05d45874abb8402194a007c00f000f3dcc0034a418a8e15343b94a3f97022b6420b8b7e94432b9420c8bd292df175c3338975061a3b7a425cf7f076d20565708bbf082e2f0a407c6f115191fb618c832d14411cee52086f1147d1cb63788a0e8aab2b5c5b0821f16b9136e378897c801f2df40078fa685af2d245a58389168506ee1c48f9516b904de5a28b49043e2b52007cb7d0376401c0078136843b2d745b182ab16c906761c3901c826f199c15d8fd51fd224d4529832f203a2d92007d00716fa06ec55d80070622003c11b8287026e0cc47ea819d1361074e4258b10833b17542e48fa912de19040ce81d3128a146421c41d38cba38dc329897d07e60ba47e8419d8baa19942a385c915a228444fe86750bc61b3c40a8e630aa60e8c21b89d71fa20ba438c8a0e826f001c00781bb2001003e19f900716fa06ec7fa8abb000e1974333813706860afc00782fd05ae059e0fc8e0e801f03fc7398d5f0bae199c2a3854b061e059c0078dfb1e1634ec03c82011d662dcc5778beb076e3e8c5ec841b1289003e2ea80eb148e003c5b98fa3122d059e07f85cf0b92128c2538fe502ce03ac523828b08523aea0b3c5490a9a095c73986291bf63c2c69d81e1040210f45b98b9517d20104396847117c904de77b9007020e05840038f9d1cea0a14141831103763fd455d8667068633ec15f87a702261e6c0e9816709b604dc74d8a110cca08740ce8990843b140428485071e4a29ea0cec549201617ac33986cf102a203c40b8e630e7615540ce821d140a27843f689f29d37396c74d4b7d96fa401c80dc15514912df67fa80070cba173c33385c90c9203c45be8f9905b52df62e485cf0c8a19241fb865d0a8e15245be81fb02ba1ac42d94b7d8b9e151c2e485490c9219141fb80f103f61d0c2d94b1d972e2de410f8ade958f2df45d782af163906ee00385cf0b9206ec5508fbd0c8906ee00386670a8e15340dd82bd158e07f40df828903ee284480f901b16c9407e80d901d871a2eb280dc32f122d2b1e80d80070b9e172480781ff158d06ee00385cf0a8e17242a68ab703763e7c32241bb956e406c00385cf0b9219140dd8ab70b9e1724563501ba036001c32e86af00723fd432e85cf0a8e17242a685a90b563e7c6ec864900f63354803501b9fce14fc003865d0d5e19047d34abb8cba16143578aba958b109c1db44c38a92152c26183ca9577151c55d85470a92406c55e8ac4a037162450750018cba199c1408287046e383c80082d6a02b1614003900f8b9e17243224abb8a922af455d500b8a8e27f2804c519076d401e32e86670a92153416c82571e3d3f2e7e58b5ca003175c2e4824105020da27f7c6b10b59001e0038fef1fff15242a385ad0cba1ac429a8fa69ffb07ec7074ffb80e601c42d84fef8a92151c00385ad0cba3d62003c0070cba3fbc3578821177a3fec2d7838d14922dca410c54910413fee5de838b17553fde7d88b72904320842c98587158920862a3854910413fc61e28acc9043208455d4fef8cba1abc7e98acc9f3b1974333825b04b20b5a565c0ff1bf52ade2a3854d04661dce0fe81be85a30b4413540078a8e19742a487730b5a3e7400386b08ee7151c55b8549158219742e486af140e16247e08bbd15961b4c1c6853b16e5001e1fc85b1000e1dca7f3c65d0d613f3e3328fc787e212aa565ca070de22b2a7acc6b107f2385a766cfc1140d3a860838ff688df19742a385490b5a07ec75085b0878b197435741378b9e175403b846f026e0f1422a4e9b92fa) (ReplayFast.packedGroup 6 0xaac5728e410f6d00161e48729026a2e843e88bd304b21b0c0238bb1029200bc157822d022a2d44002800d1d421bec01a874915ca087c0d94135808e2ec40a481130b2a2dfc157822d022a2d4407b8ea100d20eb47ce813484b32ec40a480cb01be034c06c80dd17422c0c5728b6902aa02145c6825901810f263e88bd30e960f2406f80d306da2e843fccb03171a1fc60fc82591c1d0f263e88bd30d862ec40a4802f0cba173c2e48e1b0086010401e8bd1171a2c0c1e4807907d60fb47078bd517b21acc12c86a71742191c3188a06879300bc3e88bd30d862ec40a48e1b007a2c0c0218bd10a92152c22983c88d870f441f083d50d862f523f6c59507162e823e8c5370eee2da23dbc08101ae027a3bbc38d17611cee12d8ea28e0705fc0ca8b511e562b9224bc53117ad0db65e985470a9a037c06980d917422c0c572841d0afa1cec5df8b7f04361c32171c4bf02750aae02081e90df509e658f82c304fa2e34333854904f216540e58b7f057e0abc498415581de055416482aa82ab0db407781c7092e0b8c0d18b7f0cba199c0ae815902aa1acc58f82bf1e3e0abc52242e384021974171807700d2018472f865285c7173c2ea85470a920b8c70b87b70c8201140258ff517a62c0c22a88ab17a10b8e3bb849716fe06947f280ef04f209240f3865d0a8e152403683f707da0fe45e98bd117aa1ac42d6862905c62b9438180d31fd62c0a381c0410e063bcc3e8874f0fd90b8e0208f4b05c61c2c77987d10fdb0eec0e847b7840203bc32e85470b9215243298e170d62398c3a14777840219742a385490a960f443298e170d6219045e983d517a2137c82742e381b203345e98b03008a0b8a13cc279071a2da40ac8a488e2316245ec427984f20e345b443df87a20f7c1ec86c389862f4213cc59504f20b2480d8b368b2b199c55b82bd154109e658f81491fbe079c0e3804116fe069415781cd0ea21c2c3a487771cea0bac13c83650df216545ec45f985d60db638883658d3e2aec1fc86a517a909e606587b716fe06941c58ba1071a09e45b4870b06ca0aae7cc8b3684f31d1c13c87770f6e2dfc02781e7071a2da41b68b03019a2b941558f91003e17e417582a9055e3e3458f45f985860b2475f8b368557086c11b85f905562efa1b6c38d16d21d1c3db8b7f034a032c1b6821b0d8607dc58f436d808a1d1c13c87770f6e2dfc02781e70bae199c3f68bcb058a0db41758bbf05520abc58f82d7061e0ce23f6c5c904b63c2c69d828d040239aa13cc2790f6f125c5d080d101ae0df45818ae5177e08ec2bb4497956e0e045df427985d22dfc2fc821b04f22e8424b8bd301b22b9439d80d316051cee0428f90892f1a7c2a384970e231a8c5ec441d810a02a21b2c1e705920732168c38916d109862e785d714a60b447fe41c9819e036c57e41698b12161c503400f8c5e281a003c007001e07240b483450b9e175c1b289a704de1c44130841d0cce16fc43d89b1061e0b847508b3305962e1a388c5cf0bae117e022804904dd0d9620e834d02d1098620e8169069a269c0038169068a003c2e785d70a9209846e0826706ca2902130c00702d20d1400785cf0bae117c388826104cd1c46003836585020d9222fc007001e117c0e4ca5304fa072222fc667057e0aec0038169068a173c2eb826704de011416b845e8b7f0d1c4e5445f8fe20cfa20ec00f137d05a60b4800f083a3d7c531441d801e05a432e86f11c6e298218ac5cf0b921924078874282d3197471b8f5f02d2283c2a38549157a0b9c5de41699ebe2e2c39d8169157601dc007827d062a2adc333841d0ff20e3415f8a490eea3e8220ec16915760fb47af83650c8217545d78bb51766096c57f841d087e2a643788a9a86cb2b3432e85470a923d64357427d8a9215340fc81da83773e845b14169801e0d9480a886906ce0c541b2901502d23d7c13e866708be26c42eb85cf001e151c2a68331132206ec5de8a531f3e29aa0ddc00f0cce151c2a687111fee294c7cf81bb057e1dd42df4711801e19740e486b114a606ec0ae84df027616fa0ddc5d70b9e003c52982690aee199c2a3854d1f3e0afc6a5827b0376038c0ac8755141516fe50b8b8484fb1cb413e445f99f622a21a0c0e303ed09f67af8a1084c3294c0e4c65d0b9e17243578645159905a62a4800f0a9a175c2e7836502d209a40ed807500e2068c1708fa516c505a618a8f5f05520d0c0e4816905523e9c2c2865d0b7e403c0d1882109da1aca0e4c549140905a61548f5f062a2e2c1b28169068609841a082a905c2086c2eb85c9172e2ef45c38fbd039209048148f21082611ac21e8bb501be117c3db827c86833d7c3148fff1fe105a60b4816105523d7c18a85d70cce0c3c19e41698552175c2e783651a96003c2a4854d02d23f541a0826903b601d46e882e116950d0616b8b4f04c21fb216bc0370a9a152c0468101005505a615483651ebe0c542a3854d05ae05a403a81c114750b5e154800f0b9e175c2a4826b04d2370451c41698bae173c1b28d4b1ebe0c54007816905ae0d020b4c549026a05a401c8dc10f4e02343f64169958e3f3417e816886833c8415485cf0bae151c2a4854d002a007c061807103b6070438882671f9a0bf41a042d785520d947af8315001e173c2eb8549017e28ec6e08267067a068c17e82d69477))) (q (ReplayFast.packedGroup 6 0x17542e780b308ae1154069803d0a8e15242a58b4306ca041c5968949129620bc4ba8135162203dc09f83d107e20edc20980031fda1ca40f0858b0f3e2dcc23186290b610f46280866509550d960698ad700fe10643d880a0845b07ec13441618baa0ee42e780b308ae115411685010cca17540b084ff06ca3d7c4a843658a06251a116c3d501a617e20e9c6490b5902a600285d50cca02a41168b4303a60f7c5b680d306ca2dc427f817f162212945b783e107a2104c05c8b6b087e17e623087af1c96047205cc0d30a9215a421e846101721eba1e8c3df16da02cc2e785d50a8e152c1db807307ce02c422a8b6b1fa61c421b2c3df0942129c1b282a283a72d0c56b81d30306129c5b8422d815217e40028531016600ec2a486c30ad21c0c03283d107e60fbc1f88fcf1bf603dc07f85c90baa10e42e786d3078a190c397822d03062b4c5738aeb096a259a116c6650cba13345ee822d17cd1cbe33285d509fe2d4c5aa8b590e2310fc24b47038b9217542a3854b076e10e407886d98346135e01d86650a8e152c03b807500c201bc0ae84d7076d1b0e2ea85cf016618c429b84548c6317542a385c90a960f9c1db8449087117e629885350bf1135e79284d68bf303a433281f709550ab601d865d0b9e151c2e4854907e60bac6ef82ac89af19941d884ab02b240940924497892e29cc2838a6c892f14142848a96884f05646e243e98b9e151c2e485490b5a2aec32443df8a8e152c1f78ac48793151c2a58087085a3b148214107808e041c09a412d8a8e152c1f78eb3076e2dc421383c8815304b400286650a8e152c05483ef1d660edc25584270a7e2c445b883c9832a2b5a054c12d06da02a21d6c5690a4a323a1b6c6650a6a0b42175c65d04022aec72f806114910b4629884aa815304b401e80050baa151c2e4854b16222db406982d107e2128425e9017076e2dc46ea8b6b165a104c21c8807032e10fc09f80f916ca02a45b081190f66118208cc02f0a8e15343938707023207840f582a903822d72168cb6d01a604b458880b3000a173c2ea86650a8e15242a58b6f02960b4421e845507ce323c1db84b309963dfc5968ad701f201fc78c8e6085a32db45b7812d05d6001432e86650a8e15242b48b6b087e0b4409a8107099a2cb425a8a9115260d945b985890d662a521b2c6650a8e152c1f9884a85a300140968b110a8e152c56b819516e240241f982a396e62dbc5b6865d0b9e1724151412d8166001401d865d0b9e17542a385c90a96129408084a7025a0b445b78b7116da0bac3d38975100e2b5c1db841907e60f9c5b9845516d610fc5b186b30d4e29c2175cb6d16de02cc2e785d5008e012c13c8b2d08aa22fc5b542d1894e17542a385c90a96056416883b71b8a10e2168c15905a108b65f58b3f0d4212d454f412d894a151c2a4854b07de0edc213812d0ad200f432e85470a9211dc29b8b6f15ae2dac01680cd07ae2d8c35881510d4a16b426b8b730f8a07d470d412d8a8e152c1f7846b076d00160028b1f025a2d44080836505d62f5c2ea85c90a6a14cc5b48433045a1bdc1b6412d825a2c0c1b282eb17ae14d429984bd16d22f4c5e88179019e0474725873d034205345d8436d95ca04b4581836505d62f5c29984bd17a628845e882d7887e1b62096c36505d62f5c0028b1f008a0b5c5a887d1025a2cdc29a8b6902820db45728a2102610db63e885c905d617542199028825b001458f812d06cb06d4175c7770a622da2168c07303450ab671b85ac85471ab4321824684f3197433280470096133212cc0451d9d08b60c8818f177e2b9419a8ba107122ec20dac6650951055607f87a6825b03fc80641138b921b4a04fc04505ad00362a4854b07d100165d8809f17420b440898ae501d2003400285d50b9214c429b8bd708661c0a089c00d0226001204fc00d000a027c5728113830e065424b8b68813f2ec40a4811302aa2e3404f82590a6e2f4a089c00d000a2da47eb8189066a2efa04fc09f1762044c2ca8b7f055e00340a4802f0a92153402481f903b60b0c803812d1c361de42fc412d81d600d432e854907a20f7c361807b17b22f4c66a82a2813f010401e87f8801b2ec408981f103da2e842ca8b7e800b1f445e98bb10292001459b80f9013e2b9409681150e5200343a580df06da2e845c681b3a00e09f2096cbb10a8e153415482af055a2dfc5df823b0385027e0028b3701f21f445e98bb10292044c06c800d022a0abc3f68b7e801b03e401f8bd31762052401785490a961c8c394872f1c360f4473e83d517a20f2c259812d05860b245298b8c800b1f445e98bb10292044c01786670a92011c36183c90ef21ca412c8005160600f437d8749013e2dfc15f82af045a04545a880f7001a06cc0da813515ca087c5d0893104f20bac1b28710826b15342a580351ee9027e3e88bd304b200bc3618bb102920014581803d0df639041e48729008e044c2e785d70a8e17242a6854b007216545d081350552045407b800901f600ac5a8808715ca027c10d8f9f0ab62f643238b8d04d218c41268928826b044c2ca8ba1007a2ec40a4802f0a8e15346f68fbd03862e345ec821b0ead00163e88bd304b20f2439486c3008e2ec40a4802f0a8e153409a8ba1000a2dfc01c8ea116a203ec08a82a9055a37b47de81c3177e2e345ec821b0476) (q (ReplayFast.packedGroup 6 0x14001819f07be1502151c0db01aa2b72118c1410461098675d8bdb07ca2f7a0a0c14f02822cf207bc0f71f8a2c345848af9159e2bcc58283e5029e07bc06a8149896a1c22096c04300822e3a08cc14f022b05345db40f7806200b456c40e181ba3fca053c43f0e8902960178031162501fe5f48ff917bd003e5b38b5d0fe22d7c0d280f7010a0384588865d0cca175c3338b2d02220b7c16583351e9a2d9416083070e461d1c158870d022a0c7c52140038006001433285470a9601fc57b811907de3acc1ef83b716e22b5c20980a716e604b40a4821b001e2dbc255809f16862d8c0c18081014a0efa007cb730cba173c2e484a516c61abc2ca86a316c21914007414996e619742e785c914822d843228b630d5e18bc151412d8232029c5b9865d0cce05242528b11025a2d8c3578fa9057e1a8c49941498232029c5b985470a960fbc1db83df15ae3acc5b88665095636cc04f8b4308ee060c4b240a5814a1f02053c3df15ae00b42a3854b07de0edc2098eb316e219942a483d916c2035c13080a716de12ac04f8b4303062a8c38987170f12142c5b2844d0ad22dac021814916ba07ac175414985723ef2053c3df07de0f641308ad716c2035c2a3854b076e104c2528b1116c604b40a480a70e261c9c08d82a91f7a3ea2130c5470a9a086c7cf85548233011401d85d50a8e17242a4854d0a962db408c82ad07e60fa413083b71052137427484a50942323c5b18b1108722dac6ea814901c20214021874300f600ac70b81e101ee2d8406f8fec855b2db432e85cf0b922dcc321862d16c61abc151c6a3140d04665b68045007617542e4854d0a960ab45b982a307c618b425284a116220ec45b8843902fe065c209808516862d940158ea1066a03dc5968b61027e037c01f81191cfd0ab65b680450baa151c2e485490a960fcc1f483b71052098425284a109ba13a45888b710872323c5b1802f02fe065c070857716d637540a48b4316ca1d0c10d80431b920cd42378b5d1f522d845af80df0ea509861f98fe707d101fe00285370a6201fa123c5470a960f4203fc535048e01fc1f98a3d07d1091e26b8f5682c318b47d640b3889615a2054c3e7201101fe58685c90b9e190c6d98b09048e2c1a001c0050152000c03f80050a6e152421e85690a8e058451e80b282c317242e782ad0c8502ce2d6896517ca10fc5ef407f8a9210f42b4865d0cca151c2a58b6b087e2db41f78eb307be0edc56b8413005a033405e87130f8601fc2528b6f07ae02cc59684cd096a10940a2895503c213542c8869f0ca62dca059cad7019a00b401e80b302c22dcc1ec826116c22d7c0f282eb87a62d8a03fc6650a6612aa001c0a9000a000c03f8b6b05d6151c2a583e7076e104c2a48c8f009619945b684bd09962dbc59683e106ca3dfc4ba80b916850d9620985d50b922b5c21c80bd094e1c4c7978b1085d702ec5b5422d889215a203fc0050a8e17242a4854b00fe0fbc75983df076e02ec6ba847707fa252c4a483c502d22f7a05dc5490ad20f7c759863080ff00142a483ad0baa173c05984550a8e001403f83f30cba152405d85b31c7200141f985470a9216c441785cf0b92387c0778648817702cc2e785d7040207ec5d18b8f04d20934491407f8166173c2ea807f08aa2f7c2e785470b92152405d407f8a920eb2001c0a9016600142e785d50a8e17242a483b900060d9403f853708aa2f9405dc94b06da252203fc3b907e601fc06680d101760f7c1ec8adc80ff151c2a583f3076e104c1dc807f0e2602f41fe80bb8a8e152c1f983b70166173c2ea845515d210b426b882f202608040fd822d174a09345c8407f8a96151c1f983b7077202cc1d482eb017601fc23140bb81660ee417583a90a8e152c1f983b7082602ec38d8e410142118e11683fd8cba151c2a484770a7e3fba116c5470a960fcc1db85cf0baa175c22a8ae9085a20bc26b8923045a404a175c3f300760baa1d4c3f3007609247fe83a9172209341758ba4875309247fe83f307be0f641d4802d15b6093456e43d98a8e15241ec43a9875209247fe803d170a2e1c0f883d30a7e2e4a1d4c7270a8e152c1f983b7049a11dc1d443d387ae0f4a1d4c54707e619742a485b10b5a385c0ff8b9716ee0ea458b84a50d610d962a385490a962db41f783df076e2b5c209802d00fe033405087130e1e392c05d824906ca3ff45af824d16c20f663208e1686cb00f45b983d902c22dbc2528b1116c605240fa870682c300f41fe8b62800702a422b85d50772173c0598455000605840028b710942151c2a5836507a30fcc80443658a92252c2a389490cba2dcc2c486b3129d0586002816101d214c436c4161800a02a400185d50772173c059845708aa14c42a4894b0a8e25242e785d50b92152c21c83b707e60db45f5400387720f54054800502c20d9400143b18cca151c2a58fc7076d0d9628085d50772173c059845708aa00142a385c90a92152c4a4894b06ca10e41db893d07e61064577836d8b0e190c4a64365800a14042ea83b90b9e02cc22b845507aa034c01e866501d20d9427f894707a2135c41783b120260784209882d08c21ecc383836d161e05245a5436d894a0db45ab43d1927a02c42818fd312a10db620983b108c2404c3d981e10e0e05445a543658baa0ee42e780b308aa20bc4ba836c8007) (ReplayFast.packedGroup 6 0x4647598f130a8e152c253805b176e2ed456f8b1901ba10b401783b707ce2ecc02187090df612d43928b331e8e041c5a5405b800a00c475984a7010202a4050800302323c4c059805a817703ec7f6405b806200142538eb30006016c06e80e10a3240a457440818cba1acc2e785470b92152401780a5164a16543538647010102ce00280310152028432e86b31d66173c2a385c90a9200f405986a711ae2394321816881672bac584842d2051016e0188003000a1bec02d87250f420efc5928aeb1e8e0f245ab40a9816607cc0fa81ef172e02a45bc40b3977a07c40f68bab170602a625385948143000c06a802d0cba1acc08c800500623acc78985490a9a02a45f48bbd0166129c0508b2906e63ec41748bcf0236095c39483bd172902ce0018005030e129c59440a98062000c00280a90166061c2538b18816700140188eb301522edc00180d5005a197435981191e263f0405040a98006046400280311d663c4c05980a9094e2c92054c00301aa00b400285470a961a9c05484a71c66010c59040b380061974359800500623acc2e785c9030e190c4b240a1908238ca018c0310cca12ac00180a1005a03540c7817517ce2d640a7809f16162eec01e80b317d60f9435381f51c6502ce0018031031e001415683ef033e0f645d440a18062199400282ad07de12ac2a3854b076e0aa40018aeb15da053c0bc8ad5013e2b3c56f803d019e02841ec838915b9028656f8aeb0cba151c2a48aef0d660f9435381f51c6611dc040c8e302d2234a018c2ad0062151c32e85491fde00141f785470a9611dc1db40318a8e152c00282ad07de0edc23c80b3000602ec0a785470a96001415683ef076e104c33284ab055219742a4854d00620a8c04081db03c21acc1b680f301423f0c64782611f8a087c04f82aa814302cc04085490a9a076c03a86651d3e12aa040c031000a0ab41f785470a960edc154865d078a3f6400182a9054602cc05d814f0a8e152c00282ad07de0edc2098665095600ec2a4854d005a1dd47e18c8f04c204b437d88111c82086c05080bd00fa020407b87a7024204040e1813681ef151c2a68063008a06fc07b4031816602ec15485470a9209f40998047009609e441c8835106225bc03f84b50b1600c45734133816609f400282ad07de151c2a583b7055200ec32e8249078a00c6059827d000602ec0a785470a96001415683ef076e104c33284ab0552152401680d50eea3f0c6478261025a1bec4088e410436028405e8a41010203dc04f80308167199400282ad07de12ac2a3854b076e0aa4001803b0cba199c2a4854d046207347fa84791b660db406a80b301e6095c0fc807b02a60b62079c365175502ce002803b055a0fbc2a3854b076e08c40798ff5000602ec0a782a90a9236cc1b6802d075202cc1758133045a394a1d4c00305520ab42a3854b000a0fbc1db80bb046200ec7fa8db306da00b4079814f04c204b41d487070e2604ce11882c3000602ec0a785470a96001415683ef076e104c154803b0a9236cc1b683ad0142323c03e8fc302661e9a079c6650a8e15340f08b751fb20704803804701e63c921d6c02d014202f40058b0d15f61cc458242498cca151c2a68248875308c416180030176053c2a3854b000a0ab41f783b70826199425582a90076153402280e71b660db406a83ad049307845ba8f250381073611882c3000602ec0a785470a96001415683ef076e104c33284ab055219742a480db0492073407380b304c20ea409683ad078b1acc1b643ad813e00b438386f90e26028403e800b01023d345a343a98462152400282ad039a02cc130866507de12ac04f82490006036c05d814f0a8e152c1db8413055236cc1b6821f008620cc41b88410b122f7a10fc02d0a8e2044383821b043e1c4c2ad90371689073600282ad07de08c4124800301b602ec0a785470a960edc20982a9039a0bac6d9836d045a0aaa1b6caef06cb11dc4b242eb8a8e152c1f783b70a92010c01e8833106e2c1458685870ad211b441e42ab805a151c38388110e26086c10f80bd0ab62be2124c1f303e22ef2116c0050a9208b413041cd8006036c13882310176053c2a3854b000a0ab41f783b708260aa47ec8fdb049200b40e68b9515f60f946f841cd80060aa415685470a9600141f783b7017608c4124802d1fb609c47ec80db0586053c20982eb161a0f9415588110df23904139870b0142002c0e642eb805a152405e824d0e261c3c3838e4b04c22b042cc42498bae173c13882690a8e15245778acf15b6093449289270b0e11dc4944231800a0ab41f785470a960edc32e854908ee3fba05dc0bb055a00141f783d9174e0e3c00140bb8cca001415683ef0956151c2a583b708260aa4575800301aa092472080bb005a2fa41188261172604641554249814202f40408b09013e2d5a118c2ad05522bac05d826117d22f6c021800301aa00b42a3854b000a0fbc1db84130cca12ac01d804904922c24073809f0fe22d5c5d3808103e6028411887131faa0bac792424981aa00b42a4854d017a1c4c3878e4b05d607641248f5085d7078408c8f38817702ec00242ad855a000a160c2c116b205cc59342c182f2062c587403196b615245ab8b45165600c40f7803f0e1212cc25a8c8f16a50556023815485630f8423088dd09a10ab60cf85408553))))) (q (q (q (ReplayFast.packedGroup 6 0x384401b803b0167197c257401586be14347c98213002a004c0b5830e81530bcc27940a590aa214418b8ddc8143058c42a408399123824668408197f2320c0ba8c7680b700dc01d84d90961015e02480450bb61744137405587ce0e5a028c6bf0d8a0cf2027c49b0cd5003e1178eb6801b00140078b2d001a000c1d185d50b9214dc59d80d315e640a4298843280230c1c0b6400f8022003c026c04f0005003e298800e8023003c213800c801f003400285d70cce151c2a68055001e00445b680d301be2bdc5b087f10afa107418680a116ca401c10e81bb14860c8c4974011800a01540078b4301fa0044006801f041a000c1d18665016500460028b43001a151c2a6805b15ee03440418b610afa015c5ae804d014a0042026c54d0a8e15f400183a300ae2df45a180350b9e152c024827d02ce00ac77b89c1121a0c8c0b18b6513d608dc09584868023000c0028b6b07262dcc026805100662d7c74d81a500221b6c3c78751081e02d40e7400f801a001400183a30a8e15242a6800f16da020409a805b0092012c57b80d116c215f402b8b7d1d362332040c005001e2db4006810100060e9c027c3a30cca12ba007c00d000a013c02880cb0a8e15340074055801a001402780510196151c2a6808100aa2db4007c0d301be2bdc5b0805b013e15f439d800e80ab0034065808100aa3f4c00183a30cca0e9c0548101095d02a60028549026a016c0328049009623a457b8e9b01a20f645b04081801a001400183a30a8e17242a680a90172016c57b80d116c215f402b8b7d01023f4c24384290da502e6332800d0152007c1068003074602ce29984a8815300145a1800d019619742eb866716da034c06f8af716c21fc42bb841d16be3f4c5b2830d01522d9c16f82cb05de2952050c667057502062a389fa80b700d42a6854b04b1014e3328fe30005003602d800d0a660364002853516d9003602d80d9000a000c1d1865d0cca00342668525010202845b6400d80b6001400680b30172014c29b8b2c817314dc5b7405381ae0334002804f00a6000c29b8af716c22dac02b87f1072612d474d842b078102ce02d80d9000a2db429880a780060e8c0da400d80b6033406c85490a9600341e78453160d016e02d8ae7000a2b5c00183a30cca12f4050c5310951016e569800515ae016c25a80a080b7000c1c9805b15d2001456b804f000614c45768265014314d4575405b800a14dc56b400580a6000c06a80cf000a016c7f08acf00ae1fc45778adb01422b9c1c9856b014e2b4c2108ad501fa02cc1e087371f9102ce0508ae7096a14cc57540a781aa016c0028fe100ae2bbc0678acf0fe22b6c0508ae70ad602cc0228ea1014d02ce00185470a9200e405c88ca814f016c06a8005019e2b3c3f88adb1fc2015c57780a115ce15ac2eb86670a922b540598ae1061a270c17780a68173154456c40b380b6035400280cf159e1fc456d8fe100ae2bbc0508ae70ad6000c2a38549156e2b642a889f4814f2b8c12d862280b7001406e80cb014e038420e80851786016c1b78bcc8153021402d40a78a9a00142a3857d019e000c32e80571f762c3457c8551014e2c243598aff0d4e27e2053c0cf1f7602945828003000a015c586854d0a8e15f457c85510a92029c57981b315f615ac8038aff0592296a053c3f50006033c7dd80a5160a0e4c0028057161a15342a3857d15f2154401a80530196011c0ab807b15fe07e457d856b014e1e641d540a7834a014c028874f0e9a1dac0e8900505ca165a052c4490101028622580818a92152c112405b84b6030202bc3f707b100c639a8128800b036c0e482a301ba3eec5d24003800a3e9400140058b92001401884a1094a0ec42ea80570a6610e202bc0a1066a03ac2a685470afa00141ef8031094a0fc4001803b0cca199c02b80dd01c22c8c5c08b55008a02143f88f470f4e2e445da872b02220abc0ab807b04022f9425f8f35058604ea02bc0a1066a00141ef805b0062128425283b10826000c0408b23161e029457880a70e42392c3c9873d0342015c23080b9087e2c82053c005006212942a4811d08ca2b0459040a58a9a151c2be8005006212940408b1307be2c8c0508335014a12841d8841307e2000c01d86650cce011404287f10f4e2c5458c81110082078c0a684c316420f546da408181420cd407580050062129401d86650cce020402280850f4e04440ab80c11f3a0b8a040c0a1066a15342a3857d000a0f7c02d8003014e02a404080b3165615342a3857d000a00c425280eb00760fc405083351f9a0f7c5aa8667057e173c2ea854902ae130c03d8455040207e45a38b5316b610fc52640b381f61d02040c003028e001401883f115fe2bd45838af915e607b42618b0500860f5404040a98166000a053c003028e011c02580a9014e02ce07c8740814f001401884a1094a0ec4209800316722bcc1ea80a68153000c0708005006212845f1873f167502860ce800280b7001401884a1094a000c7d9805b066a028459381911635028600280310942000c0c58189178d016e002803109421294160800280630014018824700b502060b980ba80b700140188eb31e26000c2a3854b023202a4050805b17d22f9457780dd094e10b459483b7005e0f9c5ef80430e121bec03f8725020e3d1c5ad405b800a00c405480a10006) (q (ReplayFast.packedGroup 6 0x30da0e0c9cd13aa241419781c083a31a7c0e8899704e6260a0e8c1d103c223fc13988fc83c307ac284850504e628da0e8c1e103a2331420b8c0683d714242828a2683a300fc0f0803303a20f740a28e3303ca07ac69a41cf80521dec1db850d1d6905760ae80f1039e0bf40b6852306ce0da4771861d0a76376477a833e839f057407480ef01e2038c76e81bb039e0dac1b384c1060a36e4134855b1d7237020e7cedd0376057407780f11c7a192c6ec81ce83c3313c6d58da11ab231b46d48221087e093450a41d19b4631646378d5d1b5a08841268a12839f148c0b6877b1f3e36e20aec1cf02ba074434585350d5907460e78edd1d860d9a0e7c2fd034613b43588ee30fbd057600981c90eaa057415e81cd8cc21ac20e4c061034506860e581a0838335bc6b6843f18c906ee30c8e24836b025420841b38ce636f20d4c6c11dfd06960098663054e0a941078ed083431e1440d8610833b150c33b82950ff505c60a284b5087e0ac20b3c4890e2905860b18de482af1aec6f5414d88ae05820a3c34f0b7d04de2e88580816b122405a413582b61ad2099c2d31b9d04ae35d85c28253181c22e40fb8ce235aa07cc3471d8d038600983f9040238fa033c32f00cd036e3478f7a817b378402740bb984a34a420b8d24816b012c02384dd0d1e1332052c06d0a8102861f983b50b6501b621384b080d70cfc1a182ff057d01a62d18ea4802b00544bd8aab0a0a2a2a00ac0150a12140c4af406786520cb448c405d80e601c42da405b8ada1f8c220403b849e09346ab403998ce318c1258c6a806f084c13340358bfe08f412181a903810066763878709ed00564a0850714f1004e0098cfb0cd202d2009c013006a1bcc43b401390de213c01a80e1002600546ff40178d2e0d747324015802600543788872802b00d400a80a511b10056009803511ea0ba407d80151142186400c888d0bea005c45986bd0fd2081c3c180371dca39ac45d88c10bca37ba01bc013006a23d417480151142005c45987e90f020a5c35e8585006e149c46240378f8e19c41748035006e00ec33d805b0d52121426788c90a1a12c200bc035002a228400c888d0bea186400b806b00da15e40eb88af1a02239c2a486931f16374c293844e8033005401c821b04e606c47398d36802700d407080150076157c00988f9114223644228677088a17d44468a4f045206c419288b30eba0d743b682b3115d004e01d855f006a00540098019088a17cc07c88b7112a1a2c74e8e86803300d407080a11179004e01d80372006157c070801500d2019c00b801900d601b400981d7108e0f2c02e80bb116235242e040bb806a1a2c22286af0bea16140358015002e075c01d855f0c5202ec74380bd0ade22b205dc06b002a005c0eb88830ade036a02ec06b002a005c0eb88470076157c01a80391132224444d876f088a17d443f40138bd200ec2af803501c2005434880131146226442284450af20d142fa889310fe0bc40d887f4802700d402e84450af217d4784833b006e004c01d87190efa05c429880bb10450176348803b0abe00d4070806900ce0174035806d0b82399c2c287431d0e17d4447411d868e1a1a08dc55108e5046636985ff067103ce1038252806b03cc01a40fd83961e1201acf73006a392446a8e490dea233a01ace49002a01a4033806b00da03f444f88271ee616dc01a851d112900d600a8f73113a164c07088a30a46225c01a85051bee146c2ff8c5b013a21fa07ecf7301fa150c50385df0c12038447b8523118e1aec41f851d1bee406445c85ff06220ffc13a888a81fb0054033806b01fa3dcc14840fd81fa09dc1398f731fa6222207ec51b01f9045e297864881fb39247b980e1003201ac03685b70dea23c441d80fd0b12237c72e81118a52149c1e340fd806e00d461e8c97032a361206bc6eb01ad038607086eb0dda03f47b98a0681fb03cc070c6eb0dda1b9c00a80350072228447687e70c260d4422280e10be617d445d888d1ce609cc4218d41013a1d646148763036203f473640fb8a86151446c80fb11cd041e20c8d7a81fb071c47a88a7108e3a0c47381cb115d03ee2f780390076158a07cc5f30bea221205ec03b0abe211c46540b98a6610d2050c5f30889005605c80f3002a1b9c05c801509c600ec01b87190cbe1ab4241877d0a02146405080bd115e22ec464834f0dda1a0c1ff88ed09e2167c37e88e7103a3a3207bc6731be902ee01b803501763a646418037006a1a6a05ec01501ee1b9c05e40f781e602e205ec0b901f2038407c88ed1d16223474188a7036223b405c84450be622ec745888d01ee3a0c01a8039017a380461540f98dda005207bce83114e0c4408b8313116503ce28d877c81c300ec46c855f11d9037e346859f0d59036e4448847110d02f604e8842817302e400a80bd01af3dcc060c6ed140d02f63f3801481731bac00a40a5807200ec2f785668143122c01b803b0a1a12ba02dc5431c99005643d8529017a21cc42e80150172016c430852310ca10042428823014213e41b087d31c52029205cc50d0a32146c411886510b221dc19780a1017102f6291862510ca1df43cb85290a02146428d834506be2174411885910ee21544158401014217a432840bb806e00d446d40b5806e00ec05a84ae817319b42f4847e816b14b42564015802a) (ReplayFast.packedGroup 6 0x18b409c427786ee0dfc09c40dd89360e2425286c10aca0adc2b0828d03fa037436f8370827309dc09c8c17031e33e213bc0d906da060c697413982ea05e462d40cf819e04e4679818f182504e60ba817918a9033e69480d903060db2056c3d113a5013e29685290c52138c299804f1d52033c1fc8ee1074a16b403881fb0ae615d41e38df7004617342ff80ad018609a413b81070271033e29a853304ca14b400a85290a46064415581790936133c1c48376809f005431484e30a66033c1fc83e9094a126c1fc8389009e16d209cc6f513a5013e0ff86c1009e0e2436f85ad1f123af42e68370819f138c299852d0556099429a819102f20dea01dc0cf0c5e0bfa00ac52d007618a42718533099e14d4291852909c200547548313074a3ac411b839d06ed00562718533007614d411b85230a520dec04184970272005422c83d18dde27521cec083027218b41ce403b89c600ec1528ea90a6a18a429984cf0a5213841898eb1074a0994155819102f20dda1a8c6f50de628320f9c3510c5e07ca1bdc9130dde245201dc5330a6a14a4291803b06f6125c09c845907c90f0637a801486f700ec48589050a0624521bbc90707aa242c4848155121d0d6e319810685570ddc155413986b604e46434237846e291a01dc3c100760f521bbc63306f50d6e1ad8376878334a41c78d8286f718b46c242ab9b0618bc6d740838556020a1bbccf3195205cc694435b831605e463d403b8c660d6a01cc03b00720f446bc414d9f5a05343178ba486e30c2c19f435986f60e346b041919a560d620a1c18b032205e463b4009828600221b7c37106ee0dba15ac3c1056a31240ba8ce8878305dc0c883c087cb275428389ce835b37040d682be87c732bc0c38c5a87c30cbc1958a1e856f12942a382b70ac9023e04780c287bf24541ecc6f112250f56483845912090f4e2e485d508650f461288d4487971b0440242f182fa334209cc17f199d03fe07f813880130b2400442ab8fe631f40ba8bfe81030bc404082ab1d2631c21e4cc0d030e31d21e2c317065e272215ac18f02f2303a027c2b5009d0e2636085490d26372c15ac2b507110f060c68c14877f30940c08cd0877b308c0ca8d28807700ec01c437397fa063c654421184220dca1d8cdd106120cf2122c5c90bae09121d6c22f04721772121c5c90bae090a15bc15b1bd20adc027419986fe06641d68c4b0322316a1d6c18d031e369a0cccc271a3a066469743ab994605cc67243a9875a0ea41d58bf5033232221d6c3ad031a06240c88bfe875b354c0c5818f17f10eae0cb87bf18490ea660e87bf19050e9e2c9858d14f90e761ce8c8b184e05ec669439f87d60f321c4c15b1cf1052e3608dcd1cba052c2bd437787120ddc6c8439d8fe632bc1cdc18b031e30021a5c14713660d2c4df41c183821152047c021011e3eba1cbc6251d2d0e4e1ae868087073dbc5618ab0851b08cc1464303860619aa1bfc37f13f216344fa42cb858e0b2c6a6437f8b262e6a108c2111b120e0c6b1427784ee26021bec5b50b5a07fc72b43739a12344c1be8d1885f30be4335431584020c52108c37f071235ba0a5c39b078d04fe02481f900f503762e682110416108a06ccc230c5a309a06ac14b027e3012067cc3d0c5a30e2066c0cf019a03640698bec819b308c0668c5e819f035406e80cf17e10dbe6b183731aed0db6669862d199d0d96643862d19150d66684862d1a190d4664b862d19250cee0fe82be864b1bcc37688fa81eb372c2da40bf817e03d218dc3851a79024610a809104d10c562da861f00f50c4e2ba83c7073a12ba0a4c03f02910c1613d827711010bfe3198c5683e718cc65541f18b92175421b41e583e20bfc0f981e51a9d0bfe0f88d3f03d235a20f8c1e703ea07c46a342f383f2075a178c081031a1faa155c17d03022fd2040ce99010109364d982ab12010026126800885df126425842eb8a6a08c2172c6eb12f10b8e30687bc85bf189437142c1890a3a5417642478d1a091a159c08d012609aa14fc55d053e18020b3c1670f350ac663c8ccd030e30420d6c1ad03b50abe691841b18450ab60b189c48557058c4db42a9914a272a153c1cb0fb10a9628a8df90b9640ca151cf6709590a5628d84e31ed109fe0bd8175190909d638087d684e7088c2a8898884cb0994319862f19e9099666c862d19b909860d889aa84bb17342e3845e8153058c24280a884b311dc73b412f853a0ccc09742579e36156c40c4253892206a2127c193183500c60ff82be801702fc13f8f2280130794399871d016e0024005803084972b34060c6eb018109261ff850509e1091e2cf86ae847b1afc30b85f10bb908c634586b0845b14cc32542298b4a09720d0c359034107867d5820103c1055634283bb0c1a100424287ab0881004e0098154844b004c3aa422180263b4210fc0130ba50876009831a8433004c10c420d8026124a0f6c0131bf507ae009839e83c3004c72f41d1802620020e7c01308110706009840a8057004c015407b802601ea0a4c145029105760ae81f7084e0564524807300e2017c06580e301e23dcc2718ee31eca196c32587750376167c18a8e191bb219242e681cf03b63e7c134836306d60c0c34585290a46149c2988431079a0bf40e881c1020f07840838d83082e35f2083c41b020d078661d8c39082a))) (q (ReplayFast.packedGroup 6 0x73c187402d805e00b45fb4181871231340c4417782ee060460d417782ee063460641898312343a0c0c18119910906362830082f731240bd8ce882ff2944120818302fe2fda120cc0d032a31d20d3c20b034e09020dec5ff0bfa1e920bec17d049d069e76c81a7037900260048d8680cf019c50d424f875634620c4c24f190100266348cbf001235420bec17d02ee062463d417d999e05f46434299864e0e6a117c317045d02a614c80a8801f03ac0078f5482f705ec652439d82b239e21cdc317065e292a093c66909060eec34287bb1c06049a1bfc39f06fd0e5e3768a76831f02bc33e80b082f30e5c1cd818f02f2302a1cdccdb02ea30ea1cbccc71a16060c60c439399ae0e4c0c7817918190e4e1c98cc883170e5c1cd818b02f231d21cdcce1193d0e5e6648d1502fe32020c3c397193e34540c38c44872f1d7c0c5818f17ed0e4e0c18c1a871330fc2628d0e8707020c17e8b9c86ff38b41e7437d950e1ba4545431b863609221b8c20504561d643e48d9b0ffd0dbe37a8a8c86371d846a042f58dea28ba153c6f5155900660b1801884eb0c6c547425187062ad200cc347003108ee1028275045508261288ed282af0c5c17a41298a0e0a9a05bc3bb0c1a1a142a2848508020dbc3e787cd0f5a1f943dd8443088204a42dd84b7097218ac22d858f084a055c11d871d041202da1a6c34d0c1e0dc21bbc4850cf60eec6e382c10f9e1f9435085ba824f049c3c2419b871e066a1b9c4011bfa0bb21b8cd410eb63b2a02dc3bb00b50dbe0b187fc86cb017436b411d823a0e2c0794015802a0d921b6c2131e210ac630e827f85021e720b9c2b104fe307c0b98bfa86cb320460d817b199103461c58cfe8013034400442e987760b020f8c003074607c208fc11f06c90b8617482e113750d964ca834713250d6e3d184aa86b3111c31f863904a90d5e080802a8693197c2544335891612aa195c0731ec50c6e3758a8a858b0b144bd431586ae28ca189c5cd04d10c0e3758a0c85f332d469384b51a5909361268d9d07c101ee23d847500f50bc62fa840c8513186c236828911d50b961728a06859b29641668a64858f281c53382cd14b90b16375897e8573000c20d841515d10abe2e785c907d2190a155c6190f390a7e30e8f170c890a3630b85a30afd0a2612a8454850f0a0c142807a84cf0a1c144807a84cb172c2e8864882c30ffc0b0405980060e8c73e8b7317ca2bbc5ad8059168108fe02882f9067908f61c78358834b199c0d2423b8d7638ea11cc697072507fe0ff829e8333152411e4191880a0e8202dc60d00b506160238a1c82870d3427a411f869a0d244d940d9858e0b1465b403b855607cc0ca803a815b0e9c05640bb81b202ea08cc5c70b9a099a06cc0d9055d04360868119023e32240bb8c7c823f050c0c28c7082330434146818905e104360868c8302863292086c28d1a3605cc6744083810608fc0868c09032a31c2086c18302fe2fd206ec0dd077a321a06ec373030e062c62a40b982fe08e2056ca851501021e155803b03060992026c31b0099017608c833c809b037469e4015879205d40b98bf6802300540268101010e004402684a3094a02e2008c015009a04040438523009a18a42718015094600442a485c90a8e173c32e84bd0da60c0c37185351d8206641bd4011809a129431484e30a66128c02e86930dbe00441fc8db10a6a0df41b7835b0159004602e86df0dba19840268015020204347948010821b013425280150202056c3608629024a0ae42b2816b02da0b4c52f83330c05017600a804d0936017412f816c81b3106420a8c2080bb01347c38014809b14b4314801509c6064406c804d00ba047c349810d010f021c291816a821b1b04086405d8c52138c0c8804d002a03640438f2b00ba148c34983ca832314b411d801501b2021c7c883150a3a14cc29a84e303220aac18981f2862b005406c8087015e08ee29985350a46005406c84e304761b5c1a8423b866a08ec0b68191055607cc703831383160dea12dc055073211520ecc1db06c2076206cc0d909c6096a181c3f90749036606c8e5900290366296853509c6005406c82fd07521b5c1bd40d98a4614b429a852909c614cc2678e2b06a23aa431485ad06ee0dfc06c83e31a5d03661cd8365032a036217fc6df06050ade0108a34856b13ec760411f87f216d40ff811e851b065c0a1817f199509de7158361072d0056271801504b714741a8424d9b3a246c1968938847f1fcc0418179031e2fca11cc195032e303a117cf0d06562862108cc61087e350a0a5c8750dde21e206ec3870702340a027c3e50a120f9428289f0802b14b427180150dae013c1bd40cf84b634ea027c4e109ca14d42948523002a1b5c31484e3009e037452380eb093e08e4117823f062a007c5cc80cf0cce013415d812481bb0f0406e40cf89c6148c294853509ca138402780150dae18a429986c1019e291c075849f047208bc09f8f53192a052c3708efb078a0dfc6cf8cc119d60b546c782c70499013e29980150dae08440568459009d04e60c8826502f20aaa06ec2b5077e346a027c9df0dde277200ac04f09c61384314801509360e246d882370a6a14a429184a30a66133c06e8ea904ed037602784e309c218a400a849b071236c411b85350a52148c2518533099e037413b40cf819e) (q (ReplayFast.packedGroup 6 0x28e0518e9100fd028e74886ed0055027e0e68c7e812f384447f408585ce281a03fca090dce282a03ec1fb035901a64e38355137501664eb845913c1014e1a789008083277c22c89d4807f0dc4706897e807b0cbc69c403393be279c4d289bd0342280a015ca110de6282a00fc2f300d1004e1798188801b17d40d2400781a605c2002c3d70291000e00185350055000e0068113005614cc01585490a96000c26c8f6c800700fc020800d00060e8c1e985cf0b9200145b98b6d082a190c51e85490a8e02b453f816915050016002803f0082003400183a307a600ac51e85cf0cca151c2e485490a96190c02c84d91e4e007c00382b9082a08dc5f280331785001e2e785c90c86000c1d18e7d001a0f4c2678a3d0a92004c0038529002229bc01e8a771506055453a401f801a000c1d183d3147a151c2a485231c46014c0038273003e0ae40564059807e173c2e4864300060e8c73e8041001a0f4c51e85470a920534503803d17ca1bc4128403d947a000c2a38549082a00f453f8a830f6605a43c68f4317bd014e2e785c90c86003400183a307a6148c711827305720e9201fc03f00550106015800d007e2fac5f18a3d0b9e151c2e485490c860944316877e807f28f42e785470b92152456881d2807b105423440338d9a0942015c0a7001b146c51e800d00ca14b429782af005628f40a5402b84f228f41f1804b008e151c2a488c311a223840b4807e801b14bc006401f8b9e172432181f1147a000c5f28aef082e004e373837c801b14b428d8531001a00f433380531faa004c0a88a410575004e006803d003e014c3ba801300fa0f6c10d8243012e390c26981210c52028c042400d803e07c401e8a3d0006173c2e4805900a605440068a41006600fc321896500562f945778b830446105c48e403f82a2290451e8667007d00ce0a88a41008228f4333814f006600fe1f4807705763742019c0030b9e17243218141005606345748aef15b207bc08d402b83e228f400183a30a8e152440a8145179202b453f400d82a2027c0808041001a0f6c51e8003006619742e785d70cce17242a4854d1bae00fc01580cd0c863f0409689651c662fa2066ca3d07d20fb409880a387020e1c5b1402b807e010400683db000600cc0a7802b1f8204b4719402b9712086c2a6854b005601f41ed8a3d0a8e15242d686290702021600183a317862b8440a80a280b3007c01e80410bae199c186811500870f1402c401f807a014c4ba801f00263f54042818502a1007e029803d0b9e199c2a385c90a9a003402081510afa401c15d827d007e007c32180ce803f28f42a3854907d216b403b8043024a146400f871e80b3245418c89028087173c2e485191e0100f632e85cf03ce014c0a88ab70086016415a8101013e13ec37180cd000e039472181531dd63f5452f84cb007a1bac02183db02ea2dbc1c68bb682eb000c0198e330dce07c451e80030746151c55c8a2d151606bc51f4121947a092a072c65d0b9e1b8c55b8a3d0cca17242a6900704fa00fc0678643055e0fb426681c10a55033e1ed8a3d000600cc2a385490b5a3f045ba8a071c662f843168be880b3079c0298151012e016428680e50cca19742e785c90c8628f415783ed099a18a4803827d156e048432e85cf0a52033c3714121807e003402180070a5610f437583db147a04841cd81e88243000c0198e551c661f143cf846703c5039604b900703da04840f88a3d00060e8c0ba82e11fa2241202cc05302a228f404b8ab70a8e15242d68fc100b1025e2ea85d700261dd404b80e51f3a3d6c0634059947a15242a385ad00860f6c0018033001a401c13e803f16ea38cc02c839b12c907a637586e712f5079e28c81e682a328f42e785470b9215240a841e7947a173c2a385c90a9208dc0a8c6490b5a0534766414580062dec2a88bc8825b04b40fa81e9170d04b65de81e7172900f601e87f10259050612280030a8e0542098c003074620545e18ae116020b5c5e0411580060e8c5b2881515c204c45a6404182820102021c145022a2dba01ec043007a2c121edc00307b60f745f043718dda1b9c4bb427380060e8c08084a307a61bda0a8cb5d16ca2b5c1398b72829f0dc45b7414582a2053c5b1404196de0514596403f808200fc597437195d606345e241e39722078c5c0431f863e0dc211ac2351eed003e075800f01550f8e03280630ca50a7e7cb829e877b18641de43e184ca3cb212ac4510c36113412a864887ab29841a38a6887a318dc31e4023804617bc2f985591f6e192a1e4c9b91e9e27120b9c11f02e505d61708b63169605d456f42e185c226a417389ac82ef05dc66f43c78da2384a04ac09509fa05aa076c5f50c3232540768dd88787058c4e343c1877e1a946c743bf8d461a846c543a78a3a0e9a1dec64b1e8a192205cc0b917f2060c63b43ab8be6101a1d3cea91d5d0c5e18b89c685133aac2018c8f05110e6e5b78b5702ea2baa18bc16313dd07ce0f98a0707361a9418b43a5950e1b9c54443a18232385201acdbb00690e7e6b486a11ac90e6e64e86a119410b1e50386eb058d0e2617e8338834f3e5c0d3423b863e08ea18bc6a3195901a603481d686031734742406980d2077a165c51d031d093e26680550951036616580d91979073e64c8c3f032a36320c4cead0786077a017cf490872) (ReplayFast.packedGroup 6 0x5dc4f68011054d05de2828c1507861bd415641759316004417a41739ee6138c060417187861ba415440af8386008405741619ee613640b08011122105867b984e302c105be37389e082d30c0413441678a5a055a0b2c773057504061588101088e38c20b0c0c11eba25f20abc51b02ad057e0cd831e82af14bc006415582c62722001c0030741054e0018634801f000c007415180060f420a7c00305110536001839c817b000c05e414b80060d620a4c0030759051600182f08287000c6f1414180060f2a048c003012104ce00182528263000c0b3412d800606a206dc00301b502ae00180aa8257000c39c411f8006385208dc00305a5044e0018eda8203000c3ca40fd8006098a07cc003086103b6001828e8113000c04440df800639e2066c0031ec102a60018f78814f000c16740a380063cca040c003101501fe001866a80a70e8c136400d8a32003200ac12b0d9d003600a83df1d22003400a8130801b003429280a2801b005448a80150a1a0034373897f128a24ec4b1895b1c423b8c3e98edf126e38a46188e8f125a2484158803e801b00540988003001a12747bc850d002a1404653891700a601044a1896112b2121470e86fd103a19fc01f80df12e101063738916802b01fc2938003001a1274253807f0a52033400a8e43014e3d8419e808102fa03b402040a7802a390c066807f001a129c2868501014e03b40408311067e0ac44f889bd1392279c08f80a8814f01fc06680f8802b000c006849d00fe347c00180cd001a1274253807f01f203b400a86df04be029a00ac0f901da1274294857502261864253850d0f2e03f408085fb002903e6748835114110336001807f001a127425380cd1c8603e47b0833d010203b4748876481f3003403f80cd1c86129c07c80ed01020cfc158836302e503b600186190d8203b4780800f004602ba07cc0f90ec90336001800d093a01fc07c8d1f0a5215d424e84a70a1a033430c8113028a03f4053810105c200560018015030232340da824081fb000c30c825f053a1b7c10b8a5f01fa0c2c2e6864308760afa089c6190d26372c14685831c223b22080c6190b9a0f1c3fb40a780061b7c05340fd853a03f43258643067617bc0df82be81fb10ec6dc8003191a06d42ac824081f33a4403f40a7828208fc0404095859a2ab203fc0bf00fe003401585f5012a028e2868097994e14aa04ac0030cb6186c114809480830104504405980b2282a03fc00d005602fc08a83a30a021434653852b0452025c37389e713e227544c7848507fe02742f6807e812f275c50880a713e501fe20f8248805700ac376807e812b22d412a825a802707fc15f400d80262454009800d0146148c29485271212242c48289071c421f3c37e87e5102e1bc4489855f012a24340218766812b15e4480868b01be025c07e890e802702544ea8095001a028c29185290a4e140474889e7141a27c44ef82ed07fe1f3c3e987e51c52040450180131392055c07c89a506c226f2009c5a713f61a4c4f886bb13be18642bc8e11002626942f3898e8203046c2dd40cf83720bb204ac00d014604b404a86f113a5025600185230a4e1b0404a80cf055603b415881010d2e39c41a286f10bd227bc0b089c682030cbc1b1811f0202311a067c0030c321b0419f80cf001e0132067c32f1a2e0e3c37889ef131a0c7c4e34095865e148c29380950b4e0522009c0030bea374c09b8013005200842084095800615e419785230a52186429386c10a02051406781330bea0aac6e98d31022602541708177020308cc3788ebd020104ce2f486b70a52148c293814b07f604cc37889bb131a050c500414b93b226d44cc834d130905263788100819f0ac4067414580061864360800f015601cc03883bc819f15e430c8e111c4e0d7c33083430c42033a0a0c0030d820bfa080c10113dd04ce4d1899f133a0ddc4cd412d9d220036286800d014614040968131858a07a426d412d994e04c406f855f025a25fc699894312c225a44b88959127212141ff85e50c1613c43e786fd0faa171449582b1123d04b6098855f025a1b9c76f4131994e24542af812d0cb614ac30d86e7065a0ca449089350c42044a096c6e7128a258c4b580f712b504862fa81650376297a08dc5850b123c3c4fd4115865e2afa080c9f913a603dc4f240d385360b6a006c00d017f02fc1818a10817f1b9c396409f877e0f046d2400d994e028c00680d30a021434295861b013e09fc508804313e2279c4e4831502dd027e1268ee3142227c44f389c91c8a05ba019c03314210036051850d0a56027c0808ac91cb6003204fc0030146143429580bf02020d0c10c8f79013d040630d80df0ef6323435a82a3209e040435c81c0817f028c286852b01a602fc4f889e7131e2694242831b13a902fe771861b01be196c10981150d6a0a8c05f85a902460a1c13240bf8006196c35a82a307a2048c05f8224813f0d0c04f4115800640a400780af0c960adc13440e58246057a069c50d01a60452006c0030c36196c2fa800d041e0bc413f836b042e0c2411081eb01c9045637389f28227000c2fa8ac90266297a069c0d301450396080871881a7157c06986e713ad034e19786e7014f029c33989fc819f084c10b830f02d61ae4159826f0506076a053cdf513d1028e0538a09014603363bf80a786a2)))) (q (q (ReplayFast.packedGroup 6 0x1ab44ad86790d1a25cc2c3805a8023025c17580110a81025e2ff809704f61bb449040978c5217fc08d85f702ee14d42e586ed012e104c783851f12b6042c55981071976360402a84b51afd04a6376896282431bd44a786ed02c2254a08dc45908ae1bd44a7811b0dda254a08dc2eb0022044e031854081db14f403140e18a3a31cc09780590d7e034c0a68159024a197c0a440d398e60164060cea906b502de77a8ee702e602a475482950a3a1262056c06b05c2062c0c7839281470bbc25540938c520302005c627001501ee79b8540808301ac020891480d7003c48b86ed00f50106007804080cb2b246f386c10bea007408d80650281003e2948093122a0f6465389070146243c306806b1222024c48a89090d0a0eec76a85850ada1f843e58523001e242c7108904814701ac3268910812701ac03dcf73122101ae37a8e911225006e00d80ac801b006c006406580360482031c01b02ad018600d816680bf006c14340578036099a025c01b01c1012600d8224808f006c10e40458036404a017c01b1c3d007e00d81d0803b11dc00e83310c323ba42f986c10c92190c100801f01de0a2c1b6835f1dfa03b4715810f03ee01f4137401f803e00741988f7d053a006c30c85f30c860fe432482010d8204ac00780451c5614b42d9802f086a1574252806a808b1b0428c84350dbe028a00fc01b1efa003200ec01b053a17cc30c86c1003e007434a8133025a083424a811b02d5007e30c8e18803b022400d829d1cf6186477485f3003a3cec564830d003e357c0b285db02620aec0fe828b00f63e1421d8642803b007400d86c10c3217cc10f811b0dbe050200ec6190fee3bec738865f1c561b040498a5f1f223e3c14e85f3029e006c0b283b3079a0af40c883568037006c02380d3104a018402f804b009201140318065031a21c440f886310fa187c291852910da219c42f80b70776215c02b811302522134429887903963bc46ad8291060a084200dc0d3003a006c438851f030a05ac034404782e2011c069805f00ca14940c441718a6e05c402380d300be01942908517090105c6297804700c2007400d816b02e205e4092417182e2006c412801d02d614bc0418fdd08d614aa0b8c0d3008e017c03285290311011e41281a1103e21e4023818510c605c430f85290a4621b442f812910ce02dc0898856830b149c192404790f20684030805f00c6019402385270335011e43c801b104a00740d2816b030a219c299852f10c605c4023805702c6215a0d2c52302e10686069887083371b9443e417981a621c4412805f0036018c8088dc30526212413d8178831b034c376887082e3034c192817111e5062628e8480808f012c0238cf719e212d4659415f87763552069c0d300c2017c031806502be21f20c2c8250a12141c42d851310cd057e373818881a7187c0c486c7104a012c00e801b0a46149c294816b031a21b4431885f10ae219c1dd83230a0e058c671815f10920ddc0c288750252034c19e418d8a4614a4293861f0312044c02b8129904a214c436886310be2134094886683133dcc43c418584160a0430e8d4a82e31bb437388ee80af0d7c02b40d38d22034a089c69706ba05c202bc05704ba044a069c049008e034a0b4c61d02d105c61508c2e82c3004411841398dce203a098c59b1b99035e1038138815b14c40b340959322393c4fe827b0bc226c448b83270cee1bd40d88a0f0a3a275c04e82270eba0a543dc855680d3147472786bf1c0a329c06b81310a3601642938ef5054a12240b0869d0d3206140c480690dda0252034c17106ce16b405686f500d20f52056ccef19da141405641898a363bd416341858a363bd402c812f05ba063c0c289b9010a0e4c0ac81a3024a01cc0a441858dea1bb450740d78a36149c77a8ca705ca149c06b86e9122d035e06b897c83030d1c4e241618912093a0a4c027074d02d61b581bb04d1022600780b51d0211dc32d8e370d1e1aac04481490a82143c2954149816a3a0471b865f0d5603a40b0822502b23dfa044c5f30806186c475808902923e420b0c0b501d20722007c477016a186470c81610cb6003c0bb41618d16186470c80b50be6058407581c8816b3a4423b8519075617cc6b88181016a14aa0c0c4770a32138c1d58ed70be635c412c81610d1e14aa006c00d0a8105f6075823482ef138c2a041758112370a008c4df002105866ef853703c2190a09cc6850271057e19185bd040a0c8417b86fd0cad04e61dd85450d7a121420087fb0ae219643d482090b71037616a834a817708f405d837506f2340a05dc23d1a0d01667b984e309b2147402c815f0022274202cc1610a361b5c09c8333017614cc02c40bb8da617fc28e81bd031e1dc4783838b031501660b0851b0a6a016404184a5017602ce1c6839280b3146c0b086d702720ccc28e8f7309ca138c6e880dd0166148429180c100b102ce272851b0dae04e41998dd105fa136477581610a3a393c27084e3191a0edc059868105c2061a09ccf7309c604e4291817382e60304505417381821bd4507415f82be03040be415f81822a2209cc1610a361b4c2ff86d70a3a393c7b984e302da05cc243823701623c1c195813913a2262c4f689c5055a057a0b9c16109b2146c36985ff0a3a3dcc271817302ea05dc4e8817d80220dba0bbc16d013a) (q (ReplayFast.packedGroup 6 0x1ae28d80590a3a01742a04069807601a428e8e4f00bb146c80c805d00d60382034c06900b2044a034c0ed00de147403f806914f63bd41cb407f81da01bc0948ef512b900160a58e2f000a06da03dc15b00f501be7278511006201647b9851d054a148419a806b1ba23cdc04c406b945601aa033c0670dda1bcc557406795521b9c55340518d0a0ba2022ce35008100d637a80348077006c018403586a2006c02080690a3a274a017ceeb00ea0772016c04105c20e4a002c61d0009009e362844701ce047c04040259f361a3471c400b822a0102004c5070081001e16e812f01c202dc0564005842a024407e826a8003001400081a301e231cc04d8a4904ca192c18081991c9e16ca002c01b1492068c639809b008a00040028007001203c412583010c9609947c183810716034c1a183af0f3a185c21d8107005d0026004801b18662fdc0bf8c45032e073c518837918810026078824b04ca14c47c180090016327c20c802e801705fc0c98195039e359c51883791b2500266cb81951935001e002800118e602fc02c8008800b31cc00d8535000a147407480c0800b14a429385230a6a006c00081a301e2038c0658c7301360114524800709623cf42ba800b02da1dec77582391c22153c0eb83bd0b6a079401d8a071372021401681f3073e0014059819517de025406a886b1885001665e8d95000a3662005c09302fe3b9c17040078a4e148c29a801b0002068c07880e318e6026c0228a4914563f540928103020a009c088800b060201bc1a18067061a00946728c0f000e33a2012c3170de200fa005c00b01ea021a005ca0709521b0407c8dcb0dbe16d4184833d0532027a000ce910346038c639809b008a292472d853501ca28ac7ea812502060414012800100a2053406d868d03b600241d8800b06d5002628d80e88003009463f8367006a000400481d71be6076c135868d0bb201fa004c0dd001100d614c8035045d034e0698d7281cb14d47b382d080170cf41a1820f01c6069c0058269146214ac2e88e0a81bf171c1894093867a0a6404940d3986a065464840b392ae2a742838aa4816312c42468fb680ab408c358402f827209d2001ce370d6a16a42d5859f194e16947b38033011214c4348868b1e0a14ac79e84a902b20e647b5802f149213fc014810901c637440ae81db000600e402d8992800f060c20c8ce719c632c40038c5c806738dc34884e30a023cf474085ab0066011c0ac8ca701fe03942d480890b4a0d241cc865b02a602c4280804d01760bec02e40338162091c7408e370d22169404484e30a020d247b58029146a01546538f3d1d223bd400681590346038c0b483e100661b9c020850913ad02c628084e31c6e3cf47408ef50c820034077815900910036271800c814f02c4217817480df17d475382ab0a5501a67da8413006201a4037838f0ee101be2098069033e034c034819f00de02ca04ec0310d7e037c07483ef069101be01886d30be237440378075082601a40cf86d701323cdc2908ec1052602ea04cc0590a8102566018c53096a3142034c0690a0a104c04c809d014e0254069c0591d52031e1ad84b107de150204ac6d700620b2c04a838918360dd460f40958dae00c402e86d30b9640cc05b85f1015a27b40b086ed0129029e01880a7015f28ac05740a79d52104c03540998826029c04c80a70062031c6e886d700ba1b4c17e85f10b5e02ea063c413014e1e9401883a90672046c1ba8186814f01a428282a51dea288c37a86ed144a0584514406980d2029c057c0310dae038402e40a780d2104c04cc0311456034a035cc7300b20d6a034c06b00d21b5c1888d2106ea3452034c0a7013a026420980311d52020c7ea80af00aa129417c8069130d02be018806b082602dc14a80ac814f104c0188ef5014e02bc06340e980620494013848f074d031e61284870ee218cc69440af9d523c1c559809b18e630ec317863318b631542db85b10a7e3bba053c41300623aa4053898b04c227da053c0a71e0e026c0e28c2c814f30940578cfc80d70d94018c6d706661b4c2f88031138a1b4c2f890110062262c05384ef006201ac36985f10dae0ccc737901102da27440b1809d0a0a0c7c60a80b101d20e3c66840a780621b4c2f880a713d900c63768030814f1b5c19981091cde3aa402c848b1d6a0e9c7db8c730a8100c60538031202205844c840a7a02200c437a898c8063029c03586d7066639bc13d80310dea0482018c27b014e01ac36985f10dae0ccc8088ea90d7e04ac0b681610062031c154812714ca295c282814719d904ae03586d30be21b5c188833320223aa435f85230062031c4e5820504561d644df8d9b1d1d049e11d89be8243027409089ef0a46283a090c4ef078614140b68c15046e336a053c0a71cde1bb44eb40a79cde1bd40b089d280631afc1b3836905361a447448ee3017a139c053803103aa16c2063c6911dc602f412b4081818e186c0404035866e00d208dc383075102f60ad80bc81db14e4076410b8cbe049a06cc6bb06e502e62f9843280b7036402d409782da024e05c817a80b7355c06c8cc30592364a01fc15513e10046008805b0c5200fa02dc16106f6004600886f50126003c4be40119bee146c0088533002218a420981610bee04841fd811b0dda25ac02d83f709023bbc7fd405b9cd2) (ReplayFast.packedGroup 6 0x1f430d8036804316a40018f2d0a42323402a400184ca0c0432d802106d602ec020808100020514276800280430ac4040401f803a16ac2cf85a90b4a0224238863b003e009c011836b05f602d408f8a35073200a4010841101da3ad2011c01f1ece011c05d81590a7a12aa00ec22d0d690066033803309da14b4275805f0a6a00560688d15071e359a006c005005e0212002c5230a4e027c74880950cf6010400283450c32024435d8485003215e404c82e70046133c006801d1c32005412c807f007a09c4037819f033a1e2c1c8400d9d22025400c857901320b9c038800506be026c00d8527013e024424286bb0082186403d804f0636092403a87cd00ca003403f4023803214a400b80910a4e027c74880950cf6010430c80231dca013c16080510772397404340238b0a149c04f84850d763a4404a867b000a1864038857906be14a404c809b002e0b9c20082e3010e166c037866f0d52202440185e7033a01d4032807e803300141a28527013e022c00c85230122121429480170802008c102820700ea3dc404d4019803214a400b4019803201ea011c0910046022a00cc5230a4e027c1fd808b0122121401283610132006402040258a4e027c0488485000a0d14045809b040e008e0208043007e203200bc09d02de02743788e9113b9005628c80c5076a00c40be8f4080230cbc020400f8a6a000a002c025001e0b7c32f8361003638ac29486c1095200540168011053e005c07380c300460012016c00f06c21894715852900e601e40478276802b003c3128797016e009400782df06c2006c79e865f09521b0400a85230c4a1e5c142802d00ee11f40d18112805b0a14080805f02b2048c053816d0059009600884e1001e14cc0598017801e18943cb8e2b0c920ef432581fb0231004600786250f2e02da007c02f001e1a5c73880850022009400785230d2e0a8400b82d8804b3964008c5290a4e38ac017800f20621a5c73885230036004477380350c0a1b0401289ed134200e40e389ff13c61f644ed40258d9227b44e286b7134227fc4ed89e3040e151420080af0e0a26ac08581428023003c34b8e710036148c818802f1c56149c29486c11e4238bc0648f0300b23b5c26780bd010625744b6895700220234028400f8a52016c0078e2f1e06001a007ce2b005e003c00d8085006a017401289a100c61b341c28d7880c726e44ff811d13890176715802f001e148c4f6801b010a00d410b804103be141c01c89a080b702dc007ce71002a148c4228e2b0a4e14a402e800e806b00bc01a809301de018c02d86971ce214d479f80b6812701c47388cb880c7268404d8845017d016e138802f1c56149c294805b00ba211403189b880bb016c3788a0113ca271c05689dc80b7022c04c809f010e1bfc04e400f9336267c04d899d1332268c1bb8507001d00d671580930c3240c46df801b005e00d4293852900b6022c04c809f01360dfc1a9805c80b7024c422805b017f1bc44d1405b812618648188845005e00d41388e2b0de228044dd805b138d02b637886ff1375024e01780350a5238ac2938093137240c43028523015a27144d0808513da27fc4ed89e3015e26ac25d80b6815f0c7433a829701ad02b6291803502da149c3cd801b006a3be426380cd00d604340074093805e00d471585290a4609c404286b705860f244e289a113da27fc4ed820701e6100436587ee80c727144d089ff00b70c6407940359c56149c0388e710a46006c77c805b137200d4020405b80e2149c1508eed1dcd00d677c82c3010a36fc09d805b0a0e27b2017c1610069005e29386971c5600bc00b405980b23c0c031408d92ba024c281893e80e31b7c00ac697011a006c34980710cc20c3c0d5820f0a5202bc3458695002a1bc4056837f00b9005600a89ba811b1a5c34580af00e21a5409e801b0a4614a43498217191a077c1e780bf0de2003c4dd808d13dd02fe056805d810e01740af809c816f00d4058ca070de20212046c50700b501c629486930cc218941098d050a4602c40468e510fba01c410b81d88163148c10b80b08167139402f40b184261894349876904de07e40ec4015931a00544d140af8d2a1a2c04f86f113c900365dc80fa800f001c006400b800e002a01fc007007d00f6003803c8057001c0154043800e010a027c007009d02b600387b48147001c19f409f800e279a04ec00713bd026e00389a48133001c4de4095800e2832049c00712ed024600389f08117001c4e44087800e280a042c00714110206003834280ff001c4d7407b800e275203ac007131d01be00389fa80d7001c19e4015802a27bc034c52300cd0056003801513ba14a405f4015802a019e00380be802b001c1018a0d0bd60cb429389e50d120024242861501b2193c32a801480bb001c68840599c5e3c0c2a0403b800e019a018c61d0be63dc423b8e191e8210cc142808a802324f4008894c802713a409181cd0d6a004c1514025830226e2003c01b0a3a001c0188ea900b9001e75480070a3a016406340078a3a001c294809900b23dcc03d809c800f001c01d8e4f00d5001e28e80ed1c9e016400380b10955001e02c80ed0da617fc36b8ef50a3a009401d806909de027429b8075072a0d9405d8ec1000d009601d8e4f0a3a146c02c8f73014601bc2a0809d004a04d2037c51b015d))) (q (ReplayFast.packedGroup 4 0x2794008845708ee11c4320863f13a6005c28180f705da27e43e780531b6d001e0008067000a1bc430c852713ca004470c89d3000e11c400b800b13de140c17680f70f9e27e43f285ef102619143c88a008017000403440078002019c00286f10c3238644e9852713ca004432485ef13f203dc001c52313dd0006007853500160004003800f014617d47538002801f002c01980610029002e740800b000e00042d48641022613b402b80a28017001c00080ef03ee004c0e680a300d608cc15f4007800e002c00786b5002713b4524400f800e002c07780010112196c31b804b009202ac0ac80410086006c0018521012d002e00384e30d6a19040894007800200cc0218012800300047408007009a002c29b830080173a042718f67015207340008e9118fe0224003804d1e2a00cc18386d5037605740058a2b001e1c642868117191a1562009c01b001f35cc1c58d8c800f19042d585a90b4a022432d84e3000e3d9c00740018002022432d84e30d6a3d9c2d285a90b561904089800f81de0db40fb815107321c62000c033000214a400d800f0029000672d801d0112007c1328001066200841b5811f0032044c01180e30026068a011c11304ca329c06f84c91e5a000a010c29d04ca0c0400e859f01760c3c01184e30041008e1a0810f1f02) (q (ReplayFast.packedGroup 3 0x5c294802a800b01040428011000a141c3738a0b0a4e278c71a87cf0dfa1f9440b876503663b544fb85850b3a001a002c0b10056148c00240078b7627fa002ce910075000e01580018002019c00286f10006000403380050de2149c4f28011000e17cc2f789d301ee27e2003c00b000e000403380050de2186429389e50022190c2c28201001227e42f1867301ee274c2948017001e1a4c2d080130746154c3ed87c90089004e28c80b9086a04dc075813f09ca0292007c5191f7e0284089806d0869002600080670c32002c3218585000a1bc429389e50b4e280429480170012033a005c0070002019c00286f10a4e) (ReplayFast.packedGroup 0 0x61bcc0004003801a000a000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23145 : (runProg 6 (evenMask 217) (s23145,get4 s23145 0) p23145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h92 h96 h106 h111 h112 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23145 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z6746,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z180 1),Z4124,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1212,Z5695,Z1212,Z1212⟩,⟨Z2079,(R Z7071 u92 92),Z2079,Z2079⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1481,Z6062,Z1481,Z1481⟩,⟨Z2348,(R Z7412 u92 92),Z2348,Z2348⟩,Z3341⟩,⟨⟨Z660,(R (R Z4904 u15 15) u79 79),Z660,Z660⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6378,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2661,Z7673,Z2661,Z2661⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,Z5114,Z1090,Z1090⟩,⟨Z1954,Z6785,Z1954,Z1954⟩,(R u117 Z2844 117)⟩,⟨⟨Z250,Z4246,Z250,Z250⟩,⟨(R u121 Z1274 121),Z5808,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2173 106),(R Z7126 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u106 Z476 106),(R Z4767 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1509,Z6142,Z1509,Z1509⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7457,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3390⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4933 u15 15) u79 79),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1706,Z6462,Z1706,Z1706⟩,⟨Z2698,Z7744,Z2698,Z2698⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4039 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,Z5312,Z1125,Z1125⟩,⟨(R Z1998 u47 47),(R Z6830 u92 92),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2904⟩,⟨⟨(R Z328 u79 79),Z4546,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1339 u122 122),Z5865,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2223,Z7255,Z2223,Z2223⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z551 4),(R Z4846 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1551 u78 78),Z6226,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7568,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3471⟩,⟨⟨Z914,(R (R Z4973 u15 15) u79 79),Z914,Z914⟩,⟨Z1789,Z6542,Z1789,Z1789⟩,(R u53 Z2729 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4086 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z5507,Z1172,Z1172⟩,⟨(R Z2052 u48 48),Z6959,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z361 68),Z4696,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1395 32),Z5990,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7349 u92 92),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R u111 Z3257 111)⟩,⟨⟨Z599,(R Z4881 u78 78),Z599,Z599⟩,⟨Z1597,Z6302,Z1597,Z1597⟩,⟨(R Z2608 u122 122),(R Z7634 u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3534⟩,⟨⟨Z970,(R (R Z5011 u15 15) u79 79),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6654,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2757 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z5052 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6764,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z207 65),Z4174,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,Z5704,Z1224,Z1224⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7078,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,Z6082,Z1496,Z1496⟩,⟨Z2368,Z7428,Z2368,Z2368⟩,Z3355⟩,⟨⟨Z664,(R (R Z4915 u15 15) u79 79),Z664,Z664⟩,⟨(R u32 Z1623 32),Z6410,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2668,(R Z7691 u92 92),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5171,Z1098,Z1098⟩,⟨Z1965,Z6794,Z1965,Z1965⟩,Z2859⟩,⟨⟨(R Z275 u78 78),Z4310,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,Z5834,Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u122 122),Z7159,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3076⟩,⟨⟨(R Z514 u15 15),(R Z4780 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1513 32),Z6162,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7475,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3417⟩,⟨⟨(R u65 Z843 65),(R (R Z4937 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6478,Z1735,Z1735⟩,⟨Z2709,Z7799,Z2709,Z2709⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5326,Z1129,Z1129⟩,⟨(R u111 Z2008 111),Z6844,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R Z2909 u128 128)⟩,⟨⟨(R Z333 u79 79),Z4642,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1349,Z5869,Z1349,Z1349⟩,⟨(R u111 Z2232 111),(R Z7296 u92 92),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u4 Z560 4),(R Z4853 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1555 32),Z6246,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7579 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨Z926,(R (R Z4977 u15 15) u79 79),Z926,Z926⟩,⟨Z1814,Z6562,Z1814,Z1814⟩,(R u117 Z2738 117),Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4098 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5585,Z1178,Z1178⟩,⟨(R Z2056 u48 48),Z6992,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z371 68),Z4704,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1407 32),Z6006,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2284 106),Z7358,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4892 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6318,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,(R Z7641 u92 92),Z2613,Z2613⟩,Z3543⟩,⟨⟨(R u4 Z980 4),(R (R Z5028 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6682,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2761 53),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z6770,Z1919,Z1919⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z214 65),Z4194,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1233 u96 96),Z5719,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2121 121),Z7108,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3029 121)⟩,⟨⟨Z436,(R (R (R Z4747 u15 15) u78 78) u79 79),Z436,Z436⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨(R u112 Z2377 112),(R Z7435 u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3373⟩,⟨⟨Z668,(R (R Z4920 u15 15) u79 79),Z668,Z668⟩,⟨(R u32 Z1627 32),Z6426,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2675,(R Z7699 u92 92),Z2675,Z2675⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨Z1970,(R Z6807 u92 92),Z1970,Z1970⟩,Z2878⟩,⟨⟨(R Z280 u78 78),Z4366,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1305,Z5855,Z1305,Z1305⟩,⟨(R (R u106 Z2188 106) u122 122),Z7178,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z522,(R Z4794 u78 78),Z522,Z522⟩,⟨Z1531,Z6186,Z1531,Z1531⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z7490 u92 92),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3424⟩,⟨⟨Z882,(R (R Z4951 u15 15) u79 79),Z882,Z882⟩,⟨(R u106 Z1749 106),(R Z6502 u92 92),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2715,Z3690⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4062 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5416,Z1146,Z1146⟩,⟨(R u111 Z2018 111),Z6863,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z340 4),Z4680,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,Z5958,Z1384,Z1384⟩,⟨(R (R Z2264 u42 42) u48 48),Z7303,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3204⟩,⟨⟨(R u4 Z566 4),(R Z4857 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1562 32),Z6262,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,Z7588,Z2576,Z2576⟩,Z3500⟩,⟨⟨Z941,(R (R Z4998 u15 15) u79 79),Z941,Z941⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,(R u117 Z2744 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4108 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5660,Z1182,Z1182⟩,⟨(R u112 Z2064 112),Z7053,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z378 68),Z4718,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1469,Z6030,Z1469,Z1469⟩,⟨(R Z2316 u47 47),Z7379,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R Z650 u78 78),(R Z4896 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1611 32),Z6334,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z7647,Z2639,Z2639⟩,Z3575⟩,⟨⟨(R u4 Z987 4),(R (R Z5034 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6725,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2781 117),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z5074,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6781,Z1939,Z1939⟩,(R u117 Z2834 117)⟩,⟨⟨Z228,Z4230,Z228,Z228⟩,⟨(R u57 Z1248 57),Z5751,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2164 106),(R Z7118 u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z464 u42 42),(R Z4752 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1504 32),(R Z6126 u92 92),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7447,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3382⟩,⟨⟨Z672,(R (R Z4926 u15 15) u79 79),Z672,Z672⟩,⟨(R u65 Z1692 65),Z6453,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2692,(R Z7723 u92 92),Z2692,Z2692⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z5302,Z1118,Z1118⟩,⟨Z1974,Z6823,Z1974,Z1974⟩,Z2895⟩,⟨⟨(R Z303 u15 15),Z4502,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,Z5860,Z1331,Z1331⟩,⟨(R Z2215 u47 47),Z7228,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z543,(R Z4824 u78 78),Z543,Z543⟩,⟨(R (R Z1547 u78 78) u96 96),Z6206,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2491 112),Z7502,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3451⟩,⟨⟨Z895,(R (R Z4962 u15 15) u79 79),Z895,Z895⟩,⟨Z1765,(R Z6517 u92 92),Z1765,Z1765⟩,(R u53 Z2722 53),Z3696⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4074 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1161,Z5487,Z1161,Z1161⟩,⟨Z2033,Z6874,Z2033,Z2033⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1390 u92 92),Z5974,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7337,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z4874 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,Z6278,Z1571,Z1571⟩,⟨Z2598,Z7608,Z2598,Z2598⟩,Z3527⟩,⟨⟨Z966,(R (R Z5007 u15 15) u79 79),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6622,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2750 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4116 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),Z5684,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2071 112),Z7059,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2999⟩,⟨⟨(R u1 Z389 1),Z4730,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1474,Z6046,Z1474,Z1474⟩,⟨(R Z2321 u47 47),Z7393,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3323⟩,⟨⟨Z656,(R Z4900 u78 78),Z656,Z656⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6358 u92 92),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2649,Z7656,Z2649,Z2649⟩,Z3585⟩,⟨⟨(R u68 Z1002 68),(R (R Z5044 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6738,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2785 117),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R (R Z5049 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z6758,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2805⟩,⟨⟨(R u1 Z186 1),Z4130,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1215,Z5698,Z1215,Z1215⟩,⟨Z2083,Z7072,Z2083,Z2083⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨Z2356,(R Z7423 u92 92),Z2356,Z2356⟩,Z3351⟩,⟨⟨Z661,(R (R Z4909 u15 15) u79 79),Z661,Z661⟩,⟨(R u32 Z1620 32),Z6394,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2665,Z7674,Z2665,Z2665⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3974 u15 15) u78 78) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z5168,Z1093,Z1093⟩,⟨Z1959,Z6787,Z1959,Z1959⟩,(R u117 Z2845 117)⟩,⟨⟨Z251,Z4250,Z251,Z251⟩,⟨(R u121 Z1277 121),Z5811,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2175 106),Z7131,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u106 Z482 106),(R Z4773 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1510,Z6146,Z1510,Z1510⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7462,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3412⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4934 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1712,Z6466,Z1712,Z1712⟩,⟨Z2699,Z7759,Z2699,Z2699⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,Z5313,Z1126,Z1126⟩,⟨(R Z2003 u47 47),(R Z6832 u92 92),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R Z2906 u128 128)⟩,⟨⟨(R Z329 u79 79),Z4608,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,⟨Z2224,Z7261,Z2224,Z2224⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z554 4),(R Z4847 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6234,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7571,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨Z915,(R (R Z4974 u15 15) u79 79),Z915,Z915⟩,⟨Z1790,Z6546,Z1790,Z1790⟩,(R u53 Z2731 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4088 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,Z5508,Z1174,Z1174⟩,⟨Z2053,Z6967,Z2053,Z2053⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),Z4697,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1396,Z5994,Z1396,Z1396⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7355,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3259 u128 128)⟩,⟨⟨Z609,(R Z4882 u78 78),Z609,Z609⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6306 u92 92),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2609,(R Z7637 u92 92),Z2609,Z2609⟩,Z3536⟩,⟨⟨(R u4 Z973 4),(R (R Z5025 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6658,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2758 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5053 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6767,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z208 65),Z4178,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1229 u96 96),Z5705,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7080,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R (R Z2374 u42 42) u48 48),Z7430,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3357⟩,⟨⟨Z665,(R (R Z4917 u15 15) u79 79),Z665,Z665⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6414,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2670,(R Z7692 u92 92),Z2670,Z2670⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5189,Z1100,Z1100⟩,⟨Z1966,Z6796,Z1966,Z1966⟩,Z2871⟩,⟨⟨(R Z276 u78 78),Z4328,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1299,Z5835,Z1299,Z1299⟩,⟨(R (R u106 Z2185 106) u122 122),Z7161,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3086⟩,⟨⟨(R Z515 u15 15),(R Z4782 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1514 32),Z6170,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7477,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3418⟩,⟨⟨(R u65 Z849 65),(R (R Z4948 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z6486,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2710,Z7804,Z2710,Z2710⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4054 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5338,Z1134,Z1134⟩,⟨Z2010,Z6846,Z2010,Z2010⟩,(R Z2910 u128 128)⟩,⟨⟨Z334,Z4674,Z334,Z334⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,⟨(R u111 Z2233 111),Z7297,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u4 Z561 4),(R Z4854 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),(R Z6250 u92 92),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7580 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨Z935,(R (R Z4978 u15 15) u79 79),Z935,Z935⟩,⟨Z1815,Z6570,Z1815,Z1815⟩,(R u117 Z2740 117),Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4102 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z5586,Z1179,Z1179⟩,⟨(R u112 Z2058 112),Z7005,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u68 Z372 68),Z4706,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1418,Z6010,Z1418,Z1418⟩,⟨(R u112 Z2285 112),Z7360,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4893 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6322,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2623,Z7644,Z2623,Z2623⟩,Z3550⟩,⟨⟨(R u4 Z982 4),(R (R Z5030 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6694,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2762 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z5061,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1234 u96 96),Z5720,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z7112,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z440,(R (R (R Z4748 u15 15) u78 78) u79 79),Z440,Z440⟩,⟨(R u32 Z1501 32),Z6114,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 Z2379 106),(R Z7438 u92 92),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3375⟩,⟨⟨Z669,(R (R Z4922 u15 15) u79 79),Z669,Z669⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7701 u92 92),Z2677,Z2677⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4027 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,Z5233,Z1113,Z1113⟩,⟨Z1971,(R Z6818 u92 92),Z1971,Z1971⟩,(R u64 Z2879 64)⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨Z1310,Z5856,Z1310,Z1310⟩,⟨Z2189,Z7184,Z2189,Z2189⟩,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z535,(R Z4796 u78 78),Z535,Z535⟩,⟨Z1533,(R Z6190 u92 92),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7492,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3425⟩,⟨⟨Z885,(R (R Z4952 u15 15) u79 79),Z885,Z885⟩,⟨Z1750,(R Z6506 u92 92),Z1750,Z1750⟩,Z2716,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4064 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5417,Z1151,Z1151⟩,⟨(R u111 Z2021 111),Z6869,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z341 4),Z4681,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1387,Z5962,Z1387,Z1387⟩,⟨(R (R Z2265 u42 42) u48 48),Z7305,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z4858 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1564,Z6266,Z1564,Z1564⟩,⟨Z2581,Z7597,Z2581,Z2581⟩,Z3501⟩,⟨⟨Z948,(R (R Z4999 u15 15) u79 79),Z948,Z948⟩,⟨(R u4 Z1822 4),Z6606,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4110 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1184 32),Z5661,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2065 112),Z7056,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z379 68),Z4720,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1470,Z6034,Z1470,Z1470⟩,⟨(R Z2318 u47 47),Z7384,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z653,(R Z4897 u78 78),Z653,Z653⟩,⟨(R u32 Z1612 32),Z6342,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,Z7648,Z2645,Z2645⟩,Z3577⟩,⟨⟨(R u4 Z989 4),(R (R Z5035 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6732,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2782 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5086,Z1076,Z1076⟩,⟨Z1942,(R Z6782 u92 92),Z1942,Z1942⟩,(R u117 Z2835 117)⟩,⟨⟨Z242,Z4234,Z242,Z242⟩,⟨(R u121 Z1265 121),Z5752,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2166 106),(R Z7122 u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z466 u42 42),(R Z4754 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1505,Z6130,Z1505,Z1505⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7449,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3384⟩,⟨⟨Z676,(R (R Z4928 u15 15) u79 79),Z676,Z676⟩,⟨(R u65 Z1698 65),Z6454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z7733,Z2693,Z2693⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4034 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨Z1976,Z6825,Z1976,Z1976⟩,Z2897⟩,⟨⟨Z304,Z4506,Z304,Z304⟩,⟨(R (R Z1336 u92 92) u122 122),Z5861,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2219,Z7232,Z2219,Z2219⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z544 u79 79),(R Z4825 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1548 u96 96),Z6210,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2493 112),(R Z7512 u92 92),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3456⟩,⟨⟨Z901,(R (R Z4963 u15 15) u79 79),Z901,Z901⟩,⟨Z1782,(R Z6518 u92 92),Z1782,Z1782⟩,(R u53 Z2723 53),Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4076 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,Z5494,Z1163,Z1163⟩,⟨Z2036,Z6879,Z2036,Z2036⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z351 4),Z4690,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1391 u92 92),Z5978,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u106 Z2270 106),Z7339,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z587 68),(R Z4875 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1590,Z6286,Z1590,Z1590⟩,⟨Z2599,Z7612,Z2599,Z2599⟩,Z3528⟩,⟨⟨Z967,(R (R Z5008 u15 15) u79 79),Z967,Z967⟩,⟨(R u4 Z1831 4),Z6634,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2751 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4118 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),Z5686,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2072,Z7062,Z2072,Z2072⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z392 1),Z4732,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,Z6050,Z1475,Z1475⟩,⟨(R u111 Z2325 111),Z7401,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3327⟩,⟨⟨Z657,(R Z4901 u78 78),Z657,Z657⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6362,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2658,Z7661,Z2658,Z2658⟩,Z3586⟩,⟨⟨(R u68 Z1006 68),(R (R Z5045 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6739,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2786 117),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2806⟩,⟨⟨(R u65 Z202 65),Z4142,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1218,Z5699,Z1218,Z1218⟩,⟨(R u57 Z2095 57),Z7073,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨Z2357,Z7424,Z2357,Z2357⟩,Z3352⟩,⟨⟨Z662,(R (R Z4910 u15 15) u79 79),Z662,Z662⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6402,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2666,Z7683,Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5169,Z1095,Z1095⟩,⟨Z1961,Z6789,Z1961,Z1961⟩,(R u117 Z2847 117)⟩,⟨⟨Z253,Z4252,Z253,Z253⟩,⟨(R u121 Z1279 121),Z5812,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2177 106),Z7133,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z487 u78 78),(R Z4778 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1511 32),Z6150,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7464,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R (R Z4935 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z6470,Z1724,Z1724⟩,⟨Z2703,Z7761,Z2703,Z2703⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,Z5324,Z1127,Z1127⟩,⟨(R u111 Z2005 111),(R Z6835 u92 92),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R Z2907 u128 128)⟩,⟨⟨Z330,Z4614,Z330,Z330⟩,⟨Z1346,Z5867,Z1346,Z1346⟩,⟨(R u111 Z2226 111),Z7279,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z555 4),(R Z4848 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z6238,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3475⟩,⟨⟨Z916,(R (R Z4975 u15 15) u79 79),Z916,Z916⟩,⟨Z1796,Z6550,Z1796,Z1796⟩,(R u53 Z2736 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4090 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5565,Z1176,Z1176⟩,⟨(R Z2054 u48 48),Z6972,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),Z4699,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1398,Z5998,Z1398,Z1398⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7356,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R u64 Z3266 64)⟩,⟨⟨Z644,(R Z4890 u78 78),Z644,Z644⟩,⟨(R Z1601 u96 96),Z6310,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2610 u122 122),(R Z7638 u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3538⟩,⟨⟨(R u4 Z976 4),(R (R Z5026 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6666,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2759 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R Z5054 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z6768 u92 92),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1230 u96 96),Z5706,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7095,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7432,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3359⟩,⟨⟨Z666,(R (R Z4918 u15 15) u79 79),Z666,Z666⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6418,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2671,(R Z7693 u92 92),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4005 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,Z5190,Z1102,Z1102⟩,⟨Z1968,Z6802,Z1968,Z1968⟩,(R u64 Z2876 64)⟩,⟨⟨Z277,Z4346,Z277,Z277⟩,⟨Z1300,Z5836,Z1300,Z1300⟩,⟨(R (R u106 Z2186 106) u122 122),Z7165,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z517,(R Z4783 u78 78),Z517,Z517⟩,⟨(R u32 Z1515 32),Z6174,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z7479,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3420⟩,⟨⟨(R u65 Z851 65),(R (R Z4949 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),(R Z6494 u92 92),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2713,Z7833,Z2713,Z2713⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4056 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,Z5368,Z1135,Z1135⟩,⟨(R u111 Z2012 111),Z6852,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z335 4),Z4676,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1363,Z5872,Z1363,Z1363⟩,⟨Z2239,Z7298,Z2239,Z2239⟩,(R u64 Z3174 64)⟩,⟨⟨(R u4 Z563 4),(R Z4855 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1558 32),Z6254,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7584 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨Z938,(R (R Z4991 u15 15) u79 79),Z938,Z938⟩,⟨Z1816,Z6578,Z1816,Z1816⟩,(R u117 Z2741 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4104 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5655,Z1180,Z1180⟩,⟨Z2059,Z7012,Z2059,Z2059⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z373 68),Z4714,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,Z6014,Z1447,Z1447⟩,⟨(R u112 Z2287 112),Z7366,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4894 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1607 32),Z6326,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2634,Z7645,Z2634,Z2634⟩,Z3566⟩,⟨⟨(R u4 Z984 4),(R (R Z5032 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6716,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2763 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z5062,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6775,Z1935,Z1935⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z219 65),Z4206,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),Z5722,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z7114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z461,(R (R (R Z4749 u15 15) u78 78) u79 79),Z461,Z461⟩,⟨(R u32 Z1502 32),Z6118,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 Z2380 106),(R Z7440 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3376⟩,⟨⟨Z670,(R (R Z4923 u15 15) u79 79),Z670,Z670⟩,⟨Z1680,Z6442,Z1680,Z1680⟩,⟨Z2680,(R Z7714 u92 92),Z2680,Z2680⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1972,Z6819,Z1972,Z1972⟩,Z2891⟩,⟨⟨Z291,Z4418,Z291,Z291⟩,⟨Z1320,Z5858,Z1320,Z1320⟩,⟨Z2198,Z7198,Z2198,Z2198⟩,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z540 u79 79),(R Z4798 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1535,Z6194,Z1535,Z1535⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7497,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3427⟩,⟨⟨Z888,(R (R Z4955 u15 15) u79 79),Z888,Z888⟩,⟨(R u106 Z1755 106),(R Z6510 u92 92),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2717,Z3692⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4066 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1158,Z5429,Z1158,Z1158⟩,⟨Z2026,Z6870,Z2026,Z2026⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z345 4),Z4682,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1388 u92 92),Z5966,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2266 u42 42),(R Z7321 u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z4871 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,Z6270,Z1566,Z1566⟩,⟨Z2582,Z7598,Z2582,Z2582⟩,Z3503⟩,⟨⟨Z961,(R (R Z5000 u15 15) u79 79),Z961,Z961⟩,⟨(R u4 Z1825 4),Z6610,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3749⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4112 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,Z5676,Z1186,Z1186⟩,⟨Z2068,(R Z7057 u92 92),Z2068,Z2068⟩,(R u57 Z2953 57)⟩,⟨⟨Z384,Z4722,Z384,Z384⟩,⟨Z1471,Z6038,Z1471,Z1471⟩,⟨(R Z2319 u47 47),Z7386,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z654,(R Z4898 u78 78),Z654,Z654⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6350,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2647,Z7650,Z2647,Z2647⟩,Z3579⟩,⟨⟨(R u4 Z990 4),(R (R Z5042 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6733,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2783 117),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5087,Z1082,Z1082⟩,⟨Z1945,Z6783,Z1945,Z1945⟩,(R u117 Z2836 117)⟩,⟨⟨Z248,Z4238,Z248,Z248⟩,⟨(R u121 Z1268 121),Z5792,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2167 106),(R Z7123 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z3041 121)⟩,⟨⟨Z469,(R Z4756 u78 78),Z469,Z469⟩,⟨Z1507,Z6134,Z1507,Z1507⟩,⟨(R u106 Z2391 106),Z7451,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3385⟩,⟨⟨Z677,(R (R Z4929 u15 15) u79 79),Z677,Z677⟩,⟨(R u65 Z1700 65),Z6456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z7735,Z2694,Z2694⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4035 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,Z5309,Z1123,Z1123⟩,⟨Z1977,Z6827,Z1977,Z1977⟩,Z2898⟩,⟨⟨(R Z306 u15 15),Z4510,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5862,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u111 Z2220 111),(R Z7244 u92 92),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z545 u79 79),(R Z4838 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6214,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),(R Z7515 u92 92),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3469⟩,⟨⟨Z911,(R (R Z4964 u15 15) u79 79),Z911,Z911⟩,⟨Z1787,(R Z6526 u92 92),Z1787,Z1787⟩,(R u53 Z2724 53),Z3721⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4078 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1165,Z5505,Z1165,Z1165⟩,⟨Z2040,Z6922,Z2040,Z2040⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z352 4),Z4692,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1392 u92 92),Z5982,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2271 106),Z7341,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u68 Z590 68),(R Z4879 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1592,Z6294,Z1592,Z1592⟩,⟨Z2602,Z7623,Z2602,Z2602⟩,Z3530⟩,⟨⟨Z968,(R (R Z5009 u15 15) u79 79),Z968,Z968⟩,⟨(R u4 Z1833 4),Z6638,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2752 117),Z3778⟩⟩,⟨⟨⟨Z175,(R (R Z4120 u15 15) u79 79),Z175,Z175⟩,⟨Z1205,Z5693,Z1205,Z1205⟩,⟨(R u112 Z2073 112),Z7064,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,Z6054,Z1476,Z1476⟩,⟨(R u111 Z2336 111),Z7407,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3337⟩,⟨⟨Z658,(R Z4902 u78 78),Z658,Z658⟩,⟨(R u32 Z1617 32),Z6366,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2659,Z7663,Z2659,Z2659⟩,Z3589⟩,⟨⟨(R u68 Z1008 68),(R (R Z5046 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),Z6742,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2787 117),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R Z5051 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z6760,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1221,Z5703,Z1221,Z1221⟩,⟨(R u57 Z2097 57),Z7076,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨Z2358,Z7425,Z2358,Z2358⟩,Z3353⟩,⟨⟨Z663,(R (R Z4912 u15 15) u79 79),Z663,Z663⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z6406 u92 92),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2667,(R Z7688 u92 92),Z2667,Z2667⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1097,Z5170,Z1097,Z1097⟩,⟨Z1963,Z6791,Z1963,Z1963⟩,(R u117 Z2848 117)⟩,⟨⟨Z254,Z4306,Z254,Z254⟩,⟨(R u121 Z1280 121),Z5833,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2180 106),Z7141,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3072⟩,⟨⟨Z493,(R Z4779 u78 78),Z493,Z493⟩,⟨(R u32 Z1512 32),Z6154,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7470,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3415⟩,⟨⟨(R u65 Z840 65),(R (R Z4936 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z6474,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2704,Z7764,Z2704,Z2704⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4050 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,Z5325,Z1128,Z1128⟩,⟨Z2007,Z6839,Z2007,Z2007⟩,Z2908⟩,⟨⟨(R Z332 u79 79),Z4638,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1347,Z5868,Z1347,Z1347⟩,⟨(R u111 Z2228 111),Z7295,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3158⟩,⟨⟨(R u4 Z557 4),(R Z4851 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1554 32),Z6242,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7576,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨Z917,(R (R Z4976 u15 15) u79 79),Z917,Z917⟩,⟨Z1813,Z6554,Z1813,Z1813⟩,(R u117 Z2737 117),Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4092 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z5583,Z1177,Z1177⟩,⟨(R Z2055 u48 48),Z6978,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z367 68),Z4702,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1401 32),Z6002,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2282 106),Z7357,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z645,(R Z4891 u78 78),Z645,Z645⟩,⟨(R (R Z1602 u79 79) u96 96),Z6314,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2611 u122 122),(R Z7639 u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3540⟩,⟨⟨(R u4 Z978 4),(R (R Z5027 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6674,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2760 53),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6769,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z213 65),Z4186,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1232 u96 96),Z5707,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7096 u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1499,Z6106,Z1499,Z1499⟩,⟨(R u112 Z2376 112),(R Z7434 u92 92),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3372⟩,⟨⟨Z667,(R (R Z4919 u15 15) u79 79),Z667,Z667⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6422,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2673,(R Z7695 u92 92),Z2673,Z2673⟩,Z3625⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z5191,Z1105,Z1105⟩,⟨Z1969,Z6806,Z1969,Z1969⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z279 u78 78),Z4362,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1302,Z5837,Z1302,Z1302⟩,⟨(R (R u106 Z2187 106) u122 122),Z7168,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z518 u15 15),(R Z4784 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1516 32),Z6182,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z7484,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3422⟩,⟨⟨Z877,(R (R Z4950 u15 15) u79 79),Z877,Z877⟩,⟨Z1744,(R Z6498 u92 92),Z1744,Z1744⟩,⟨Z2714,Z7838,Z2714,Z2714⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4058 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,Z5415,Z1137,Z1137⟩,⟨(R u111 Z2014 111),Z6859,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z339 4),Z4678,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1379,Z5954,Z1379,Z1379⟩,⟨Z2242,Z7301,Z2242,Z2242⟩,Z3183⟩,⟨⟨(R u4 Z564 4),(R Z4856 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1560 32),Z6258,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2560,(R Z7586 u92 92),Z2560,Z2560⟩,Z3498⟩,⟨⟨Z940,(R (R Z4994 u15 15) u79 79),Z940,Z940⟩,⟨Z1817,Z6594,Z1817,Z1817⟩,(R u117 Z2742 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4106 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5659,Z1181,Z1181⟩,⟨Z2062,Z7027,Z2062,Z2062⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z377 68),Z4716,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1450,Z6022,Z1450,Z1450⟩,⟨Z2295,Z7368,Z2295,Z2295⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4895 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1609 32),Z6330,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2635,Z7646,Z2635,Z2635⟩,Z3568⟩,⟨⟨(R u4 Z986 4),(R (R Z5033 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z6720 u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2780 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z5072,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6777,Z1937,Z1937⟩,(R u117 Z2833 117)⟩,⟨⟨Z225,Z4222,Z225,Z225⟩,⟨(R u57 Z1242 57),Z5730,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z7116,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u32 Z1503 32),Z6122,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2382,Z7445,Z2382,Z2382⟩,Z3380⟩,⟨⟨Z671,(R (R Z4925 u15 15) u79 79),Z671,Z671⟩,⟨(R u65 Z1689 65),(R Z6450 u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,(R Z7719 u92 92),Z2690,Z2690⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4031 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,Z5290,Z1116,Z1116⟩,⟨Z1973,Z6821,Z1973,Z1973⟩,Z2892⟩,⟨⟨(R Z302 u15 15),Z4490,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1322,Z5859,Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z7223,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),(R Z4812 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1544,Z6202,Z1544,Z1544⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7501 u92 92),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3430⟩,⟨⟨Z890,(R (R Z4958 u15 15) u79 79),Z890,Z890⟩,⟨Z1761,(R Z6514 u92 92),Z1761,Z1761⟩,Z2718,Z3694⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4068 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1160,Z5430,Z1160,Z1160⟩,⟨Z2030,Z6872,Z2030,Z2030⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z346 4),Z4683,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1389 u92 92),Z5970,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7333,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z4872 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,Z6274,Z1568,Z1568⟩,⟨Z2585,Z7601,Z2585,Z2585⟩,Z3505⟩,⟨⟨Z964,(R (R Z5001 u15 15) u79 79),Z964,Z964⟩,⟨(R u4 Z1827 4),Z6614,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4114 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),Z5683,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2070 112),Z7058,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z387,Z4726,Z387,Z387⟩,⟨Z1472,Z6042,Z1472,Z1472⟩,⟨Z2320,Z7388,Z2320,Z2320⟩,Z3319⟩,⟨⟨Z655,(R Z4899 u78 78),Z655,Z655⟩,⟨(R u32 Z1614 32),Z6354,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2648,Z7654,Z2648,Z2648⟩,Z3581⟩,⟨⟨(R u68 Z999 68),(R (R Z5043 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z6737 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2784 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3898 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5113,Z1088,Z1088⟩,⟨Z1949,Z6784,Z1949,Z1949⟩,(R u117 Z2843 117)⟩,⟨⟨Z249,Z4242,Z249,Z249⟩,⟨(R u121 Z1271 121),Z5804,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),(R Z7124 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3052⟩,⟨⟨(R u106 Z470 106),(R Z4766 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1508,Z6138,Z1508,Z1508⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7455,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3386⟩,⟨⟨Z758,(R (R Z4932 u15 15) u79 79),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,Z7739,Z2697,Z2697⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,Z5311,Z1124,Z1124⟩,⟨Z1984,(R Z6829 u92 92),Z1984,Z1984⟩,Z2901⟩,⟨⟨Z317,Z4520,Z317,Z317⟩,⟨(R (R Z1338 u92 92) u122 122),Z5864,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u111 Z2222 111),Z7248,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z548 4),(R Z4845 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6218,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),(R Z7567 u92 92),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3470⟩,⟨⟨Z913,(R (R Z4965 u15 15) u79 79),Z913,Z913⟩,⟨Z1788,Z6538,Z1788,Z1788⟩,(R u53 Z2725 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4080 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,Z5506,Z1167,Z1167⟩,⟨(R Z2051 u48 48),Z6940,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z353 4),Z4694,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1393,(R Z5986 u92 92),Z1393,Z1393⟩,⟨(R u112 Z2274 112),(R Z7343 u92 92),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z595 u92 92),(R Z4880 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1594,Z6298,Z1594,Z1594⟩,⟨(R Z2607 u122 122),(R Z7633 u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3531⟩,⟨⟨Z969,(R (R Z5010 u15 15) u79 79),Z969,Z969⟩,⟨(R u4 Z1834 4),Z6646,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2754 53),Z3780⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1211,Z5694,Z1211,Z1211⟩,⟨(R u112 Z2076 112),Z7070,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1479,(R Z6058 u92 92),Z1479,Z1479⟩,⟨Z2346,Z7411,Z2346,Z2346⟩,Z3339⟩,⟨⟨Z659,(R Z4903 u78 78),Z659,Z659⟩,⟨(R u32 Z1618 32),Z6370,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2660,Z7667,Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u68 Z1012 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z6744,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2788 117),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23145 ok23145)
