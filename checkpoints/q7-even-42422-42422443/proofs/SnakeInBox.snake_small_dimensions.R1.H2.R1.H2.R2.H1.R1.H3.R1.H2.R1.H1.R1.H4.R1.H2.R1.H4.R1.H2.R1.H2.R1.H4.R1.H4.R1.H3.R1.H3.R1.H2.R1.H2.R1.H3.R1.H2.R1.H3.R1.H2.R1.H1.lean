import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260777) (lf 7674728324857902694426) (lf 90117)) (node (lf 12013838499) (lf 9298086841542593069086) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9298122895628379537484) (lf 15369543875) (lf 15369543875)) (node (lf 15638241481) (lf 828739303424589836) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646745) (lf 112159246352428) (lf 8560262115688654241824) (lf 1646745)) (node (lf 3959775267) (lf 981897974504865836) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 6936768483318561112078) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 139647037456438) (lf 8560136023695180660784) (lf 10805715085)) (node (lf 3959840787) (lf 9298122879135705120814) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 846766896543399972) (lf 1728659) (lf 1728659)) (node (lf 139105000063164) (lf 90166127788052) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14698111123) (lf 139646903238768) (lf 8560226103384309628990) (lf 14698111123)) (node (lf 33539064504365) (lf 927853678659469366) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523571231) (lf 140752723689542) (lf 8523571231) (lf 8523571231)) (node (lf 3375405) (lf 7674593214670058078230) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3252619) (lf 6494001599448057430048) (lf 1204359)) (node (lf 1026913085091496068) (lf 810743593928343596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 9298194954321929224270) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 972854491500707852) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 139646903238700) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1135032458745249836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027648652) (lf 140754333843470) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 8560136005003482988558) (lf 1859763) (lf 1859763))) (node (node (lf 945853788618670227) (lf 927853682350473292) (lf 7969930285327948841008) (lf 945853788618670227)) (node (lf 101716973740197) (lf 1026919677798301748) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 124805710577702) (lf 5839052823) (lf 5839052823)) (node (lf 3293443) (lf 936849882931986452) (lf 3293443) (lf 3293443))) (node (node (lf 12617777292) (lf 1144001175226777630) (lf 8560262136579375169606) (lf 12617777292)) (node (lf 8523341883) (lf 1135026961187029046) (lf 8523341883) (lf 8523341883)) (node (lf 1585317652275527712) (lf 720652908340871180) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3424567) (lf 1153022669743390742) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 86870478651422) (lf 7231952427191074488352) (lf 1351813)) (node (lf 1035920284480454790) (lf 963869282075574316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 9371981937213971415130) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 7231799294908138962958) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370651179753903570950) (lf 1135002771930857479) (lf 140748494962724) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 9371756733043346669614) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022405086409916438) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114783959) (lf 1153049057485979662) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 981897977524863054) (lf 8560145035292481929272) (lf 963853893275631750)) (node (lf 3825655861) (lf 8412634130898297126964) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 1022420481854636088) (lf 1777879) (lf 1777879)) (node (lf 3211535) (lf 140750776483860) (lf 3211535) (lf 3211535))) (node (node (lf 2080595983) (lf 8043591150937750011934) (lf 2080595983) (lf 2080595983)) (node (lf 139650796044462) (lf 9298077849736501100602) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132901) (lf 7674539165976971395084) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 8560226081394077073430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335897) (lf 1134993975837704197) (lf 8560145022098342395936) (lf 335897)) (node (lf 12416524455) (lf 918836583665713196) (lf 12416524455) (lf 12416524455)) (node (lf 5302214723) (lf 1022401787203895308) (lf 5302214723) (lf 5302214723)) (node (lf 8523735119) (lf 7969714093854136991758) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 1135006071070359604) (lf 1153035864956862502) (lf 7600842271574514024582)) (node (lf 62125695672361) (lf 837765195719196718) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 1022418281220735008) (lf 114912858316945) (lf 114912858316945)) (node (lf 1024123) (lf 747685501624123412) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 1135026961925505114) (lf 7674728343549600366652) (lf 14563877015)) (node (lf 105016045559979) (lf 1026919678603984948) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 936852083230507068) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326231) (lf 6051252714582900473878) (lf 3326231) (lf 3326231))) (node (node (lf 720663361889681550) (lf 7600896314765679738910) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1441185969377509408) (lf 8486484160886587736122) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805189808295) (lf 8560027917512914272268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244383) (lf 1153011674895384602) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3391851) (lf 8560262112390119358490) (lf 548871)) (node (lf 8338730055520019054755) (lf 9298122870339612098590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1144026463994773580) (lf 15369609413) (lf 15369609413)) (node (lf 893027) (lf 8560136003903971360780) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 119855827861548) (lf 1153049058693939232) (lf 1006739467)) (node (lf 11745452171) (lf 1135020364117164076) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 1022408384407977998) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7674638246268285353998) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 963872583899070522) (lf 855780692398161968) (lf 14027071633)) (node (lf 12550824099) (lf 1026916380069101614) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1022431475628900388) (lf 14698569923) (lf 14698569923)) (node (lf 141304358887615) (lf 972868784883023892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 783713199668428830) (lf 1153049060707205182) (lf 102815008776339)) (node (lf 8389107765) (lf 1026933971449659446) (lf 8389107765) (lf 8389107765)) (node (lf 8523472927) (lf 1130531063778312272) (lf 8523472927) (lf 8523472927)) (node (lf 3522861) (lf 7010555464011580047382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3375485) (lf 6789194540624220913696) (lf 1335435)) (node (lf 1368103) (lf 927837185984806956) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9372081009808703979598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 1153049057351761932) (lf 1958059) (lf 1958059))) (node (node (lf 9887652990688889487364) (lf 95666571755566) (lf 1153024869706203172) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 138546787516460) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 124806381305876) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 8560145012202737745934) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243022085866012676) (lf 963882479503720524) (lf 972874282710007856) (lf 1243022085866012676)) (node (lf 103366442524850) (lf 1144013269854765108) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441649815) (lf 846773493613166640) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 936852081955274772) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121435) (lf 7527055295275178770462) (lf 1153049061244076102) (lf 34636831121435)) (node (lf 4228243487) (lf 1144039658134208566) (lf 4228243487) (lf 4228243487)) (node (lf 811043) (lf 972854491231715340) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 1153024868766679062) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 837756396002066437) (lf 1153022670414479392) (lf 188423)) (node (lf 2751782949) (lf 1135006070465789996) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 9298194966416557129828) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 8559964868217642598414) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387275) (lf 837768495663366196) (lf 7674638259462424887334) (lf 96216999387275)) (node (lf 105015105904783) (lf 963865983540707374) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071970524325265550) (lf 1022431474689376278) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577798361) (lf 828744798566531092) (lf 16577798361) (lf 16577798361))) (node (node (lf 1677910037) (lf 113258758275150) (lf 1153029269094957112) (lf 1677910037)) (node (lf 3825639449) (lf 8486430114392524308532) (lf 3825639449) (lf 3825639449)) (node (lf 1777817) (lf 1130517868027969592) (lf 1777817) (lf 1777817)) (node (lf 3326223) (lf 140751447654420) (lf 3326223) (lf 3326223))) (node (node (lf 4228112399) (lf 9371756724247253647390) (lf 4228112399) (lf 4228112399)) (node (lf 4228358193) (lf 8412643141396086767674) (lf 4228358193) (lf 4228358193)) (node (lf 1062977070778040484) (lf 6789122472035066576908) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162439) (lf 1044917583902113814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 1144001175697211422) (lf 8560172043696106668064) (lf 1187975)) (node (lf 15637749925) (lf 1035930175722176556) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1022413881831981068) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 6493992582353198022670) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 1144013269854748679) (lf 6936804530807277813808) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 7896125293534955274286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912791199888) (lf 1130507970812559392) (lf 114912791199888) (lf 114912791199888)) (node (lf 2072827) (lf 855771894291628052) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 1135032459349426276) (lf 7969930291925018607676) (lf 1269787)) (node (lf 103916399583387) (lf 9371981916323250487348) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040475) (lf 124807186972732) (lf 1040475) (lf 1040475)) (node (lf 3277083) (lf 7010483406417541988374) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 8486340030305348829214) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9298185936127558189114) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8560036924712169029644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 7674638252865355120666) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 6789140497428692369440) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9371927861033094037534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 963883577471844430) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1153025967607234572) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 125353386082348) (lf 6936768495413189017636) (lf 1812062219)) (node (lf 33538393350181) (lf 117655261069356) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1022420479036063758) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 1153018271159943182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1035930177802911802) (lf 882802290162434096) (lf 1543675923)) (node (lf 33538930286629) (lf 1135002771931398190) (lf 33538930286629) (lf 33538930286629)) (node (lf 1769682) (lf 140754334023716) (lf 1769682) (lf 1769682)) (node (lf 1153061709118554302) (lf 882802288551657492) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797005) (lf 918821190502809630) (lf 1153035866970128452) (lf 10805797005)) (node (lf 139100906021045) (lf 981902372551442486) (lf 139100906021045) (lf 139100906021045)) (node (lf 761889) (lf 140753059471464) (lf 761889) (lf 761889)) (node (lf 3457327) (lf 792716003963699222) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3473789) (lf 7305703374689027883040) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1035923578652311596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9298194958719975735382) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 792711602964168718) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 927837189810274350) (lf 1153029267752779812) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 6862999539014284247086) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 124807857881108) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800631) (lf 7969930266636251168782) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1135019264605519877) (lf 140749300269104) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 8043618184630142189620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068102) (lf 936845486160740400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293449) (lf 1044939574134423572) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 8412499010814847860766) (lf 1044949469739319376) (lf 2214846487)) (node (lf 69823216705591) (lf 139646433361974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 6493929530858903093260) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 1153025968278323222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 963857190736281630) (lf 846764697050382368) (lf 1237127)) (node (lf 3288670245) (lf 113254932594732) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1135033558256975974) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6789095451536813932558) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 918833289090400308) (lf 8560118003799113007142) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 95665028251694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 846761398985261082) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248886969) (lf 1044917583901540372) (lf 17248886969) (lf 17248886969))) (node (node (lf 2214797333) (lf 981902375437156438) (lf 8560226100085774745656) (lf 2214797333)) (node (lf 101716906541208) (lf 8043744285419708792884) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584816600607743361050) (lf 1130531062167699512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277077) (lf 127550328897556) (lf 3277077) (lf 3277077))) (node (node (lf 88521357582479) (lf 963857187447685150) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228259873) (lf 9371873833230728282170) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 7674566187574735667212) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 6789122479731647971354) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 98964972404780) (lf 891800693324169248) (lf 1187973)) (node (lf 8560118009301034123428) (lf 927853678659469356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 1022425976460066828) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 8560027918612425900046) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 119855827861558) (lf 828759094633889840) (lf 5435957261)) (node (lf 11879694480) (lf 7896134300734210031662) (lf 11879694480) (lf 11879694480)) (node (lf 6107619411) (lf 1022435873407041568) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 87967104499732) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148690) (lf 126452763590758) (lf 972880879779774524) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 918836583665713206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 712735) (lf 140754334220348) (lf 712735) (lf 712735)) (node (lf 3260709) (lf 7969714098252183502870) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 7600977379558972555294) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 7674638245168773726220) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359079) (lf 1153018271965249562) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 7674584212968361459744) (lf 1204357)) (node (lf 99517145063587) (lf 9371981904228622581790) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848774) (lf 9298140911126400680014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 7969930265536739541004) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 7516553223) (lf 8560081973902582349860) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 119854284357676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936861435992506508) (lf 1022431474152505358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 8560117990604973473806) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 1135009369739460666) (lf 7969885249331675054128) (lf 12013723795)) (node (lf 64324987297813) (lf 918833285130797108) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1022420480646676518) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 96763197653012) (lf 3162371) (lf 3162371))) (node (node (lf 10738679948) (lf 1026907583170314270) (lf 7969930297422576746566) (lf 10738679948)) (node (lf 1564735) (lf 1144031961552699446) (lf 1564735) (lf 1564735)) (node (lf 6241853521) (lf 7674485122781442850828) (lf 6241853521) (lf 6241853521)) (node (lf 3424565) (lf 7231952421693516349462) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3408255) (lf 8560081971703559094304) (lf 172037)) (node (lf 127005338443943) (lf 98959670804524) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 9298185953719744233562) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 140747017977870) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 95666438012974) (lf 936838888621211684) (lf 918813498284261508)) (node (lf 97318524510375) (lf 8043591159733843034158) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 127558583386132) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089207) (lf 972855591012335630) (lf 2089207) (lf 2089207))) (node (node (lf 118208171548823) (lf 1144026464464650316) (lf 7674692312553558081592) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 9371783757939645825076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270018969750) (lf 1044959919931719728) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244301) (lf 140750642249748) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 810734797969588254) (lf 140751984623704) (lf 17044242358287)) (node (lf 140200551866543) (lf 8043699252721969889338) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 8559964867118130970636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 8560181045397803286550) (lf 3473729) (lf 3473729)))) (node (node (node (lf 204805) (lf 86868935032837) (lf 7305766425083811184672) (lf 204805)) (node (lf 7046832169) (lf 126450682740780) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 138001326563388) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 6789122473134578204686) (lf 7584210991) (lf 7584210991))) (node (node (lf 6420178585566483398790) (lf 981883683873701940) (lf 8560145025396877279270) (lf 6420178585566483398790)) (node (lf 1450033) (lf 7896044228741662457902) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 140754333941786) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753999036600) (lf 936833390257324052) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 5972959257) (lf 1144031962157006934) (lf 140749837140024) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 8486484157588052852788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 1022421581634715708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 6493947550754970746902) (lf 3211543) (lf 3211543))) (node (node (lf 105014032031895) (lf 86868935229470) (lf 105014032031895) (lf 105014032031895)) (node (lf 3825606689) (lf 963872582355566650) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563297027211302) (lf 1153009474932572172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 8560009910810986151962) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 3624239111) (lf 936836689597956128) (lf 1253521)) (node (lf 3959791659) (lf 112157702848556) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 6936723447322287325198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 138546787041285) (lf 7231970450385677025328) (lf 9731956877)) (node (lf 3691421747) (lf 927837188266770478) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 140752723378208) (lf 6107586579) (lf 6107586579)) (node (lf 114852565098911132447113276) (lf 828752495148040212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671579275) (lf 1144040758115811430) (lf 140750105575484) (lf 10671579275)) (node (lf 1548349) (lf 1026922976333217846) (lf 1548349) (lf 1548349)) (node (lf 6107619407) (lf 140752723673156) (lf 6107619407) (lf 6107619407)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 9371864810638310735902) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 7896134317226884448332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960348811304) (lf 1153018271025725452) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539303) (lf 7674692296060883664922) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 936833391063072794) (lf 90119)) (node (lf 11476983971) (lf 9371873817837565493278) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 9371909871923351961676) (lf 13758963909) (lf 13758963909)) (node (lf 15638241449) (lf 8560117989505461846028) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646761) (lf 113258623778860) (lf 1153040262600785952) (lf 1646761)) (node (lf 3959775243) (lf 1026933971449659436) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 1022401787338113038) (lf 51132727140365) (lf 51132727140365)) (node (lf 958563) (lf 7010555459613533536270) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 918836587491065914) (lf 1153024870511509552) (lf 11879456909)) (node (lf 12550840499) (lf 981880383795314734) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 2089087) (lf 1044925280483049492) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 139647037456496) (lf 1153035866567475262) (lf 12550627467)) (node (lf 68723570860085) (lf 963882476215304246) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523538511) (lf 1022435876628267088) (lf 8523538511) (lf 8523538511)) (node (lf 3391789) (lf 8560036930209727168534) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7010510433512864399392) (lf 1335431)) (node (lf 8412526037914533249156) (lf 95661135872044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 9371981930616901648462) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 8560262104693537964044) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 139647037456428) (lf 7674692301558441803812) (lf 13624369291)) (node (lf 1433647) (lf 1144039658134208556) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 124805307432980) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1153024868229808142) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 927853678659469319) (lf 936845485690978352) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 1035926877187260468) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 140752723427366) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 101161244229652) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 6641611579735509680158) (lf 1153040265150922822) (lf 1302559)) (node (lf 4228309039) (lf 1144034160575987766) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 792710503452540940) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 7674692293861860409366) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 810734803271188510) (lf 7674674284960909033504) (lf 1613957)) (node (lf 1035923583082487942) (lf 981883680853491756) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 1135026961187209306) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 7305586271203111387150) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 1153049058962374692) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 837765192095285294) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 846759199962005526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577781975) (lf 693636807732150292) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 1026933973664432206) (lf 1153025970560024632) (lf 963857191877664902)) (node (lf 3825655849) (lf 918833287546896436) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 1022421581366280248) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 972891874627551252) (lf 3244303) (lf 3244303))) (node (node (lf 34636696838159) (lf 8412526032412612132894) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044446) (lf 9371864826031473524794) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108474179749) (lf 8559982881516640485388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 1153035863883120662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 1134993976442454046) (lf 1153025968949411872) (lf 598041)) (node (lf 15637749927) (lf 963872580610506796) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 720654011879129102) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 1135006071204577332) (lf 8560262118987189125158) (lf 1187857)) (node (lf 7583703085) (lf 9297996778346138517550) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199944) (lf 846764697520144416) (lf 114912791199944) (lf 114912791199944)) (node (lf 1040507) (lf 792721498568917012) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 1144034161046044762) (lf 7674737350748855124028) (lf 12416458905)) (node (lf 105016045559963) (lf 9298185932829023305780) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369933) (lf 1022431477239513148) (lf 8389369933) (lf 8389369933)) (node (lf 3162395) (lf 6125039690877872898070) (lf 3162395) (lf 3162395))) (node (node (lf 855771900802187414) (lf 7896044219945569435678) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1597507) (lf 981886980865081402) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1153011673955860492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8560036932408750424090) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 1153049058291286042) (lf 155659)) (node (lf 1351717) (lf 9371909846634584522782) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007725) (lf 1153024868095590412) (lf 1007725) (lf 1007725))) (node (node (lf 1812045835) (lf 125351036813317) (lf 6789149506826970382372) (lf 1812045835)) (node (lf 12550758563) (lf 1144027563506122796) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1022413881966198798) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7969786151448175050766) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 981886982408585274) (lf 1153025970023153712) (lf 14027202705)) (node (lf 12550824083) (lf 9298185929530488422446) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 124805576359972) (lf 14698569875) (lf 14698569875)) (node (lf 1153061709118619886) (lf 1044926379994693652) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 102815008776331) (lf 810734797835304990) (lf 8560181070686570725444) (lf 102815008776331)) (node (lf 8389107757) (lf 1035941170838618166) (lf 8389107757) (lf 8389107757)) (node (lf 12913288354633530064926) (lf 140754334384208) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3359023) (lf 7231916392896497319958) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3391869) (lf 6936768493214165762080) (lf 1597579)) (node (lf 30239724216359) (lf 963865983540641836) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 981902374027870294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 675618010907705358) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 837765197128482862) (lf 7674701308757696561188) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 139646433361964) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 124806918242324) (lf 5436465167) (lf 5436465167)) (node (lf 7852564533) (lf 1153025967741452302) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243022086067363844) (lf 981896878013235276) (lf 8560262124484747264048) (lf 1243022086067363844)) (node (lf 101167217918116) (lf 7527109350565335220276) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415255) (lf 1022420481317765168) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 1044938474622779412) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 7600842271570151194654) (lf 972891874896052304) (lf 2214846491)) (node (lf 8523341871) (lf 1135033558256894006) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1044912086343385100) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 7674701301061115166742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 837756396002066439) (lf 7010609512704666730528) (lf 319495)) (node (lf 3288670247) (lf 1144013269854748716) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 9371981942711529554020) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938927759) (lf 837768495797583924) (lf 8560081975002093977638) (lf 96217938927759)) (node (lf 105015105872015) (lf 981880382318624814) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 124804636835862) (lf 1712209) (lf 1712209)) (node (lf 16577798329) (lf 936831191234035732) (lf 16577798329) (lf 16577798329))) (node (node (lf 2214797335) (lf 1135020364721520718) (lf 7674737348549831868472) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 927840486801653812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022435875017654328) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 118753430536212) (lf 3178773) (lf 3178773))) (node (node (lf 88521357615255) (lf 837756396002263070) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228358177) (lf 8486430117691059191866) (lf 4228358177) (lf 4228358177)) (node (lf 8707908163813707907236) (lf 7010483400919983849484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211591) (lf 140747555438614) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 1144001175831429150) (lf 1153029267484344352) (lf 1253511)) (node (lf 12416589993) (lf 102262098051116) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1022418279878557708) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 6789140487533087719438) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 1144013270459334708) (lf 7010591507102250238000) (lf 5435957263)) (node (lf 97318457376912) (lf 8043699246124900122670) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912791167120) (lf 1022425977802244128) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089211) (lf 882793492458504212) (lf 2089211) (lf 2089211))) (node (node (lf 50031738740763) (lf 1135032458745249799) (lf 936852082760745020) (lf 50031738740763)) (node (lf 105015911276699) (lf 1135006070466281524) (lf 105015911276699) (lf 105015911276699)) (node (lf 745503) (lf 1044938474623098940) (lf 745503) (lf 745503)) (node (lf 3178789) (lf 7231844335302459260950) (lf 3178789) (lf 3178789))) (node (node (lf 2214846489) (lf 837756399626174494) (lf 2214846489) (lf 2214846489)) (node (lf 13624729795) (lf 9371972912422530613306) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 6789194529629104635916) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 7969786158045244817434) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 6936714450018637217824) (lf 548899)) (node (lf 88255274414891845003001860) (lf 9298185920734395400222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 1153029266142167052) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 126452897726508) (lf 7674638258362913259556) (lf 9597722763)) (node (lf 26941055082509) (lf 1135024762163740716) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1022421578547707918) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 7231952417295469838350) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 102263507779642) (lf 8560172052492199690288) (lf 1812111379)) (node (lf 33538930286613) (lf 1144009971320356910) (lf 33538930286613) (lf 33538930286613)) (node (lf 14497235140) (lf 1022413883576811558) (lf 14497235140) (lf 14497235140)) (node (lf 1148555360443678910) (lf 891809487940616212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12684894363) (lf 927828389891768350) (lf 1044942872669552708) (lf 12684894363)) (node (lf 16980091067) (lf 1035945568885194806) (lf 16980091067) (lf 16980091067)) (node (lf 729169) (lf 5903597691702104670220) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 8560081966206000955414) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 95665028186156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1135024762163953750) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 828740400520003598) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731940491) (lf 963865986829303854) (lf 7674737337554715590692) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 7527082325669036064814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 124808529051668) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798679) (lf 936826793993306126) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 1135019265209892940) (lf 1153049059767681072) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 8412553066105004310580) (lf 34638441930775) (lf 34638441930775)) (node (lf 972895731106496662) (lf 1022431476434206768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 140750239547412) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121423) (lf 783713204097630238) (lf 140751447752784) (lf 34636831121423)) (node (lf 34638576082975) (lf 1144052852273938486) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 6789077436038792790028) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 981871589111578654) (lf 8560136014899087638560) (lf 1368199)) (node (lf 3825541157) (lf 117653515976748) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1144040757645934694) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1153006176531857422) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124955787) (lf 927840488210939956) (lf 8560136018197622521894) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 1135002771930923054) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965263) (lf 1022425977399590938) (lf 7583965263) (lf 7583965263)) (node (lf 17248755897) (lf 140747554865172) (lf 17248755897) (lf 17248755897))) (node (node (lf 3825410069) (lf 981902375571374166) (lf 1153035866164822072) (lf 3825410069)) (node (lf 1531963) (lf 9298122882434240004148) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 140752723574840) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293461) (lf 17180622868) (lf 3293461) (lf 3293461))) (node (node (lf 105014166282391) (lf 981871586225602590) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 7969714092754625363980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 98959536521223) (lf 8560181050895361425440) (lf 1253509)) (node (lf 1400875) (lf 963882476215304236) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695729) (lf 1153011674090078222) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604689) (lf 125351036895237) (lf 8560118009296671146032) (lf 3288604689)) (node (lf 97318457376912) (lf 8043708253324154880046) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839151171) (lf 124805307924512) (lf 5839151171) (lf 5839151171)) (node (lf 14020088513050675347548) (lf 1044923081459761172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10404369013426501148682) (lf 126452897808486) (lf 8560262131081817030716) (lf 10404369013426501148682)) (node (lf 9224227824150619963546) (lf 927843783054671926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1040463) (lf 1022431477373730878) (lf 1040463) (lf 1040463)) (node (lf 3309861) (lf 720658409925640214) (lf 3309861) (lf 3309861))) (node (node (lf 10805829785) (lf 7896125284738862252062) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 1135009369001164858) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 7969786150348663422988) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408231) (lf 7674674281662374150170) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7969732118148251156512) (lf 1335429)) (node (lf 125906229436579) (lf 1134993975838375966) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 9371927887421373104206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941731) (lf 936825694481678348) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 9060614188) (lf 1153018272636338212) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 1135026961187029036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 124804099964942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 891809489417191472) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 927840484519755828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401671) (lf 1022421580158320678) (lf 5973401671) (lf 5973401671)) (node (lf 3195139) (lf 1044931877552914452) (lf 3195139) (lf 3195139))) (node (node (lf 12617777306) (lf 1035914782559272990) (lf 936857580318883910) (lf 12617777306)) (node (lf 4228341815) (lf 1026940568519524406) (lf 4228341815) (lf 4228341815)) (node (lf 6241853473) (lf 639588119074684940) (lf 6241853473) (lf 6241853473)) (node (lf 3473717) (lf 7674674279463350894614) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3441023) (lf 1153018272367902752) (lf 303109)) (node (lf 127005338427555) (lf 837768490630152236) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 5903633721598635327502) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 95666572230702) (lf 8560226089090658467876) (lf 1171471)) (node (lf 97318524510351) (lf 8412526041208705155118) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 138004279394324) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023655) (lf 8560262105793049591822) (lf 2023655) (lf 2023655))) (node (node (lf 118208171532435) (lf 963883579015348302) (lf 8560136028093227171896) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7600977391653600460852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 140752723509296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 936857579513495572) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870935) (lf 6862999530218191224862) (lf 1153049062452035672) (lf 34636696870935)) (node (lf 140200551866527) (lf 8412634134196832010298) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598382910851810972958756) (lf 1153003977374351372) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522881) (lf 1153030366324899862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204817) (lf 86870344990750) (lf 7674701306558673305632) (lf 204817)) (node (lf 7046897705) (lf 7516635180) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 7010483402019495477262) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600770206283894702214) (lf 1026919680013271092) (lf 1153025969352065062) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 8043618181331607306286) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 1022407286104293408) (lf 7583965257) (lf 7583965257)) (node (lf 140753998905528) (lf 1044919782924828692) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5973155865) (lf 1035947770123173978) (lf 7674701321951836094524) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 981883682330198068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 882808887701962812) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 7674539171474529533974) (lf 3227927) (lf 3227927))) (node (node (lf 105014032031887) (lf 1134993975837900830) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 9298122885732774887482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407277777095) (lf 6493992581253686394892) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 1153009475872096282) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384593) (lf 9060139052) (lf 8560226086891635212320) (lf 1384593)) (node (lf 3020251147) (lf 1135019264605519916) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921869) (lf 140752723214348) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 7674593210272011567118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 138547391594550) (lf 7674692308155511570480) (lf 10805715087)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 140754333990944) (lf 1761491) (lf 1761491)) (node (lf 140754468946156) (lf 882795691481792532) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550660251) (lf 1144040758250029158) (lf 1153049060572987452) (lf 12550660251)) (node (lf 4094124085) (lf 102262098051126) (lf 4094124085) (lf 4094124085)) (node (lf 8523571287) (lf 1022431477910601798) (lf 8523571287) (lf 8523571287)) (node (lf 3260711) (lf 7674584207470803320854) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 7896134291938117009438) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 9298086866831360507980) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257893) (lf 7231952416195958210572) (lf 15638257893) (lf 15638257893)) (node (lf 3178857) (lf 1153024869035114522) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 8560226083593100328986) (lf 155655)) (node (lf 12013854883) (lf 8043744273325080887326) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 981896876469731404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1049465172316979368) (lf 1153022669072302092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793767374980) (lf 113258757996588) (lf 1044923081460252704) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 1035941170838618156) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 1022405085873045518) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 7231916388498450808846) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 918836587625283642) (lf 7674701315354766327856) (lf 14026940557)) (node (lf 12148170915) (lf 9298140893534214635566) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022425978070679588) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 140748494503956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111115) (lf 1144052852743716988) (lf 1153040264614051902) (lf 14698111115)) (node (lf 68723570860077) (lf 1135019264605519926) (lf 68723570860077) (lf 68723570860077)) (node (lf 5839118367) (lf 124808529150032) (lf 5839118367) (lf 5839118367)) (node (lf 3440941) (lf 6789194535126662774806) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3187075) (lf 8560036935707285307424) (lf 1597575)) (node (lf 1026919682161262724) (lf 837765192095219756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007486173379) (lf 1135020364117442638) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 1044912086343974924) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 810743599364210734) (lf 846766896073637924) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1135033558256893996) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139599) (lf 137999446966292) (lf 44535523139599) (lf 44535523139599)) (node (lf 1126035161941164210) (lf 7305766415188206534670) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1243006692703223812) (lf 963882476215304197) (lf 8560226095687728234544) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 98963563135028) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 140754334040102) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 1044936275599491092) (lf 3547567) (lf 3547567))) (node (node (lf 18144022454295) (lf 783713200205316126) (lf 1044943972181180486) (lf 18144022454295)) (node (lf 4228309023) (lf 125351842578486) (lf 4228309023) (lf 4228309023)) (node (lf 843875) (lf 828739301008375820) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 846759199492243478) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 86870344515614) (lf 828750298540867616) (lf 1105927)) (node (lf 1035923583015338118) (lf 1026919677798285356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1144034160576168026) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 7969669057857863204878) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723245044590043142) (lf 1144009971924451374) (lf 6789194543922755797030) (lf 81605370723245044590043142)) (node (lf 105015105904807) (lf 918829986595913774) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416656526) (lf 1022420479572934678) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17249001705) (lf 720658405899026452) (lf 17249001705) (lf 17249001705))) (node (node (lf 963857191810515078) (lf 1035941173053407310) (lf 7674728341350577111096) (lf 963857191810515078)) (node (lf 3825655833) (lf 9298077846437966217268) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1022425979412856888) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 114355383959572) (lf 3260687) (lf 3260687))) (node (node (lf 2080563215) (lf 810734801861902366) (lf 2080563215) (lf 2080563215)) (node (lf 139650795946142) (lf 7896134307331279798330) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307497435301) (lf 6051252709085342334988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260741) (lf 8560262110191096102934) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598057) (lf 1134993975837704199) (lf 7305793446681575456800) (lf 598057)) (node (lf 11879653541) (lf 981886979388424236) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 1022407284762116108) (lf 5302214667) (lf 5302214667)) (node (lf 7449731119) (lf 8560009904213916385294) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 1144013269854748677) (lf 1044926379995136038) (lf 1140973581)) (node (lf 7583703081) (lf 9371783754641110941742) (lf 7583703081) (lf 7583703081)) (node (lf 941365585509941392) (lf 1022420480244023328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 828750296124751892) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 1144034161180262490) (lf 8560181066288524214332) (lf 14563942553)) (node (lf 103916399648939) (lf 9371972909123995729972) (lf 103916399648939) (lf 103916399648939)) (node (lf 745559) (lf 972880880249536572) (lf 745559) (lf 745559)) (node (lf 3195163) (lf 6493974572352735019030) (lf 3195163) (lf 3195163))) (node (node (lf 855771900802154638) (lf 8043618172535514284062) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 6494001588452941152268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 6936768489915630878746) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 6125057710773940551712) (lf 286731)) (node (lf 55528894341157) (lf 981871587702292510) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 855760901188861964) (lf 893003) (lf 893003))) (node (node (lf 2885787659) (lf 125353251864620) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 12550758539) (lf 981902372551442476) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1022418280012775438) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 792711605917188110) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 1026922978548154426) (lf 7305793455477668479024) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 9371972905825460846638) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564352197) (lf 1044959919126413348) (lf 14564352197) (lf 14564352197)) (node (lf 9445881521099734106302) (lf 828759092217905172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073901723) (lf 86865042833438) (lf 1153030369411907652) (lf 120409073901723)) (node (lf 68723570810925) (lf 113257214492726) (lf 68723570810925) (lf 68723570810925)) (node (lf 761945) (lf 127558583386204) (lf 761945) (lf 761945)) (node (lf 3408175) (lf 7674638250666331865110) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7010555469509138186272) (lf 1335443)) (node (lf 30239724199971) (lf 981880382318559276) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 9298140915524447191126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 693632409685622798) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 1153025969217847332) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 1144052852273938476) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 103360737280020) (lf 5302181903) (lf 5302181903)) (node (lf 8523800679) (lf 1153029266276384782) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 112159112429644) (lf 1153040263674527792) (lf 1237015)) (node (lf 103366241173668) (lf 7600896326860307644468) (lf 103366241173668) (lf 103366241173668)) (node (lf 118211661586583) (lf 855780692867924016) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 140750105313300) (lf 3227913) (lf 3227913))) (node (node (lf 18144022421519) (lf 7895990176750040891422) (lf 8560262142076933308496) (lf 18144022421519)) (node (lf 8523341855) (lf 1144040757645852726) (lf 8523341855) (lf 8523341855)) (node (lf 1892579) (lf 140746883760140) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 855766398747000854) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 927828393717252126) (lf 7674692299359418548256) (lf 581639)) (node (lf 3825541159) (lf 102258474139692) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1144039658134306916) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 5903651735997144842254) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124972175) (lf 918833285130780677) (lf 1153018272770555942) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 1026916379263418414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 140752723296278) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577667257) (lf 972859988789870612) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825410071) (lf 1135020364855738446) (lf 8560181064089500958776) (lf 3825410071)) (node (lf 12416622761) (lf 9298086853637220974644) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 124806918537272) (lf 6241869907) (lf 6241869907)) (node (lf 3195157) (lf 1044953867785797652) (lf 3195157) (lf 3195157))) (node (node (lf 88521357615247) (lf 918821190502891550) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325425) (lf 927843785336537146) (lf 4228325425) (lf 4228325425)) (node (lf 1044961022799544484) (lf 7231844329804901122060) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 1153049058022850582) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 95666437472300) (lf 7674737335355692335136) (lf 1384583)) (node (lf 15637815465) (lf 1135009369000722476) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 846753702403866636) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 7674584203072756809742) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 102263507337270) (lf 7231952435987167510576) (lf 2214731789)) (node (lf 11879694504) (lf 918829989012013102) (lf 11879694504) (lf 11879694504)) (node (lf 114912656949392) (lf 1022431475360464928) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056411) (lf 936836688792256532) (lf 2056411) (lf 2056411))) (node (node (lf 10404224882845061103626) (lf 1144039658604183652) (lf 8560226102284798001212) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 1144013269855240244) (lf 105015911211163) (lf 105015911211163)) (node (lf 712783) (lf 1044959920737026108) (lf 712783) (lf 712783)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 9297996769550045495326) (lf 270367) (lf 270367)) (node (lf 14161600707) (lf 1035930176393625658) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7231916387398939181068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 792718202986954778) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 7010501426313609642016) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 9371972897029367824414) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 9371909873022863589454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 8560181039900245147660) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 7516553221) (lf 7969786163542802956324) (lf 10403029131)) (node (lf 33538393350157) (lf 1144031961552699436) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 1022425976594284558) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 7674674275065304383502) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 102263641997370) (lf 1153029268558086192) (lf 1812127763)) (node (lf 31339638464533) (lf 9372080992216517935150) (lf 31339638464533) (lf 31339638464533)) (node (lf 1720516) (lf 1022418281623388198) (lf 1720516) (lf 1720516)) (node (lf 17249067261) (lf 936845484885409812) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684845197) (lf 963857187447603230) (lf 140750642446404) (lf 12684845197)) (node (lf 16980091061) (lf 117655261069366) (lf 16980091061) (lf 16980091061)) (node (lf 729121) (lf 6493893502061884063756) (lf 729121) (lf 729121)) (node (lf 3211569) (lf 1153018271696814102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3359103) (lf 7969786161343779700768) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1135002771930857516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1144031961552912470) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 936826793187508238) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 1026916381478387758) (lf 1153030367264423972) (lf 13758472331)) (node (lf 91277957880799342247591950) (lf 7600869301964008489006) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 138002668584980) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986798647) (lf 8560226076996030562318) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 1135019264605519879) (lf 7010609525898806263864) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 837768494254080052) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 936845487771353136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178765) (lf 936856480001851412) (lf 3178765) (lf 3178765))) (node (node (lf 2214846479) (lf 9297942726354516951070) (lf 1153049061915164752) (lf 2214846479)) (node (lf 69823216672815) (lf 7600977394952135344186) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 7305586270103599759372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 8560172038198548529174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 981871589245796382) (lf 1153024869437767712) (lf 1630343)) (node (lf 7046766629) (lf 119852807667756) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 9372081023002843512934) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 6051252710184853962766) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 963869285229969460) (lf 1153024869840420902) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 1144009971319881774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 124804905271322) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638143161) (lf 720660604922314772) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972893717) (lf 117656804786262) (lf 1153040264211398712) (lf 5972893717)) (node (lf 34638710399003) (lf 9371909858729212428340) (lf 34638710399003) (lf 34638710399003)) (node (lf 137453652033690) (lf 140754334187576) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326229) (lf 140753058463764) (lf 3326229) (lf 3326229))) (node (node (lf 105014166282383) (lf 1026907583170396190) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094107681) (lf 8412679170193105797178) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798918) (lf 720652912367501324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7674566195271317061658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 98965106622508) (lf 1153030366995988512) (lf 1384581)) (node (lf 3154485291) (lf 981896874993221676) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 124803965747212) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 6494001589552452780046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 125351036895239) (lf 1153022671488221232) (lf 5436088337)) (node (lf 11879645328) (lf 8412643134799017001006) (lf 11879645328) (lf 11879645328)) (node (lf 5839151123) (lf 1044959918857977888) (lf 5839151123) (lf 5839151123)) (node (lf 14020088513050675347516) (lf 140748226035732) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426299748362) (lf 1135033558861054054) (lf 1153040264479834172) (lf 10404369013426299748362)) (node (lf 9224218816401005428890) (lf 963872580610506806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 647199) (lf 1044959920871243838) (lf 647199) (lf 647199)) (node (lf 3162407) (lf 8560009908611962896406) (lf 3162407) (lf 3162407))) (node (node (lf 10805829777) (lf 918821192918990878) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 1144016568390123578) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 792710506405560332) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424615) (lf 8560117997202043240474) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 8560027928508030550048) (lf 1597573)) (node (lf 125906229469349) (lf 1144001175227334686) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 1026933972255146062) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056429) (lf 8560226075896518934540) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 138547391594540) (lf 7305739405685070168100) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 1144034160575987756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062963875027697804) (lf 1044959917650018318) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 7674692289463813898254) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 1144016568994218042) (lf 8560181059691454447664) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 963869282075590708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401623) (lf 936839988602601510) (lf 5973401623) (lf 5973401623)) (node (lf 3227907) (lf 140749299908628) (lf 3227907) (lf 3227907))) (node (node (lf 103364831690892) (lf 86868935147550) (lf 8560226107782356140102) (lf 103364831690892)) (node (lf 4228341807) (lf 1035947767908483126) (lf 4228341807) (lf 4228341807)) (node (lf 6241787937) (lf 8559928838321111941132) (lf 6241787937) (lf 6241787937)) (node (lf 3522869) (lf 828744800982728726) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3473791) (lf 6936804522011184791584) (lf 565253)) (node (lf 783718705347707014) (lf 918833285130780716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 1035947768579670106) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 6493929531958414721038) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 1135002771930857477) (lf 1153035864822644772) (lf 43433863667727)) (node (lf 105015240155303) (lf 810743597954924590) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 17181728788) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023639) (lf 1153040261392826382) (lf 2023639) (lf 2023639))) (node (node (lf 711652314142883974) (lf 981897974504865797) (lf 1153024871048380472) (lf 711652314142883974)) (node (lf 93696104730988573316399126) (lf 7896125296833490157620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 140754334122032) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 972886377069330452) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 7600869293167915466782) (lf 140753058463836) (lf 2080595991)) (node (lf 140200551768223) (lf 8486421110491804434490) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 6493947545257412608012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7969930271034297679894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 86868935032839) (lf 7969849211738563002400) (lf 335889)) (node (lf 11342766245) (lf 138546787041324) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 124803965157388) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 7231844330904412749838) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 1035926879268028468) (lf 8560181054193896308774) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 8412553062806469427246) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965201) (lf 1022408385615937568) (lf 7583965201) (lf 7583965201)) (node (lf 135255501242552) (lf 140747823333396) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10805780631) (lf 119855693824090) (lf 8560145037491505184828) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 9298140896832749518900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 891816086956720188) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 8559982887014198624278) (lf 3277079) (lf 3277079))) (node (node (lf 105014031999119) (lf 1144001175226859550) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010400) (lf 9371909862027747311674) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 135805324288199) (lf 6789140486433576091660) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 7674584209669826576410) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646737) (lf 102263507337260) (lf 1153035864554209312) (lf 1646737)) (node (lf 3959808043) (lf 1144026463994478636) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 140754333827084) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488242360368) (lf 1153012773601722382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456911) (lf 138546787041287) (lf 7969840213335401267248) (lf 11879456911)) (node (lf 3959873587) (lf 8043744282121173909550) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 1022413883442593828) (lf 1794259) (lf 1794259)) (node (lf 1153060609606910140) (lf 936838887815544852) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698143899) (lf 138547391594608) (lf 891817185998585918) (lf 14698143899)) (node (lf 4094124077) (lf 1135009369000722486) (lf 4094124077) (lf 4094124077)) (node (lf 6107619359) (lf 124807858061382) (lf 6107619359) (lf 6107619359)) (node (lf 3309863) (lf 8560027923010472411158) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 8043708244528061857822) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 8043744298613848326220) (lf 13490495683) (lf 13490495683)) (node (lf 15638257865) (lf 7305739392490930634764) (lf 15638257865) (lf 15638257865)) (node (lf 3211625) (lf 8560145018799807512602) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286727) (lf 3359083) (lf 1153035864151556122) (lf 286727)) (node (lf 12013887651) (lf 963857189192777758) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 9371927886321861476428) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 7674692288364302270476) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 117656804573228) (lf 140748226527264) (lf 1138699)) (node (lf 12550791339) (lf 113257214492716) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 1022407284896333838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 7305703364793423233038) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 927843786880041018) (lf 7969849220534656024624) (lf 11879587985)) (node (lf 12148170899) (lf 9371927869829187059758) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 936838889090973732) (lf 14430134419) (lf 14430134419)) (node (lf 141304358953151) (lf 936839987327189012) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14698373275) (lf 1144052852877934716) (lf 140750239793214) (lf 14698373275)) (node (lf 4094074925) (lf 981897974504865846) (lf 4094074925) (lf 4094074925)) (node (lf 8523538463) (lf 1044959922079203408) (lf 8523538463) (lf 8523538463)) (node (lf 3457325) (lf 6936768487716607623190) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1153012774809681952) (lf 1204363)) (node (lf 1026919682362613892) (lf 918829986595848236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 1144027563506401358) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 140746884349964) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 95666437537838) (lf 8560136017098110894116) (lf 1155085)) (node (lf 26941189349391) (lf 1144040757645852716) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465223) (lf 124805575901204) (lf 5436465223) (lf 5436465223)) (node (lf 8389566565) (lf 855762000700489742) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 963882476215304199) (lf 1153035865627951152) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 1135006070465806388) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 140749836845076) (lf 3383707) (lf 3383707))) (node (node (lf 18144022454287) (lf 6862972508620426952734) (lf 140750776664134) (lf 18144022454287)) (node (lf 8523341879) (lf 1135032458745249846) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 936825693675880460) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 8560136009401529499670) (lf 3309881) (lf 3309881)))) (node (node (node (lf 122887) (lf 86870478733342) (lf 8560118000500578123808) (lf 122887)) (node (lf 1384489) (lf 98963563118636) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9372081016405773746266) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 675618015605342222) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044522893318) (lf 98964972421172) (lf 6936768496512700645414) (lf 81605370723245044522893318)) (node (lf 96218744414351) (lf 927837185984872494) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416623758) (lf 1022425977131155478) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17249001689) (lf 792716001010696212) (lf 17249001689) (lf 17249001689))) (node (node (lf 1253401) (lf 113258624057422) (lf 8560172056890246201400) (lf 1253401)) (node (lf 3825639465) (lf 8043708256622689763380) (lf 3825639465) (lf 3825639465)) (node (lf 1777865) (lf 1022431476971077688) (lf 1777865) (lf 1777865)) (node (lf 3293455) (lf 1044949469739221012) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 9297969747952281223198) (lf 4228112407) (lf 4228112407)) (node (lf 4228358201) (lf 8043708259921224646714) (lf 4228358201) (lf 4228358201)) (node (lf 1062977070778040516) (lf 6493974566855176880140) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342661) (lf 1153040261929697302) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869320014184452) (lf 1134993976576671774) (lf 7674728328156437577760) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1026922976333217836) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1022408384273760268) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 1153009475066789902) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 1153049059096592422) (lf 2214731791)) (node (lf 7583703057) (lf 7600977388355065577518) (lf 7583703057) (lf 7583703057)) (node (lf 941365585509941392) (lf 1022421579755667488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 846764694902669332) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 125353251962980) (lf 1153030368875036732) (lf 14564139161)) (node (lf 103916399648923) (lf 9298194940028278063156) (lf 103916399648923) (lf 103916399648923)) (node (lf 745551) (lf 103360737542204) (lf 745551) (lf 745551)) (node (lf 3244315) (lf 6789122477532624715798) (lf 3244315) (lf 3244315))) (node (node (lf 855771350710796430) (lf 8412553054010376405022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 7674593209172499939340) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 7010555466210603302938) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 6493992592248802672672) (lf 548875)) (node (lf 88253503491431971867082756) (lf 9298140884738121613342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 8486466157483194499150) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 8560145011103226118156) (lf 892971) (lf 892971))) (node (node (lf 5033271307) (lf 125351036813319) (lf 6789194542823244169252) (lf 5033271307)) (node (lf 837765199679471754) (lf 1026938369496236076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323589) (lf 846754801915494414) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 8560081961807954444302) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1026922978682372154) (lf 7674728336952530599984) (lf 1204243)) (node (lf 1482805) (lf 9298194936729743179822) (lf 1482805) (lf 1482805)) (node (lf 14497235140) (lf 140752723410980) (lf 14497235140) (lf 14497235140)) (node (lf 1153061709118619838) (lf 846773490995822612) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8043618172539877081226) (lf 837756396002181150) (lf 8560226106682844512324) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 1135020364117164086) (lf 12685107381) (lf 12685107381)) (node (lf 761937) (lf 17181728860) (lf 761937) (lf 761937)) (node (lf 3440943) (lf 7969786155846221561878) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3441021) (lf 7231916398394055458848) (lf 1597587)) (node (lf 56628540203047) (lf 1026916379263352876) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 9371927891819419615318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 720654007852498958) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270128132100) (lf 927837189676056622) (lf 7674728330355460833316) (lf 9887797121270128132100)) (node (lf 34637770743823) (lf 810743594062610478) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364581849158054887438) (lf 124807186710548) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 112159246647372) (lf 1044931877553274928) (lf 47832447049751)) (node (lf 103366442524836) (lf 7896044232040197341236) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804116066455) (lf 1022421580829409328) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 104459779162132) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121431) (lf 8043564129339985739806) (lf 1153040265822011472) (lf 34636831121431)) (node (lf 34638576148527) (lf 138546787516470) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 5903633720499123699724) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 8560145016600784257046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171591) (lf 963857190602063902) (lf 7969840204539308245024) (lf 1171591)) (node (lf 7046766631) (lf 112155286749228) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 9372081021903331885156) (lf 14027399365) (lf 14027399365)) (node (lf 138554371768524) (lf 6493947546356924235790) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 113811198713999) (lf 918833285130780679) (lf 7674674288259443916838) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 1035923578652377134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 1022405086678351898) (lf 5436465229) (lf 5436465229)) (node (lf 17248887001) (lf 82469546278932) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 936849883737489464) (lf 5972893719)) (node (lf 12416622745) (lf 9371873829932193398836) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 1044959920468590648) (lf 6241869851) (lf 6241869851)) (node (lf 3227925) (lf 140751984590868) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282395) (lf 927828389891850270) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228325409) (lf 9298086856935755857978) (lf 4228325409) (lf 4228325409)) (node (lf 1062975421309026468) (lf 7305631306099873546252) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 6493974574551758274586) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 95666571690028) (lf 7969885240535582031904) (lf 1646727)) (node (lf 15637881001) (lf 1144016568389681196) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1022421578413490188) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7969732108252646506510) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 102263641554998) (lf 7674674293757002055728) (lf 3288473613)) (node (lf 97318457376912) (lf 9298077843139431333934) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728595) (lf 1130517866417356832) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 972865486348091412) (lf 2056379) (lf 2056379))) (node (node (lf 10404368998033136959498) (lf 1144039658738401380) (lf 1153035866433257532) (lf 10404368998033136959498)) (node (lf 9224227824150620029098) (lf 9372080995515052818484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1040471) (lf 140750105632828) (lf 1040471) (lf 1040471)) (node (lf 3227941) (lf 7674566193072293806102) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 9371783745845017919518) (lf 270361) (lf 270361)) (node (lf 8338874188302428700867) (lf 9298194943326812946490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 7305703363693911605260) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 8560081968405024210970) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7305649331493499338784) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 9298194927933650157598) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 981897975981359182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1153030365653811212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 8926396460) (lf 792723700545093668) (lf 11476770955)) (node (lf 33538124849165) (lf 1026940568519524396) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 936826794463068174) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 828740402936217614) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1135009369605242938) (lf 7674737344151785357360) (lf 10403111059)) (node (lf 33538661720085) (lf 837768490630168628) (lf 33538661720085) (lf 33538661720085)) (node (lf 1769668) (lf 846767996055027750) (lf 1769668) (lf 1769668)) (node (lf 17249059068) (lf 972874282441244692) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894349) (lf 981871586225520670) (lf 1153049061109858372) (lf 12684894349)) (node (lf 138551150198964) (lf 1135024762163740726) (lf 138551150198964) (lf 138551150198964)) (node (lf 663585) (lf 6789041407241773760524) (lf 663585) (lf 663585)) (node (lf 3391797) (lf 6936804516513626652694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3383707) (lf 792721501521838112) (lf 106501)) (node (lf 127004935774371) (lf 1144009971319816236) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286983) (lf 1026940569324912730) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 1044913185855012878) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758505101) (lf 1035923580733145134) (lf 7969930278730879074340) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 7896017207143898185774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 15234465812) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986667575) (lf 1153035863346249742) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 1135019265344110668) (lf 7231970454783723536440) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 9297996781644673400884) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 124806381666352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 1044942872669356052) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 9371729702649489375262) (lf 1044953867785830488) (lf 4228128799)) (node (lf 105015911243935) (lf 7896125300132025040954) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 7674521151578461880332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 7674737329858134196246) (lf 3408193) (lf 3408193)))) (node (node (node (lf 204807) (lf 1035914784774340638) (lf 7231979448788838760480) (lf 204807)) (node (lf 3825606697) (lf 125351036895276) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1144052852273938544) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198828687) (lf 981883683739484212) (lf 7674701309857208188966) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 7600896323561772761134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1130531060154433562) (lf 7583965261) (lf 7583965261)) (node (lf 140753999036632) (lf 828746997589819412) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 3825475609) (lf 1144031962022789206) (lf 1044936275599786040) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 8412697181293080428596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 137453651968154) (lf 855787289937690684) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391))) (node (node (lf 87421577519247) (lf 1035914782559354910) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094042145) (lf 8486466146488078221370) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457359) (lf 720660608948895770) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646725) (lf 3624239109) (lf 7969930276531855818784) (lf 1646725)) (node (lf 3020251171) (lf 1026932871938015276) (lf 3020251171) (lf 3020251171)) (node (lf 14698504331) (lf 1044959917515800588) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 6789149494732342476814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 8926396470) (lf 7010609521500759752752) (lf 5436219409)) (node (lf 1466419) (lf 8486430111093989425198) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1130531060557086752) (lf 6107586627) (lf 6107586627)) (node (lf 14020088513050138345532) (lf 792723697592205332) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671579283) (lf 1135033558995271782) (lf 1044938474623041596) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 981886979388424246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040415) (lf 1130531062570352702) (lf 1040415) (lf 1040415)) (node (lf 3211559) (lf 1153009475603660822) (lf 3211559) (lf 3211559))) (node (node (lf 88521290481808) (lf 9298077834343338311710) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 9372080998813587701818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 8560081960708442816524) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457383) (lf 1153022670011826202) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1153011675298037792) (lf 1138823)) (node (lf 810740302977712260) (lf 9372080983420424912926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127007486189767) (lf 9298185947122674466894) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941707) (lf 1153035863212032012) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 138547525812268) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 125351842578476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 140752723230734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 846754801445732366) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 927853678659469317) (lf 1153030368069730352) (lf 14161240211)) (node (lf 103916265447603) (lf 981883680853508148) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 1022431475763118118) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 882806686598234132) (lf 3260675) (lf 3260675))) (node (node (lf 12617728140) (lf 1134993975837818910) (lf 1153035867104346182) (lf 12617728140)) (node (lf 4228341791) (lf 119854284357686) (lf 4228341791) (lf 4228341791)) (node (lf 5973352481) (lf 1152999579327774732) (lf 5973352481) (lf 5973352481)) (node (lf 3408183) (lf 8560117995003019984918) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3539327) (lf 7010591498306157215776) (lf 1155205)) (node (lf 8486285992611741450374) (lf 927840484519739436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9298194960918998990938) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 6789077437138304417806) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 1135002772535476270) (lf 1044925280483508260) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 9297969756748374245422) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656582) (lf 17181925396) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783975) (lf 140747018567694) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 981897974504865799) (lf 7674701319752812838968) (lf 7895918115861830975622)) (node (lf 1515577) (lf 8043699249423435006004) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 846777891659677752) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162383) (lf 1044943972181000212) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870927) (lf 7896017198347805163550) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 918836586081779770) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 6789095450437302304780) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 936831192039817238) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598033) (lf 86870479208478) (lf 855771896305139744) (lf 598033)) (node (lf 11879653543) (lf 139646432886828) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 7674566188674247294990) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581174406) (lf 98964972896308) (lf 8560226090190170095654) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 8486340039101441851438) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 1022413883174158368) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140753059381432) (lf 738678302235164692) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12416393367) (lf 119855828041818) (lf 1153025970828460092) (lf 12416393367)) (node (lf 105016045559987) (lf 9371927873127721943092) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369947) (lf 1022425979681292348) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 1153006177068728342) (lf 3293463) (lf 3293463))) (node (node (lf 7010483411371519295630) (lf 7527109338470707314718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969645944864) (lf 8412697184591615311930) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108608413863) (lf 7674584201973245181964) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 8560027925209495666714) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384601) (lf 102263641554988) (lf 972865486616985632) (lf 1384601)) (node (lf 3154468875) (lf 963883575726948396) (lf 3154468875) (lf 3154468875)) (node (lf 51132727140421) (lf 124804099375118) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312604388730732592) (lf 6789194530728616263694) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940559) (lf 139646903238710) (lf 846773493143404592) (lf 14026940559)) (node (lf 3959840803) (lf 963865985285799982) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1022418281489170468) (lf 1728707) (lf 1728707)) (node (lf 140754468946108) (lf 972867685371379732) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12550627475) (lf 138547525812336) (lf 1153030369009254462) (lf 12550627475)) (node (lf 8389107771) (lf 1144016568389681206) (lf 8389107771) (lf 8389107771)) (node (lf 8523571279) (lf 1044959921408114758) (lf 8523571279) (lf 8523571279)) (node (lf 3326247) (lf 6494001593950499291158) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 927828392173748254) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 963882477960216652) (lf 13758931139) (lf 13758931139)) (node (lf 15638257833) (lf 7674674273965792755724) (lf 15638257833) (lf 15638257833)) (node (lf 3228009) (lf 1153025968546758682) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p33086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f48e651d784fa475a382c6f524861c123ebc8170fad4a5694a87a8a63320cc3dd83daa4fb1b8493e86f48fdb08343f64785841a1e1298bc30d0d494c56181837905ee245c373827d075e0d5a989c6a30a294c46020930f86060e3c19647ed8c82168c355838705f20d042dc831b0fda205c3cd530d84f20df48e647858d56168c32082db04ea0e1c2dc829b0fd6208c3c252fd85b64bf2985c2f906820ce2984c6a30a254c1e3c887ae8f1720dc3c55305841a340a972d2e500cd4c0e15d82c106ed4c0603392e501614bfe27487b4a5fb09d415952fb89fa145297cc07100ea0baa97bc5410a614bd640b87eca5e734f4688829318f94bc632d85d48e5b20843968066a587019c961820ea5df1a9c31f85a306560ca410583790b721bd4976c7eb104620ba975c15f01094ba615e823e8eaf20943ab52cf82c64b3a397c72f00cd1d36413874ca5cf019c05492e58e6e1caa67dc3d919f54b8e0888132a5c315942b3856918294b7e96e8c2f0ada306a96ec56f0ae6303296dc16102794b6621684c8a5af0bec17e8b26a5ab0cec41d87a190461e82969c6ab103b208c40e86908f2f20b43cb473f904a1cfa39bc8270e6d4b460b292cf820e0212966c4550dad4b2e0848084a59301243ac8132a58f152436d52c580ce0844961c76d0e551cbe3978125101a1d42960c04f05ad1dbe410876ea57f25b44b78084a57b03fc04251c9a3920f6a95dc16701094ae6128820ea56f04240fb808109d51bee37486faa56b041c0fb52b389fa154a958c10b01091ec63de87b0a4931e8c3fbc8170fed185e30b92490f5d491e37383b1248d20d616d82b68e0b20d43d486898dc61c143448356a55f13a441451cd8dce0e6c92345518dce0e7c0b591cd06b218542a852ada2d643fc955c10b09da020c17a51cd873e47323f2c82d0fc9492e2d2924aa55303f406d52a78c561a7c2ac52a58612143c951c3ff00654a862f68678a53f0e2c16d83dea53b119c24b529b88a602128e1c6ef23820dd48e18309061649ca8f1c3930dde478a3b1c8250ec548ee91d8066a3831bbc318828b051a47023d3c7e30f4d1c9e39387809017202c30b52718d821c2a2adc6ef0d460c2418592710ab54a6637785550d460dda391c72310554a5e268867aa52b1c9c41486f4a5270a1c31952918dde0a1c1dc866f0e261a5c1bb528f81ae1312946c409092d4a2e35185108fbf20dc3ef51ef8dde47ba944c6e10c8a0e2c16d86f7250f0f7c942c82b105a1eda941c11702894a0627f8501006514e637783bb0e250bc6921878a85db0bc403d82ec8a6714e434a8532876b198c37186b1076a1c1293fc47308de00ca93ec79324f71b8c356865b0e0917662d285d8a4f316b433484270d8617a293bc26304ba172293ac5ad0b6208fa403c727100e185a380c6ef0e0149ce23b927188ea00ca234c46d08d200ca937c2e30cf149b63fa883aa4d716bc2d880328fab205c3ea526989961312933c189031600ca932c67924c720ac4168810a4c3471c407470187261c0292dc5ad24b5497e32a925d8dc61c1292dc61f0b914966171867aa4af192c31952558b5619242e452458dde4912929c0d7050e0edc1694793a48620d2392c7250f2549461e983388f1f1e3c3fac8230fe9493e13e82b2a49b09d416e82b29013202430b524b88221762924c8171015491e17e8356a48b05ec1bb5243906e20a23c8c8170f2149063c88817107948fe11e866b048148f6029823d0cd6481291dc80d0e5d48e61f3842aa46f010412e81fd044505ce281855482e305cc0058170a46b0c0c1b752338d2e1a8c2985231a46240a412d9038a463095c12c9046a45f48bc840844320ed48be222844120f548b62ef844d242948ae0fe822087d701541f58467085148a62d585af0815489e82c843920c148869109069087641ea912c64b0c0941968329073086641a2832c439087e4192911c2c506da080c1475221888610fc833521f82ce116490c500da01a4094124901ca01b093c12a900ca43b092c12c9024a42b014c90a521b84b20954807521980a609840425217877e19bc1e14001801a0004129820ea42b0904018842ca42701542268084a4234224907c67520f948360c9832ca4170c941a85209832e0cb23b6c8270ed91f2602987c8a40b0974902520782c607da902c05303fa0902901c103020a40ca900d07b0da241f28ffc101020e37aa6dfc197032636fa3e4c24100360212347c8250f9115463478550a3fb115c04251fb8c121be440dc8290e4e1ea440d83570c261a42304c6090c1e1a441ab881d10461eb28fcc671099147de35e85430a6113a641b87a889c7138c03e84e88b7b168c35586410b7947d61a083dca3e70c0c19651f18dd21c022e3c5ab0b8d47be1b986210e0147b63ad88210e8547ae376817d08d6155a8f4c4fd23cf1bb42358558a3a71bb40be91d2a3cb1ba48f1c64d0e011eee39287baa3b31bb48ec51e18dda474a8efc5ab0812173a8eec6a90c8a0e3437a51d586b21a148ea51db90721eae41687aaa3b3140c2388552a3af0bec1ab45bd841a16f28eac35b0c1e1bd28e9c47123a3140c2ad4809905a20228e7c30904814736372816b06b5472e16d866307560f6c38291c98f6a471e41b8834a38b19141c586f6a38715643518374a3831564284850b006546fe03c807f05e9) (ReplayFast.packedGroup 6 0x9e41ad53b58ce218ca9d9c36307854ec618186a4a75f0dd414383c4a3df0e4c8f753ad85164eae1469280a753058c04253978d764e5a9d3c46b25654e962fd92e2a7471afc333870aa74319141c586f4a73f17ec36c42c7858e18ca9cbc5fb0bc6179c30c866b24ee4e5c11e539d89fa143a3c9c7930de94e6e100821ea733193c319539783fa17229c8c2fb07064e429cac3e708514e4e2b184cf23654a8e18292a30a294e4637a92af06b14e3e27d850ea71b0a2406482d2a71741f483a84a91ccd4e2627d86a4a70f098c11e5385840a08f29c1c7c307f54e061fa87b300cd4dfe225844d0dad101632584050b8d4df614382d6a6f7026c06c5379822e4dde0af813ca6eb09bc3025373871e0dd29b8c26b06a14dbe16982d5050a09029b6c28706dd038604d80e0a6d713f4204850ea6d31c6c3a053678d7a151436d528d8c964a329b2c09b01b54d8e30f86faa6c319bc9afc6b90e154d7629e86dea6b711ac2a953598c921bea9abc47125654d563379270a6a7158c992c6430de54b8e32592e2a60719b493846fd8c9a1bf2980c64d0df54bc61328226a5df09b430252e9822e04f2971c4090b8d4b662818552a59f1ae495cc66d0e154a9613a87ea8983189c260524d87ce10b2905c7190e3d47ee18592a4a3af00dc98051d58dc24bba8e5c6e123f5182e00f92d88c13182c30451c58dc2475241bc6e3239520b63769324904f1bbc98148258dce475a411c04925c520862d292f0903f014c974481784d64b3a40ac03b2571203637091c49017057c1a848058cb24932401c2672415200608182f486b71b9c1ad45b78b4616da2eac5a50ba9085601d8214842300ec10842138076084a107c03b041d0fe601e83f887eb00f41fa43f7807a0fda056c037015902be01b80ae815300dc05440ab806e02aa058c037016104d60248134826701240994137809204da098c0490261049e01c8126817f011c05f40c3808e030a060c0470181031e02380c6818b011c0624233809608ca11ac04b046908c60258230825700e409543fb807a0fea10bc03b042d04a601c8128824b00e40924415809a105220bc04d082d104e02684128837013420d4419809a10622ebc5a50bad1e0e41687828fd320b43f447f1906e1fc200ac80d00291f1640687c48ef720343bd4771901a1dc239dc80d0e751ffe40688008e8b20343a247cf901a1f3a38ec8210e391f3641087fe8f8720843e1477990421de23adc8210eb51d3e410874e8f7b20843e647a58f7a1e923cec7bd0f391e263de87888fd7205c40547e3902e20523ccc8230f311f1e41187ea8f671ecc3e347dd8f6620123e9c7b30fb91f063d987d28efb1f8c40147758fc61df23b9c7e30ee51c6e413871a8ecb209c3e04733904e1d9238cc8250e311cc641287748d23207c34840678e66019a395c73100cd1ca639580668e3f1ca403340158e3e0052390c72100291c7638e80148e371c6c00a43578dce0d5a1acc6e706b10d76373835c8de71b8437946f98dc21be237bc6e10ded16e62d185b88b77168c2dd533d809e4cf296dc05125b54aa602792a8a4e31bac938523d84ba48f291fc053247d49de2d59276a473015491c52538ce2494a941c0512505474637691d082e71bb40b952358dde48d2915c25d2455488e0509222a45b098c91652038202480a11ec053047908fe029823e8483014c120424580a60912216c055085910ae02a842a88530154214442f80aa10ba387c6eb0e1d1c36375870c8e231bac388470b8dd61c2a389c6eb0e25090e02982428443010411051cf80a6473a2abc6ed0aad1556376855486ef1bbc1bb45538dda154a2acc6ed0ab14ace37692b28dff1ba437f42098b6208221f7c5af07dd037602780dc81c3013c07045e98b5a17a209fc051027d05060288140828b01440a2414380a2050a06fc04f01bd036602780d881b7013c06d40b9807e02e209ec051027917262d585c88b9b16ac2e645e78b5a179a2f2c5ad0bc9178e2d685e2843f010410f42278082089a111c0410445089602082248817010c205436f8dde0dba1b8c6ef06e10dce377837286eb1bbc1ba51dd8dc247722e5c5ab0b95173e2d585ce8dfb1ba437e5341809e4d0294ac04125294a9e37692a6a4eb014c93a5229808648a26f1c2950522378a38cc71900294d4635c86d8813f027c319412380ce048c3a6872aa1cf439c33a90e0a69f3b040d3900aa69b4d3416f82e314694d3658882db15514d2e21685af07da1a929a4c6a502424d129a3c5050a0e00ca9a2c62d0c5602949355343a18e43a419a8f86a13b415489e83d92205422e0d0819b012a02e23f6c3410fda083484e85d321154d0607f84b326794cfe34986d6a67b027c06d533b809e014c16846418c82083414d53398aee15a4507533780aa14ca624c5a30b4a312286dceab0556436a99ac5730ade304a999c6bd0a821b6a96cc02b08e64b62998c5410a654cbe23980d301494cb634b932b8dae1b640b38350a653119c26253278a8a14ca992c4fd0d494a56036802304453f5e7eb8f730372398a415c5470dad1f9637092948f53169432f86b50f5116862d087e510551ea611785d68e0b1b8438247278e4e1ea2991c78f05654c86353863f0deb1b8437a4787902e1e1a98fd0a91e5a0c5489e531d83da33e28f9c04123e54c6e01f8198a487)) (q (ReplayFast.packedGroup 6 0xc1c11143698a46043c013802d005e3ba41f990150082515c82e945900c6017c2188ce719d241849138443087e416c82b81250e961cfc2938e5b0112514ca219467249a4e5420582950cd2128c25885c52096030c06086330546070414783691fa5149e013802101fe12dc06e8085272a48e433582390a4e1792291c3f3202a0b64218852320c2489c221905b271a01ec12e94751cb612dc2755475a046418421f9057244e3ba4a2c806300be10c4044945305564e5425180c30e8605043a78f6928b70444092538da44e418421f905707ce110c82d80551dd20104a2c843119ce33a404280ff1cb6516c20585c528a649349ca8669096218cc0ff86bb006617949c6823ca8a7515c82e80630a3214a47b4811128a5516e07f8e5b1dd2515c82e843109c2510c9ca81110a523da2291c3f3202a09a4a2b905d19ce33a429190590866415c28685c30d921a9410094750445148ea2b905d0d920fcc80a945720ba10c46738ce928ee51e482b945b0a4651ec352452380aa1a8c29185fb2695516e1f9901504d2516402092130876416c07f8e5b28b60882a3dc3f3202a51d6191832128e951e6134945720ba339c674850d0b861a941008220a8ef0fcc80a826928ae41746738ce928ee415c28685c30d4a0804111547787e6405413494590082484c21d905b01fe396c10f945b81120fcc80a945720ba017c032843119ce33a401881f903fa080481186a50556148c82f842d090a1744055945b046551d682583d3207d51be2a0842c87e70fcc774477380c6017c032820f0ee61d4c39e946b824e002c05443f3a8ea51ac149945928ee51941f990590866415c94d8051009e3da472d81110112519aa32c06300be0034008946487e751aca3a945900aa0a4ca3b929b20ae515c82e806307e61d44a3743f380be019439d877101620fcc108547780c60194131826f204640fc0fd83150256512410754758526018c02f806508624184913843f20ae0f9c77494750e7202a4058800b001a11e4092840b0ea216cc3b88210a8eb515c82e8ee928b2018c3a78125021e04447b494718a520502a35c29328e241849138443087e416c82b80ff1cb602241f3945720ba10c4a33946b1dd204442d98f69081614a42709394a8e701ec3025471852651c400580891cb603fc82d806300be3ba482f812509061d4439d80b0a8e30a4ca2b905d00c6017c77480a90e721d3ca37c12b062a1b5481f546b80be0194a33801128d551b63b9873ca8d708443b794698e7202a2a33c06300be3ba4a32c0a927f20492a31c5c3044151860ff8220a8bf044c092545da88a02b2a2dc7370eed51662a4905d28af163482f54559dd20c54a255453838a5146411944f8eb251363a68124a897018c0328213025651263b98752a88f0cd40fd8234a87b0224a1e54458e6e1d02a21cee900c6017c23c84911b96022409293f9015551060939405026550fe04480c2a87b0304a1e8740a8771b3c831475f822a05bc099875b0ecd1336031805f0862128c6738ce9086a1334220844320b24174830805524720f9c21485dd0a32148c2948f690956396c352875f287650fc7e9543b8086018c02f80e1013604740d180dd006603f407c8201205a372c80a8293015a1ce43ad94428ebf33a4673843520b2110482e843107ce10a4291844320c248e42ee86a50a523da428c85db0bbe0154021806300ca0a8ca208fd30136047401981f9050a50ec167877525521d7c0d1944390463ba2a20c43520b2110482e843107ce10a42948f690a32018c02f8169287f04540de81e3026650dc3ac8dcb287b1cdc055543b886210d4221905920c248e42e885df0466408aa1cc08b015205bc3b18734a86f024c07c80da8d13471c2748688a86b1edc3da87ab238e1a22a19c6e728661fac3d7883d0d1150ce343868d286349748edd1db06ad50be1328222a85b0ca4196942b84ce0882a14c2f906820c6aa13c7430eb604ca94dc0432535509659b837d1491508e1c3837b14d9508604980b8a83f0f0406b83c2a5db140c29a4c3197ae0dfc61845b7a5da16daa0ec0e901ce40caa0dc0910181506607a80eb1cad3bee01c803d00763bea936d0372252167c89148218d5a49ec9368820a82f0484019541584fa0ada926c4472499504e0fd820ea823171c202924ca81f0e2c1bf8389147550360ae8142a81703ec74e540981f6037aa03c127280b1d343ac54038cd218caa00c79906394fce1d293f2a7ff133c5ff53fd850e4f629fdc25524754fe639d875086b30bec1bd8358a7ef01e417953f5850e0dda9f9c12f0d6e4faa9f8c6430ded4fbe08b813ea7db0ea494453eb86820be419d53e9979a133c5df51c586fe47129f3c6690d86109c2f153e5841a1aac2dc53e3870620929f0c0ed01614f7e106831aa7bb18fc3228a9ea7b719bc1dc8712a75f0e3c18193af279d4f661c79234a79f0e3c9e751f5871247d29ebc6b90e1d4f5632286f2a7a71aec2f453d1845e0aca924d249067120762d286b510394f3e1818370a54b199495253cd8bd617929e5c72d0e854f2617e83588f3b05840a1449b8202126a348c79d0d214ef6130824293b327642b593bd173d4f1e16d83daa78b0ffc28753c380f213b29e0c30306514efe0ae813ca77b15c42ba8b9523b22e329ddc74d0e51470e0c391c2a773061c8f353b786fa) (ReplayFast.packedGroup 6 0x130626084c6981f199c389480387560e741d18b7e8ed7012c01d81fb258a08cc398876b0e3e17cc10845dd8bba1daa056cc0f10064e3440190e126a20b8c17382df181e02b4967936109d6138c82c80ff020a11e40d18e671bb20224a2e80bea0b351fc2ba947a90074d440f690e105c60b9c16f93a3259e4d8440184eb20b2138a401c5950b2e0f5c0f782e305ce0b9416f944b22de46bc0b386d5277a200a870d35105c60b9c17282df181e4e8c040808328ee51e40f783d70b2e1654a25916f235e11649b082431007200c9b390e0a8f751fc2b689aca8f341f4908859308b2420aa3bc45708aa1ae436b5351981e4d44269947926c251daa3cd351094602b49d1842f28f213ac08580ff223e12b47485479a6a2134c893919f095a3adca3d82eca6a34d4423c84d726c251e41769126a8f34b3c271547780fa020c179903b224e165422a912ca6a3303ca3c93510b2e16549b0948528ee01f4041845505e6449aa42c2ed225951de35c92cf28ee449ca41c10509d551de0819476a6a340ec081936126a151f624584eca8f3303ca3c81f109ba40ec6ec907d01ca399ca3d92cf1fa551e6a3e9478a7ef01fc9fb548182620044118547da6c20bb29a8c2f304d609b49a8547b8cde0b043885479981e37e481d81ed0b2e1654893912d08aa50f474880ff259e13aaa29d3550249303e05693a3181e1ae496793610e1e514c03e810701f610bca3c84d328f6163ca3e947f95e215c44d5547b8d721c3c0e780ad181e4b3c9b09453020e03ec9d1807d085e51e42c7947b28fb0b7c898547b89ae134c96691e915cd51e675b9127233e0b7c2568af10ae214844d581d31f85514e35c870b0c4e1c3c9b092cf181e02b4a29816503ee073c2ab92cd05be4894a3bc2f304d651d613686d8a8cf0b8c0545453981e514aa31c4fd02fa1552a2cc7390155514ea2985930b1e46e2994c66d2651515e34a8510a8ab19bc1de8710a8a746bc2c691b2a8771864313849c981f4b3c6075439837a153ca1c53558f661d5280ac15528bd303e9eb810909d611542248457256e510c05693a3077a073c0ea8fd30486303c16f901526bd4b3696685650ada2bca966cafd0ace2bc2607d133223e44b474890cd0ba6146c2568c0ea02b04242758fd30c4e11542ab901505c644b42c69130a02b28ac2b28a2c815b02b480a82e305be49c431386c10e1e4d549818a290aea159c4c48a2d039e4742458c4e90f6a0f72056d01505c60b9c17282df26aa4c0c9d180ad11624b340f7944b04c209bc13390e726cf012c2cb91b5217a07ec51892c5807617c42f692c4a59b0b8c16f943a916302b480a82df26aa4c0c966945320fa48442698593115e22c484184590daa4d9c0425453815a405417192710c464d549d181ed03de0f5ca2586c10a321bac2cb859522de46bc0b39452a59b02b480a82e305be49c431186c126aa4c0c28c93a30dd601e4a1d81ed03de0f5ca2592cd22de16548d79453900642f4121835121c20c3c18f81fb0d4a20547a485250ed63f0c3ab8822a8970f642cb9152a87741f4966c4d3145102b680a82e305ce0b7c360930309c611e4a1d92cd09d603fc0828e671bb2022405687350e7e02fc2ba943ea887020c03d84eaa87740540f6930309c60b8c17382df0d82416427592cd88ae4b3282cc105288650ec0449058a88703fc2c88ebea877041423c80bf0e821cdc05890598b22389a80ac6c10e1e4d54981943b09c63f4c23c9015225a115427580e3021203fc082903b1d2237e40f6808901561cd439f9059017d50ee9aa82ed24494e3683e858f210d489e08b92daa44b449c2c79130a0bb10e4396505985be3f4c80a912d08aa13ac0849057a076408e2c89130a02b14f42ca903b256e04240e984eb089214ca7e9c10b09d6020c1794f69a3ea4a1472dc6390d520e2437a4dcb8fc61ee2245c48b092618ca674c253007601240a6923a8bdf1e9c1a545238d761a92266c50d0d4912c60a48111038a04941f980c086d3017c031945906d240b4258810b01fa040c82d8e5b1b9610d421d808920b2415c2668ee920be514c24180ab0e721cd43a7873f024a03040878111034604fc7b444b186d240b4a2c84310a46415c21f84330876418482c905b04da484c01f85ef09d612d425b84b1093e188491285df05ae0bba2f7c52320ae10ec82d843109d9148e1b4902d28b2010c291905b086a110c82c906104da484a291c04306d240b4a2c84310a4609b40428051009e3da472d8ee90222510c2764523a44e33a423c8369205a10c4021945900aa0214132901504be408c0fd826b207e148c6e5906100c6017c0328ee9062a512c09585ef0e961d44398873b046602ac15180870112396c25b80dc99d30da481684310086516402a808504ca405412f902303f609ac81f83e7081616cca2a45dd8e6208ca293c0f928410da61b48dcb0a46515ca1d905c8a47018c02f843120c2489c221843f20b6415c08284911dd2139425184b71cb602e404a8fd302260704a0d812507e71d3c3a1436987e6405402082d928b210c4291802d00420da413480850a4e396c07f905b0876518c82b4527804210c4020945904d20214087802f014e02ec086852720b210cc82b85c32886102a293c5011dd210c46738ce928a6149a2e2c11d0d49149e134802d005e10b42ee85fb0d4a))) (q (q (ReplayFast.packedGroup 6 0x576616f867885ab1a5436d42cd85aa18a416655d78cb20adaaeac5a50ca6201aae9c64923e1574631091f0ab9f20e43d593c8ab9b49ac1f386a5061200caae5c0fb26c957261069090841f0444107545b8292516aae3c7372b3d571603f807b03ed5136a268412ab87124405c544da89a1f2aae0c0db01b2128c151877eab7f544c2fb45c58852558c216411f823e1712adec4832b770224add51df8c96477aaddc0e50155566e253959aab7307ec11855b788960212adac0912ab556ce0df955aab6312dc21455af8f82019aabdc4552af556b636684ccab570224258557b82ca0424abd55a98d961a923edc1652a9914fe29f944d0fb5569e28f853eaa8f105caa383f68bbf177c12055a5861e049aad1c1cb02795686241959f811602aaacec6c12a89566e21a8412ab3309bc0425595ab2a3a02acbc1652b2b03ec0fb544f82ca07da107c149289e083aac9c4a309d556461308350ab1f072c9f7558d81120394060558b82ca04240d181f6827f523409f55898d8e5232ac3c44b0851561623f83f4aa9f075caa7558384d2484aabec7370eca55f2ac0c4fd0aa921a6435886901091c463368710aaff1484a9b557d890a0fd400780aaa0bb013482e557b80320084042557984020c32abbc017003e0212a35c73728d555d624280aaaae701e403d831f06a155c622a810909c955be1f4840aaadb1af435d842caad701341f2938084230194149946504221dbc3b887390ea202a40058124aad30c8411155678362546aab2c3e7249a10a4ab1c6690bc902660a8945e812f025c04c8632aac3170c205555f895606d4060555d84ba53daaadc4a9018155660dc82ab017d555e0dc941a8e5f00e4397555580720554220872eaaa70f942e98414aaa3076c9bd554f82c24fbaaa6c03f02020212a10c493284112ce25984b90c65552e22a84ecaa9310cc1f2841307ea551e3b287caaa8b19b4389482586f60e744125543877a08f2344c3a104f21a2225ec6b1074e0d048e4925c897712ec25e863285870aec1618632aa83044ca3d553f8a3e04caa36c0af28da504a150c113062a049a14cc2990c1e0a82a9ec03b029e012422293faaa7709240fd8212aa7313ec2a08512aa6f052408881bd28a147f608591fcaa6b024405f5533aa6634ac1ec8d40aa670f541eb8d26aa63026c9354ca7994e33fc6a08317195554be33a8cecaa5b120407880b0aa570c4c0a98126aa530524107c11102610046008820eaa4f0c5ca0955258ea20492a17c08b0151340e2d585b1285d32be07b80e91931329e6818caf0622329a681c313062a340a961c1fb25855486a908728aa471cb4394873928d71d34a3555218e9a04aaa8fc09301b954763ae8132aa37052c099551782be545aa8ccce10b363532a8bc6930d3e14d2a8ac0cd098948a69809228aa271df43955511889e102aa87cd0d19720c546a7550d80ce1ecc1fd550b889e041424884ecaa13353c1ec8d389a6f33cc6a683d91a6d4dfe349937eaa0f054412790e0aa0b338466d83151945540e2d585ad010201fc302550187321c4aa7fc457021613aaa7ec185030200caa48c39b261a4bfc1ef4bd38ade2f4a2f0c0490bc2392a90ac6190c420b4a2f0cca1193e01340258eaf1cfa48542ef85e10dae1b642949490a6bb08141865215809639f40268eaf1942327c9ae8241005a08142979215028151c60b09470a6bb0134757808300fe4d7475e8529085a00bc0a0535d809639f4130826326b953ee27d8501028114be296852f0d494856040807f242953e61308240a9ef07f410f50c78562431a2f3c25f04da179aa7ac6a90d4e2aeaa79c30905160dbaa78c5e9270e178aa77c5cf04d2171aa76c4d709a62b9a24dc109093553ae080849ca9d303ec9bd54e780a2013c0f354e5a3820dd22adc6a30ab5538e358925ca9c316b436193888d23083434854df82ba04faa6ec66d0a71536e9d0926324dd536621393e7299e14ec2f492db04c600b411e476b84aa1daaa6bc715260153560af8142a9a720c43f186768ab7156423b855aa9a3140c29854cf884e1b0c29854cd8f6220fc92e54cb874e49723cac5ed0ca649ba174c25901de02a417487370f29532692e861106ad531e171829aa98b1b0c2f1526f8c7a49ba23ec47d053d1a46a1482f90d21530e1348226a9831a5427f86d7297f114c20554bd8caa0e84a1954bba5fe0f6aa5cc2e307b552de13c8356a96b07f411e53ab8d4651fc9d583748fd31fa440854b382ca52c608481f6a95f471c92e54ad8f122062a55c307065152a63258497093e171c08286030c020212a53c4fd0a21529634a86dca9471aa41c186f4a943061c8f4549f881214528f3c50323cd52763fc87a506794e162ff93850bd1526e0e992daa933138c27680ff0991525e36486a4a92b06e4a1e5493862a083aa01c42d08520faca01549182be1b34a47c141291b046c08c86a4a917104c3a4c7c10e91522601681d1277d521e9b3871ea90b044409344a1a7a6181224cc4a10c3e1262a3fc30905160dd2a3dc43307ca04949aa83f4a8f3174c1195477805202e2a2ec0ed006e054409587510e7648eca25c00301551dfe2e9823308321f043bf53678eae1cc4098823103460a8c06c5351806e03c438f52c58b7e123c20550e181da00dc02481110e5d416631086310939131e0b180fb2535) (ReplayFast.packedGroup 6 0x5bf61de9544a6db0ee49b656fb8cce178ab7cc2df2cdd4b2638d814925915bde36096ecadeb0b7c32c867aade7010c02085ceade30eec40d56ef83da0e941ee56ed8cde0ef438953cf88d612729e3c3a3278d206e0bd93ce8c130dfc370839b05fa1adc304881b0de949ce93996eb8c561a92939c30524e55ba6af486a48c27184c3468356adcf11c42ab473d86961cf405556e58e321cd2b71c5eb067e1b72b5ad6b521e14dce1819372adc3110c39656df84ea531a39ec7a70e795b7614396db876e0dcab6cc34129715b5e35a85d4adab1a5c36e56d38c961722b68c34107b55b3e95793a0ad9b11743f556b7a836055cb5b431d86820c725c5c65717155b2e02980550bd15b26118877b8ef61d72b63c2df0cb20d6ca0a81a707bd5b164ce82db13655b0e55e82db148d5b0654c82db16055ad6b5a9108ad7f493425f54b9a7424a14a5c56bd8c96171ab5dd40702615ae608981268b97192c2e554b9871652e2b5bc44327954c5e0178031262d5ad61e7903686b70e7413e835aad670fc40538498a7930e6c9e456b18a061a92b57c64d2c55414e1e983d920a552ee1be94bb07015ab613082ccac7b0e7487b53cd86f658f23c7c6590f221f8c40293cd24dd175e159878f0bad5aae3d796a98f221f8c1598679279b08a49e656a784fa0b7ca5d8356ad4b199c35f85e4ad471eec3f756a19cca07147ba569f85c60f7ab4ec8b127915a6e142823b04115a66262845b0fd511ee23d867aad2f06d47415695805e063ab49c11f031d5a461db93fcad1f0e8c1ef568d9f9e06f47b2568b8c8e1faab44ce5d038a3daab43cf71038a3982b42cbaf05be2b4ab41ca1b2d030b7c4da567f9cc607147b9567dacfa3d9c0e28e58acfb06c40da8e3eacf73b140e28e2eacf3364c0e28daea52f195c94b56778aaa155c351863106e959d61bb86290c621c4c34a8558ace7123424a8632a7eb0ee49fa51358fc619ea81fd13521d60f5c81f5671aba20dd2b37c6590cf159b62fd8fa58d76179274fce9f20a206b47d2565d876e48d23cbc7970f6d2c4e589965d155556fe22195beacd70b8cae4c3872b9159a63138558accf48ac16782d72ccb0994b2a53e58bda31523f4c6370bda1e543f493e48fe31fc4407566384da0bd2589c2e305b62c4a051c0a3012a1272b30c051009e0792b2fc10b05e94a6694c86310aad597616f8a36a5530b3c95482d6acb705ec1b95659acb20e8c1d289b4acb3276c1d48ad2acaf18f414f565581fa0bd2b29c5cf29de087a947c671251d59461d394e2ac9f0a1c1db8376ac9b201c407564b84fa0bf411787a386720acc3c887a2ac9342b414b8e10ac8f17ac33c5235850e48d2991c65f05be4c8ab22c0cd098153960c694e4ac871ac48e384e924ba18448e645b98c7e1a9c2dc52738d460c1c9398558abb31964aec450ba96e53f42aa85570a1611dc01954b78a1211d42a95323845e4c8ca5b563986f618dcb1c87270701590632a838705c612f2b1fc38705b609d4320563d86820e6c89a563b86fe09f499092af239958e61068279298d58de1bf86f5105213a41d086b1239a18443c95635889a10a2950c2df254158ce1c6827505ba477432096318f1220ca3c9c79324b94f8ea5192af27c552de2f687a887030bec1c094b6a8fb0414a3e51fb8d4647eab0fc6392c3d14fe0aa853eaad710ccab5546d849251b2291c5ad0a45530628694c08eff10e43bf53858d2e4e129a5c0552695491e3589246ac3b0decb0e55fb81ca57eaaf3c0ed2bcd577631c95dcabb318e4aec468986fa1a22ad9c0eb2b6555f6076957caab30244aac4bd38ad22f4aa4ac0e5292943860a590e0a823192ca08562f889e1392a71c65529c514960b08524ac2310dcb0855fd82a657f2afac44f2be94b2e02892ca8543054c15055b581d656d2aadc0eb2ab5557e075955eaaa710fcaa95565888e5592a9fc14f2a7d549e1249526ac5b0544092543d81ca50f2263c26f098d51e61279478a927094ca4956178206585ab09c1612c25088e1348222a58b115c962562b872a47c2a10c0f9284155a61339568aac3114cab045df84c6177ab14c4710aa5589e36093daa8270924a09549b8232526aa1fc0e5287d58961328220a83b03aca0e541981ee50629eec63927b9208e0a48822903f097c40f551f84d62002a5ac25d2969178602385e0a99b03e4a8f4c0f8d7e303a9cac447272948f60fe923ca473111c91c522b808248aa923c3b1299a491ab11c37b05be5872b10c38905be4c6472d55e9860e57a2b0fc79329c558761ce94bb1049586e0fa81f3010950c6303860f28614aee13592baac33102c01580b8ac2f099417a561584ca087ab09c52b028114962928140ac23146c2538412ac1f51dc110560d8092053c396560b8d76178ab04c00f0185581e25581c50189581633884c28447170c1115603807a1f0c396800907e958063148631099157fea328772abfb0c5409555fb890a50f2afcc2ab2a6957de0d395348423018c02f8210abeb010c0828491010a009420555f382ca042494d55f18e9e517aae1c1052b8547f613691fcabdf028c0508632abdb042427655eb862a54eaaf4c3050065579e25581b5287957960188220abc7190c22f8561090d4b2e0ae92caa7631bbc9d855e18cde0ef438655df830605fc93555dd85c64e84aedd2630cf5)) (q (ReplayFast.packedGroup 6 0x47442ba940793b20ee457c8949128e0db40c3973326e630945a58a870d525c028e8d5132b6e501c0c391d0a80f501cb34c5750ada281aa03d40713fe15c46085407aa8a11c434a9406ab6f544c4f595b70ae22f62adbd51313d656742ba8bccaa2713f435c9512a4a30634b3a86970d4659a2927c483095650f23fcc3d707a2457a3f9c0552b6d1e9633282fd07361adc117865d0fe61fe43d587250f4a490c928924ea3a347443139714af6b2094393963eae8f07b4bd7560980ce1cb43e087432c121052a4ed49d0bb15bae32f97b4add319b42645637889210b2939c2fb0d524aba359c6850de91976359865ca4bb1bb431584772dd1472e37696eb0ab11f9637685030d8249cc8e8468d8b5a1b0c21386692e8e1a942f4948d26b91a2e23980d309910d763f2835c8d0f1a2c34186870d1a472a8edc8252efa5be2382c6a72c6d1a0638286810d0a476a340d25d0d021c12a71c3b129c55ede31c86f4af6b0ebc921822f260e0acabd9c26904415ec6184828b06ed5c061a09700a53f1aa494f54af8d0252ba925cfa9035a3a8a32ec65d24955ebe1d291f4ac430e8cb1056b18dda5ac2bd6c041065554562709514af5705ec9b957a985c62622bd3cdcb07bd5e963a7871d00ae049abd1c5650ada2e1abd0c5650ada30627d0ce9b1f4206b482452c380964b0ab34d6690e25498e9319768a38306941ee436d86da470294fd3a1250a4a7ab9ac6e72e695e7e0ff828ea7970b9c39442b78cb24f2c02382b6ab970734ae54c1b8aea306abcec2751011501e0c385588e7b03b40f7873c85e304440a49406856f09f41bf82df26420bc415b5599ab324c929e5c2df0cb21b8431b85a306fe0e7413e9321106220a441987910fc61fac27487bb249e5054b7a96f906b60f6c1ef824f01d612942f9941b02ae4f2abcdc4d32de9544ea898712af2f07b49f6570b8d625c2ab80d7012741544e0be9668a9b319a4a6c4be1a4c249725e5c8310fc657622fcd5130bf129a6225842c93d35e5c5f08a6913d215d4959847117955e663919352ad2757bcb49579794d215ac4f45795820e0bd2bc8d3f928b5566693196f497af115cacc4a69af222f2c534973917c129a6534856517ad5e4e35c871525715e46534856d17ad5cbe171929697e3150427d86bd0a6248e42874a69ae5e29a45f8572fae5e15fcb918be0ae5f2f2cb97847117c229a4bc9572f94d22fc49599790a997081c18651e785be0f7a5f7c165010a112c22a84c097db1ac4a654a6994d21b04aa28bcb0e26189c2b3972f17c129a653481d90d822ef627d85410a692b7e1a0962094d35bdc56f8bed05be0e6405687092f2a2ef4bcc8bef0c725e6c8f38be12f3a5e5c41887910fc65bd426584d31796131405d95d704ea29a2bcec4670ace2f2abcdc55f02e62f82bcccbed0e2a02b2bcacbed015a5bdc56f82df2f2a18ec26b867b10221c8c0b98be10aba5e5c38a8beeaf2f2034534579597da195432c8bf12dee2b7abc9c56917e15e462b48be0af1f1ae438952c384924b0aa40c75b0ef25202bc6c089017d5e2e0a1813d0d7a5232bc4c4510086013c07e92baaf0f0f448a1412382aa044c091578582f6593abc1c3870d215b6e143817b2db54f061c793c0a76b0a1c9da57818812145abbfc1d505a15df63f187aeaef7044439756cfad9e4c32bbcc45f0fd55dde1ca86fe8bbb09242ee57258d425c92b03c0eb2c0d56ce04895b2aab303a4aac452582361492263c04f098d55a61009568a427484c042804f0981521e0259486ab9b0154ae655c1849e5702bbac1510e5d185e13e861724855dce1238232aee3115427256fb8d7e5beabb7c4cb0939485e38592170e1d5db632496f2aed7035c8fc57698cae134c33b57678ca619dababc0912ead48ce37586c10d4a14ec9198161291a04f2a20c11128815d963d5976384fa0d5a94bc63b252d5d8629984490a095d1e3619746aebf4acc30f91f0aebb18c4ba4575b8ad2310a3d6c7a10f595d661f3840aaeaf06e43af575589a619eaba9c4d70c7619eaba8c6550ced5d3e2af856314e90cf6025804906795b3632196cc9677135c59d574d88a21452ba4c6712e915d2e31882d08bbb07ec2ee8212ae93035c1685747884e14eaba2c2792e894d8e9b18556ae170bf41d8970aae8b195492357438e4e0a7aba0c66b29894abe1ab92af0df1587e32a961eae3318e43795401a80220ba1b9c1872e320dcab9fc279248d5cf6a468144ae770b34131936eae7305f4b73573782be0502b9ac27d2e515cce1c99676ae630e4cb2d568b88ba5a2ab97c17d23a15cb6b8a862725b15cae3d58380ae53199422e8806ae4f061423b8558ae4b16ac9158326abf303a4afc572382fa05cab90c6c10d495c7e34487808cc3191c330571d86461a9298dc1f726355c6e3d5861310114f4613a82db27a159de0c39676ae3318c42ac5717830e4782330c66108ba50cab80d2852e015c563608712ae27109c361866929e15c461d58d54ae1f0ddc34b8712ae1b035c166570ba86258daa64c63d24b13556331925c906f0e1c41b47ad8f5a20eca644cfb99f63552226c44d0a65141629a85330a0a10aa949c6eb0cde4a4ab84c46b25b15c1e75181c51f5159d61dd818d2ce95c161cf8356ae071b0429c536d86060e3c9b6570187164f1ab7fc59d22415aee08881492d75) (q (ReplayFast.packedGroup 6 0x2a8c2d68aa712de16c41128cff0c4618b4be885ed1a9e23aca8197d905a2354c4b786cf1a9654640ea81f6998b16ac55185ad154e25bc2d8822519fe5f442f689791a9d312e2d5896f0b62089448e897b1a3216ac4b785b1044a33fcbe882e31a4e25e44b78d430b5a16c41718d27103e16ac62586930b5e353c6a286dd089651ba4c3cb0d041a28da4bdc91d0b5625bc5b28a4b0b5a2da45b685ed05c6353c6938979afb2598a48ec8c50b5a24741a08b68923b16ac1a0839312f123ae2d685b104c60902462c8c511d6356448e897b12de188c31686a10b560f0c1e08979064e5c94be9977f2a6525e659c8a4b16ca4c343d7879596da1f8c3ca491d91d625bc6a0891d12f20d0447397e692f725bc1a08d40923b01440298cc491d7186c4bd8d1311d647c44c3838d07065fdc48e4d1392f6314e62988e714960df4bf38b3898a70e1c1bd88a12fce29ba4bdc96f12f31a8419448c58b5a2a9c4b786a1118a35041a08b69064e314cbe982e31a5523162d6897912f60df46bc478d8b5a16c415182450f1a0f0468d822f2c9623146ac837d154d23162d685b1054609143c683c11a3608bc4b78d4306822da4462839518a923162d685b1054609143c683c11a3616ac1178c4b2c76592a3c6cd13118a5f4c3c6822f0b5a16ac62586a10c5a0dd44b7838f16d22a9c68cc3411a2b083467f478d8d4218b4462837506f2344c16c85ad0b620a8c122896f0b5634541a08393071e292c5b48b6516de09d432f82b32ff61e32462c5ad0b620a8c122896f118a345468d83c506c6073c68c83d519b9231615185ad118a08bc4bc95de9a270a8c4b785ad1a26231411789793002062c1e297c71a5e53a41558c92b00316b411782a312de18b43508377078a600469383412f562da2c00c5ad045e0b6c5534d138b5a16c415182451a260a8c5894cc5998a0cd468c57e3afa634e2b25c9e9045e2b92691c6b50cbe0ebcb254d0f8102020c1a8496f9a1e348c4b792290d3e50ae36985109a47343c04080832ffa0d42687d8011a46343a9f2d8051af53646a158cea9a1f315c38b8d0f1b21348e4b7980908a24f94021931d30021a4c35086990b5a1c5c6c7854126964a9c69197e2b013600438b933eb00f03bc14991d6b00b361c2e98d1ea85733742e98cf4a7cb4c74c0085ad00aa25ec38b8d239a4636429bfc2670b6216ac110531d8b5a16c4a7c4d239a46174c6c0528f8316593a462c90112f608bc462496f8b6216aca15896e9af35f9c4f44d0f8b5616b49f2496f9a1e25ba69dc26b2cbd343e34f86d30a1d25be69d85ad0b6209ac12098010c5616ac2d78d911af2343c69185b5267e312c5d48167045e174c98e8b0d1b0228549bf896f251e10aa69dd8010b5636446bc8d0f1a7616d462682e31545062e0c4818b24d55fde31686a12fee0dd2be8cc4d2fa22db2bf3c62d0d425f9ac01c1d5240d26de56a83a5136d499e31686a10b6216bc4618ad5118a0e6c572926706ed600636a97ff8d3e1442bfec6a10b5616c41ca942caff71c8c99057f998c6337c1498cdaafef228c45095deafe35fc455657f584be49d2bf9c6a106560e5a5fbcaad06fa2fda6a2cd150ba63512bf8ca9d0abe34da248c49108155fbe34f8514afdb16b42d7852908595fae32185630ded5fa62d58a150c561a7c2b585531875545e1cb95df06ed4c760d192b526394afe35393a126420e24525496f8b5625bc4b6810b04d61a4c35086990b5a112495f92bb2a2e4d2a98cd31926415f9eaef8374a7cb4f9462757e58abe158c60357e38abe3102953c5b10b5e4a9a611c6530cae308a18dc2fb07060c6abf0c61b032e47c263dcd0f1a760a4c63d57df83a607da65ecd0f1aa60c5465e57dd84c649d2bedc6930d3e1a8434c81d3039e4d22becc5ab0b5a51ce03e9472afaf194ca6d52a7a9fa4a9aa84d50919e95f5638b86d8aa6754cc6728ce107a6337abe9c5ab0b625892a97ccf52a5e337abe8c20d15555f3e34f97cd88a21442b16c00b2c595f2e36d845925dd54c608b9530af931a4c2d585ad04c61b6c22c8604af8f350c69783d919cd5f1622a84eaa57b115495e57c3a03e3764149903a856b50f415a57c1a10e165c8d957bbaf7644c2bdfc0e301555ef689390bd0526387abddd18707a2421ab22c0cd2c8a04240f2540185b60b8c45c46f9a8021be2bdcc5410dad5c5e1bf86f6add33adc256919ea663015402893309213015402897171216242428186bd0a752426b8b890b2dd224742b78908add3015402796e9120e59a42b68908acd31b042819668add311c4b74579d8cda119c26457178aca15a4484891d2e2b1b0427d96689faf07b47eb57018cce1afcb655637a51e58dcbb5567585be5e9cb7a55838c8a5e72a89c0412b05501e22594710a5200bc2144de79bce37fc130823ca3a315bc2b48c2a906b09d441a51cb8d620e9c9854c27a3a2472ca038c272a2559a602880550a7556de4a489470065309eadb8c270ae65c5c4ff55b78aee309aa89d1cb23a2501c613856f0aee281a613ca1d0ae230d42ba9717184d501ea0391d0a6d34da40605407831a56028e8d1cb17ea15bc2bb857317b227ac8e98bcca39747448e583bb280e2f342b6972317b1501eb9c91cba39627ac2b8857517b247645e651cba6ae4744a03951310be216c0c3855b0d7259a428191caaa27) (ReplayFast.packedGroup 6 0x3a412c80c318ba05740e594b098bb124462f8c5d0e8f0524bbd40c381d2113c248804318c2030c62f95570e861d3c65340c398c2024412c80e90872042402380bb00a24b2c0ae9345021e3174397815318d648641338c6718ca0aac0fd80c328f21dd43a34c6f8922113c05d804318e631840488d1318de016c06087430e9e329c62f8051102e31ac0a98c5c98df124463a81091a5e0a8cbfa8c67056231bc4b78c611a26024462f875f8a9e14843af4c73881a1a4c311862b0d3e31cc2a981cb039e13243898c529a5f124405d804318c2344c04880c70e861d3c6538c5f00a24d14087812518b9344e08481bf037231bc4b78c5e98e704246954735881a114c39a80e501d231cc2488d0d18d11cd62d585af08a6102c23c840d0e6a1ce43a195bb18e604242488d0d18d2344c06281a31a571a7c68dc1f71a2b05942884d1385460aacbee8c6698e702ec68947358b5616bc229840b08f2103405d86230c561cd40d1943d1a2a31ca653d45b18b91cd63a785ab081a02ec34f85b10e6a002c04480911a26124463081930a22317436a81292f66329a39ac0bb081a1cd42d585af08a6102c23c80c30e821cdc0558d131a2b124468a4d19a40e4b1c0fb4d158e9e16ac22985ad0c0a4dd41348c6b18ca57f462e4d138c4618ac639c4c318e618b435085ab0b620644bf081972f660dd41968d631966340c68447358b5616bc229840b05465f7439a8d1f055634cc136862b0c36127408082ea9a1b16ac2d692ee8f7b042490347358212540c0fb44198b5616b42d78ced089e12442058c6308f200dc04480e5015650f439c873503461cfc06182a308325f7466e82ab25de337a20cc74f0f7a011c67a84391946516c660841919c2054c12d872c88334c7467a8439081a364420c851929a9342e685858f19e5342e2c797ef0c56103431180bb0996130c67e862d0d4216ac2d881912fc2065c1ba8d69196e50b42d585b1044a342c681c317165a2d341c28a3e99ff1a7c2d585af2f9a102a67ec62b0b56186c2d7849d2f9e102a248c5ab0b5e113c2484c5383161a4c34f85ad247214ec97092dc989f0574ac74c4b895612b46bd4beba88a02a24bbc95b0abe25da454c33711510afe12f82bf24e92ec61498bad811603bc054487380720a4c054946b10e600343b9872896d31d34a2d4b65811202a2594c2c12aa12c5624180b09203044c4804b0d862e049a560c1d103ed2a9e025824f0e5126dea078b26930f059436e4979801a02a24b7c15d2fbd24060a881268f2b0a5ca09478d849a0cd411845b982f249aa193c3a71585062e3c683270b720e644808795136e25bc1d288c5031627224b7c6230c5a16b49028d03059d1e562dc832712de1e341cd8b3906821e524b7c5b9073218b4350924492030c9c1d185b88f1b0c9c2dc83a30f1a16e41cc9267136d23ae2a086dc8f1b16e41cc86230c5a16b458692050f1923161d2839b13dd1e5653785ab17d625bc2d882251a2a2ce20c5c62d0d4216e41cc8377064e25bc1d287951a32228c4d088a103151e562d5896d0f2a28523c6d7d3059d0c9e4758bb30b720e643c688ff120225bc52f97d3071625e42d58ba912de1a8419388c492f35f4c31686a10656545a475c78d12f223ac3c697d314be16e42d58ba912de353c68683c7041a2b046b648eb8b5a2eb42d5898717511e362d68bad0b562ea42dc896f0f1a261c6a783cd1a711e362dc83990c4618b447582cf15aa23fc48085b9073218b4350880307520ddc0c589dc8b7316ac3c68ba9154e2ecc2dc85eb0d4e16b45d68a5f2fae2ec2553caa70b721e342d58ba90b62297cbd9897916522c5467e4b298f1a297c1718bb0954f16e43c689010b562ea44b786a10b62297cbd983271652314c98245b98b5a1e345d685ab175216e44c3c5ed176116e63c688ff0b562ea46ba85b91766297c4c38aa71a1a2c561068ac1872a2ca2553c5ab0b625f4c1128391189e0f024c3c96f1a9e1e3448086a11ada314c1e997e3064d16e63c685ab1752261c1bc932110624bd42dc820b0b562ea44b786a12a1e475459449878f1a23fc4808d6d06fe5f9c5bf48c5a60a2ca23c6c8c50f1a25bc34985ab0b5a5f2c36c491d8b5a16c412f82408f2b344c0298794918b247438b47958c4618b41db92c11a251e3648e88c512de188c34f862d0d4216c42d7878d2676261c67f8ac1154e1e541e18b1518960b4258ac96f0b5a4814bf94795918a261c58a85ab0b5a0e3c5258b6916ca4afc3ca88309a271a849474ac1923a17ac38b8ac099ff5eb44734cc58256013421c93ba989f18b4311933b0d3e1a842d685b10b5e313a58ac91d130e2dbc4c2862d0c461e3499d88c50d3e1a842d685b10b5e0e3c58a8c4fa40a0b4416783c3189703440ee81db282d2c5648e898716de2c364b786a10655261e48e896f0b5616c41878987189e089468c8aac930f25bc48e878d130e188c354862d267623141bc83411a862c34990882f10661e643dd942923ea08340f488a1254e5fc2586c5ab17d60edcbf44ac192de1a4c36c4aa78c4618b416788eb1ae9261e1a9830f123a0e5c462497b84f24aba3c6c78d118a25ec1c78a370b562c344b785b1044a3464560497b8f1a247458a85ab161a1a9c57296cf146d247646283950f1a25bc2d585b1044a24746a18cff12f6261c6258cc50b56))))) (q (q (q (ReplayFast.packedGroup 6 0x353215fd7ef2ffe11442488d0d0d32363463a85f9015e010c02782bf2a623484a838cca8d331644057469381324fe4acf45f9815e164465b4491815e165c05797ef092216446c245b9886a48ea26fc43924751066ae38728876358b4055418b82261cba061c26f253502bebf780af01865ffc07d8165031607da1bac0930136067a0c5c04f00864a9c34986230c5a16c42d781d503a207342dc8b490e2600cc9978c528187106405780c32fde0dd42fc84df0086062c02a8447103e1f64248873486eb1a7c68a418b89be31fc0fb81a3031601b4028805312ee320464497fd041e0cd41a88c8c8317137c0fb8c9b00861a4c311862b0d3e18b435086990fb2320c1ba81972fb64d249a28c9306ee04ec38984c90a9e062c5e9857307625e8c60643759906325464d8cff0086188c315869f0c5a1a846488375033e124405a8c99098649ac09081d319260d542a784a7178d17e6315869f0aa5137e2d585af00fa21ca20cc4df083102bebf784190186321405784df8d3e049e3678510815f17e466d8127015e0afc66e81fb0b5a312c6c88cf519d610e407f8491009e010c315869f0d421444bc495050656154c0cc84df16b2026c2b295c0815f113c24885f919b61a7cbfc80af0a21049e67a8ced0886328c0938c6301e2226457a815302aa3384bc48cf095eb17e466d82bf19ba07ec0258cf504aa00ec02187290e9a2bd4a2f8cce95eb0afc66e80fd009e16c42d7809b2a6200cc660810f290e0cdc5948ce6913333b40938c6301e2328c67a84430bf2336c12a804f008654bcbfc8899033254c43a38cc0824f328c093815302aa33843698cf0824f013c2d785b10086024c019810f194633b467a85f919b6095434f8c1f01ee337c15f8cdd03f6316c15182c1161a3174093874b0e6251e457a8cea98bb547ca824b0d99ce336c15f8cdd03f6043c04980f919461a7c3508cc102420cdc0ca936719ca1d2c5864c5b809e16bc2d88043012600cc07c869f0d42533406c8c5b09be048262dc6230c5616b409d96be983f33d42fc8cdb04aa33b42218c1f009e16bc2d88043012600cc087872f1945307e34f804d009233ac6608af5888e5fb428845f999ea013c315861b15ea4dfc670825b19465f4c67f803902a6127407c8c1f19e211446768cdf01ee54bc67a8443008616b42a08549249a0214675825d009a36442fc4c1f8d2614f436e4af5809e010c34f844f01fe2bd4133808502ce144257ac5ad189633ac21c849118c600dc2d585b119c25f4c112922b19be0c3c66e80ef1946054c095874d154d1066061841919f102be65185ab0b5e102c23c8c6300862bd43a8873b0ee202c405780ef001a337ca49978919c12bd6651804f28b63304a98819890e7102c315861b021253aa2dcc5b10b5e013c0498c1e88335fbc02186930c561a7c31686a10b5a16c42d78af508a2059491485b90832042424885410db2493427581f70aa625dc04287d9069a067c997839700660ddc43997da989712dc91c44198b72106260fc03316931a7c35081d1039a0482439c04f0d3e1a840fb87d903a2048220cc62b0c4616b42a096bf083116e6311862b0b5a21cc2dc85412d7d21ce36a84511a1a124408481650d4216ac2d68541249a18141238269065621cc5608ccd0d420cac6c08c7b197a14845204af5afde4cfc57a84c7193d2bd634986da90e731fc62d8c8d1916321c0a995fd062a03bc9fc8872950b042427549778b5a013c0298c95193a326c64485d312ed106630d8cff0c56127434986d9193e0594080845100864864311862d2f1210622dcc61b19fe18ac24e84510c4618b42d585ad0daa4bbcbe48c9f083350dca6681d5059d030ebf780c308325fbc2dc85ad094648e462545b98b725fba4a2c14928811f6626f81f68b73113c0849592883316b42519239095a33aa061d7ef0b5616bc061841919d6111c20584790b7212446798c63287a071466097ed0b1a33c22dcc5ad247202ec311862b09891066bf785ab0b5e10642278491081611e42dc8c71287a068c08487d9198e05740fb47d9ab761ce43a7945b196116e62278491021202ec02185b90e6b0154349869f0d421a6428897ed269116e602a8d2b09bf05dc2dc441981765fbc311862b0b5a1064bf784df017618ac31184c30b5618b435085b119fa32c4bd98191032e5f8468292091abe0dd468144df8e6a02ec311862b0c5a1a842d585ad103e130c6bf8cfd19fe11e40c881972fc2334c6af83750fb2137c61089e9070a2a123eccc1f15060e145e444df888603ac2f684df0fb21cfc0e0941a923b1cec054481f8c4618ac2d684188e6b02ec311862b0b5a35ec20cc4c52471030ebf78d0b08321cd40618d87087218ac20686230176130c31685ad103e35cc4a2891d27ca347c16b82b115ed25166b98d870176188c31685ab0b5a34cc16982ad15ea2bdc2f68af8903f32cc31586230176130c35085ad0b62317440f93e5128a351cbe98d0906560c545a449458b5a251402197cf102d31766c38047017634cc657825918ba317c6c181550e8e1cbc664810f03a64dda62fc1630c5616ac30d85af08a2317a62ecd8704b218ac2d5861b0b5e3174228816518bf102c24e874702025f7c6644c5d8d261b72061c69f0b5616bc2278109081611e4061943d0346346a061c491008e31dc21c8c6f18d2) (ReplayFast.packedGroup 6 0x261435c89690c6e213c00d807500ee0064302866729e217ac43888fb109e22fc4a88985003a5be440887ab006a1b44967403590e2213c45f801700820cbc98a97ac803b007402180772a7210a200cc87111f601d4427801b047a22fc4a889852d4a25d42f6822f2195005e438884f003601d415b803f055e17ac00b897d1266172c4b485ed161a25d200bc03f002e01cc490892d109e22b431c80190069005e15785eb109e01cc01a85cb111a005c44b886d1106006672d88310fc65e6a00bc0350d52213c0398017117222bc32b84d32bb9005e37082af0bd6172c4468035071a005c32c86a900e65774b1984d31285005e13a82af0bd6172c427807100ea0bcc00b807301ba00d400c801b003a0104adb89670cca500410689771cd2118c05e895d23d6216a157c03f006a01041578319125a225c3c291df12cd0c66157803f006a21c402082ef126622743c291df12d10bbe5e58e5a855f213c039803510e222fc45c88af0c72498c72d423f922217b4486403f80e6213c01f88af128e1964438894b0c8600d472d82df10621f8c26b867a807f00fc42788b90cae00d443888bf0d521344aee886c807f08fc2678071109e01d4177807700e611e4273801701ba00d401f831905ba0abc14984af1b310c66323827500e2213c03a82ef0cca117403b807308f2139c01a8871008234d478a90931a620c6418b88092d162044418867b0dea25f211fc871112e08fc44e44af909e00fc00d80411b4e377c6f883150556379a157c87112fa190c01a86a90dc21994038807700e611e427382b7002e213c06e803f0082010c68390af1cda377c05e848510b64c9441888292d9a5cd41578913077642aa153c63b055a0abc94b9729101d08fe268863b00e201dc039847909ce00d402080430dc21aa411f86f50de60a9c24290af062e3cd2153c03f0082369c18b8dde847f134431d866508ba01c403b807308f2139c15b8017109e037400d8075106220a43eb87e30cf619dc2f582a7095e325c20697292df60a9411f8e7a854f134431d884f003601d415382ab2e5208f468e48458d525c62039c073056f25444c08871130a213c46180351cb620c43f195d90bd6010402182b70b9a25b215bc951109e230c43889851cb620c43c3963f114101ce15b8c7500e5202e35c8538856f01cc4279401112d06ce0d981c31ec901ce01a8871109e01cc038807505e60adc45f897d10160d4447d8341074643ac1dd9623122d202e15b8871109e218c00b807101b201d4179803500e601040fb81ed1dc6395c80781c5062a3d944059028856f00d41c486b9056e18e472d88330f7622941ed83df0682231c0f68844918f19b44278539114e4f8c47648a58cda210e1cc978e856f1ae401a83890d52213c45c88432c3a0adc48983a929ba216a421c035068223da15bc3db26321edcbcc8c5e806b213c452884312a2239c46988c7074601d400d823d0cda068c46f82df10e2238401a86b929ba23241bf82b718e6236cb3688dc91a7010c46995390ada2352421c84311ae15d446948d7908615ac2b888d723b22352586c23d2d4924e604492e690e3213c038807505e6213c438940112722c3401f804118ef440c6fc8297213521c644b8b0d0082213c436893905be440c78e909b062e5ddc43849398e2a24e2586c395161931d6427940105be21b2639c27d2dd531c632c96aa98df1aac9ef4b0d92721c5435c807526565db403b860512721c549d1462b8c5644ec18b8f2492732544bb6896d109e230c038807711424be416d8c6f161a083447396af23e624e427683c11006260426b910498df2544450976d12da213c46183950726239cbda891a961b254442788c311420b6c97c804121220df41c3891b161a239a635c5b5211d31a602080432de6173431a964698cf120c8874c659e32166c78b462b862218aa2e5c0410086172a631c56309ae46ca340c3850d012d2617c8b4898c312b4a1e4c5f92ce173c4964c5d874e0b8c8e496508b9f0104021864b0b9d316e32a867898a719549374b598b3a19ea3a3c0490e8d2ca632a926f24c259424a8c0432a724bec2b7856912a1213e59480432a72213c97d8950909f15a44274b298ade213a4b1c4d729a5213e02192fb109d255e594849e909f213c4b1884f008654e42b289569693168c969484f8d725bb442748538c6a18fc31c96f312cd213e5a480432a72213c5ac856510a5312e31c86f6983f06f471d4c0d80864c4cbd64bd38d2a14525a4c6b927b62d225acc04325f52d2602192fb0032005c0d1818f00e601c498d4b2988ce13aa586c39123e5223631f8645111925ee322897a95eb02240728beb2f1925de2d188070f02190244cc19323ca1c5a3ecc0ff0fb121ce2239758903f0624185964e8fb3112425b84e68e6b51241504699837e54d2349c3ad073e2b92315c3151e55017e02f805d0efa17da30dc3e508250afeb648130815f02bc15f97ff03d21a6469b86d31b1d17e621c945c87631cdc3a683b0892306b4a1e42bf89225fbc67f8479015e17e434c8c7501da186c6be82bf0d26335230dd7ef2ffe124463a861b19fe18ac24e847908a216b491c8c4b2fda128c64d8ccb038a50f215fc0af2fde5ffc248869918ea03b42288cff1a1a36342fc8151007211e421c82bf193656ec39c873720ba2a9c12d8d21263a)) (q (ReplayFast.packedGroup 6 0x33d61d386b106fe0bf4461943119e720a4b8b4cf185c618e432a8c5b29b652bc4074ced81024f0a675c26904de0caa489c63b09ae5d9a323c64724b110f621e83f6800f5d3428840058012001c0028003122651a2673c0e5285d339601b80ef2475338631d87e308f61faa66ec0f12b3d336e0df8af4916b0e0c45a4cd58e2a4c0a669c115037205ba667c2e305b62bb22d5c5ab0d490afe41987bb10621f8c16f95d92dc60f6a005c24b29021d0c05f800b001a0afa666cc752d59332e25580c499931aec9cf4cc78d7617f44154cc184f21954171971f2cad32f613e837f0cb20b7c31c96a90f5e20c4bb18cb78d0a5eda46bc39d0abe0dfc1594137826e47b4ac64687812e02e21adc45709d90ace343827d0dc218e432c82df0dee20c441488330f221f8c3f584e90f76575c15996f52df20d6c46b83df07b603ac252824f2d6d32ce1d28cb183da0f7a657c2dd2cdd329e3729778880b042ca7f840509d5328e65190710b3241b2651c59b0b3e466a64fc03700760b8c14c4c9d84ce0d42499c38f1265321ea5b8c8699370e74b534c99ae96581264bc7150dfd325601881ff2ce6102a649c3352d7532460af8c8d83a65e2a645d2e517593226a9383170ee21d444764017802e4af23f2c0170fc9321e00b925c990b005cb0d47f3802e1fca1b6c01706d92fbe00b8bee9907005c909450b802e142a640c01729c931fe00b92ca98f7005caf44c75802e4aea634c0172b99319e00b91c298bf005ca7e4c0d802e47f25ebc01727592f2e00b93aa961b005ca54455b802e156a4c2c017268d260600b92a292fb005c8454977802e4d224bac01725a1205e00b881692e3005c8fd496d802e49fa234c01708d125a600b928092cf005c90c495d802e487a019c0170065021600b808492a325444ae9123090244424aec48518cd25466fa8df108fe37b24a5c2931205251e0a688be9287382c14990a89267005cbf393b0925b1bacb9049218d3e1a5434d973c9237005c22a92b0922f0534098491380725e92488c6432b3116e602685b8876303b41d8490d870649ca481c03b2585234e31b88d290e3013443848ff8dde4ed2382c63f0e090c6e354831a918b0e9c46248fb81f6600a47bc4672a2923b60a4948491cf044ca9547df81fe1f7a30dc4330c3501de2398076807f112c01f48e181ce57da46fc3bb24a12376072978c91b70734a7448d787665b1a46ac4392b81234e32992a08d871b0ca6c48c98c7a531a463c3a32645230e1d39642917f00f4ab548b986fa52423bfc24f0efd22de00b845904da4b4200cc4812c061ce40558003001e00622dcc0f50b7121b60e2814902221484436951c916b1c8c3d582fb2946183c1ab462d8c5a0dda435c04f00aa130443548af8726574a456c4fb0a821442453c6190c3e130a435c8a7129e15d443548ab82220524a3d48a78ae615dc42648a58c9258aa450c06b00d207da433c8550abe219a44ec9650ace253a021c01700aa10a493f8042912f03ec903488d852a2eb2441c5730ace284243ec01717ad21c621c82f2883300dc20c486d8e8a1f3c060800f0825218e088953e90b718dc31c8ba690a7094415495b8909f0f9421983f68e5700dc078872a90130f94ac2471f806e039438f47df896e036a3ebc4fb0d7a4bda3c2c0170d2a1b5c16a826f27511a2e06b8671076e4df2332c0170ce21b0c21385e92ed61a2c11d927f268e04ec29d460b81da567a2edc43b0886462a2e7c039006e36822e5c09b0c15154635e97b889cf18f4b6f44af84f20df4b82447d88fa418c1e6904888fb0f64bc3438d82be5e2a18cc1d926f10bce01d93fa859f0c1c19642b782ba0abe08b95a2847f053c0994077851203540524075850e0b3a039c7df09d21542038c017010a4aeca3a40438852171421685db0989010600b805125d500fe2949471005e10b201ac3332a51007613c97432485006e00b832929561a8c9514019807a120421d9380802f00d442780410086005c45588a7003222d42e6801d10da22e498685fb0f5e22dc3f1865318d1006601a884f002e22ac45380190d4e5b3c4364017803600741ce801906fe09f400b8853055e1bd4342976309d21ed403983da8037006c01a887c803700d400d839d074623b200dc071109e006401f8035003601d403b890d0d4e08f4489865929b617acb52823e80ef01c413a82db00320e2c03b82af2642259a157c017105220cc27487bb06ae0f6c17b833f2f5901de13a80190716191400b807729721bd419f88292f5a13a417b835680ef00641c580170d0a5a9c039c33f181901c6039839d00e101ce02080430b9a17ac2e7827505b600641c58645006a1b8448989030cb231a4a6d88110d061c8c3c1958308fa1bda038c019071601c403996cf11ed01ce02080430b9a17ac34297630f5e17ec3fb88f70f5225c2038c041008617342f582db00320e2c038403f806a00644a8884f0082010c461891b06fe0e7445082db007e25b42e689810bd601c632c8c6929b620443429764807f006401a89511236213c461963b11fd00d69888016803b213ca008c75112d006600b8041261e21c448b801906fa227200cc01d10e2245c47d8075109e006c11e88bf12a2261463989752d4a17ec00c897c803b21c442788bf05b6227200cc871109e22fc16f884f00e201d4179887112a2) (q (ReplayFast.packedGroup 6 0x353c3758ce71aa20574bc54d519b722eb47ae4ce783a607546dc8f5d19ce39226a7c3c303a61c5c7e64cdb88420f4c7d34cb98fb61442646ccb919763d8c768498784620c3c4c3815302561d2c39f82df05ce0f341e98faf1aee35d48ae815d1582064cbc58ea91ffa068ca9a498780a60b6465d8ed11e6205745608e37055a10840cb81931b563b6c66d82931e06097490294b5064648ac90a94e10b8e101c64281428843057402994ab065e04f40a0825d240a52d40fa974108420212118d3c105b20c3c4908c8d1a9e3c94868945b0e961d4439f873b046245046a883bf05460b8c4c381970326380c5d68ff4930f3c94a2d874b0e7e0ca434b8987021203ec8a896071d31261e4c381f69aa3073c0ea8ff52ab23a62118c33704625aec89d81bb03263fd26a7cc8d05b22484187814d1a9e516c3a987a705c60b9c1e98d51066a0d2a6a8d0d3032e064c6f48fe3011635f26a7cc8d029a0b644908f0b066a0b8c16f82e707a63cac0cb81931b563b6c04580a90e7206f4a404231a8b61d2c398833705525aec11881bb001a3fd40c88e03052a03bc6be4c8d9a9e32e465d8f251da205741e68c8d1e61353e9e0830f1aa23d5c6a74d5185ce0b8c18783cd02a60f4c095874b0ea21cfc39d8f831aa23e9c0cb81931b7250bc7ae4d5182ba35440e986b911d6050a7c1d3c1200e3e0c7d790710785401e80381d30785401e0ae90d91aee35d4803978aa1170fcc0944ac182ba03ec56050718346073c0ea8f5d2bf239226a8c15d0dd643646ba8d51200f068c0e881cb1d5257e47fe4d51828604f436083072711353e6a78d5122823e7c7b1c15d03a60f0c0a1813d0d8252327abc2e307920b9c89d81970326380c7fa942f02263b9e39c874f02512ef677987471ee916862348b0c831716849ea400982a202640c5875100121f141fa4b5196a22ef273dc823280a516a736c0a50065393637586e90e2d306e2b58c1a9bdb2f9c1cd8ba29bcf11fcaa04de3895256d43a4861a9bbf0f4c77349219242377c12c824b21a1377e49090c5049e43ca490c24d04b6095c865452f8a5e2482245c48b017136469aa884e9b1f011c25484352c1136360b087f29b0f096cb704d858356307e6c281c1183d361672681c51ead360e7628f611ece57ac7b14d8182960524771400b855a0cdc0054d7f8c4e0292253c435094e21b26bed791015135e67908f2907a63c525d8c1b91d1239b45d88d989a8f12b46a344819af21204713847f1c2512062408483232935ee03d83509af3464470f8485236529debde8a769ae712ac2538eae94ef449c70f8eb7230629dc8034d6d8e2a1ae437d86190e1535a612982572135358e24184a9292931de63b89439bc6250a6afc6e704fa1964b2696f48e4f09e41be930d0e4e23226acc3ff0065354e20085cc9a9b113c27646018d2e1b64300860301091ace1c282790c8a1acc1ab487d82c6042443e468184f21a026a5c04f002d351e072886c92f31b34ab484cc842b23b43a8873b0ee2085c10a805d12f135160ff821e9a8712a4ad987490829028604d80a105a535060b082610fe6090491f96130bc534e601c95229a6f170caf295609a670444ab34d2fa91a537a695c51f022214fa3c2c7850a213486335966c9a3f393c7e781ad1eb1347633884be9a0f00a46834d1b840a09024fed34b13fa10b268ac15302ae3b125c9cb931a2715a42b78a8c97272a742b28a948d5b1ac435686af17252c7658d856d163934365ee856517cd342e07e80849a1334246d380ef1e29342607880f71b45078ea7381e703c603ec0424d07804e0c32682c05304c6021267ac1db0989319e100822495ef196432b865315ed305630f8619009e01542644b518ad215bc5a84bbd96be15945aa4aa38d7a2ef254fd3e9152f135c2698bb4951f3fc480386752015282e06b9214940b28142bb85710ad630ba502ca05142215945054a058ade15a4502444d8d7a1132541ceb711ba387a226c44d0dad29de1568cda86731ac419c4a678aea15c460a4a5794ae280c2b68a0a94af15dc2b9856f13f5291697092de945f008c14749fd805e00c418649998ae615a42bb89fc85930b249a0863287230c0c1c8967088ef061cac043838d520e0cb85447588ea11dc01948d7857e235c55148b191620d62499d40d1f61235e2b788ad151d22460be8556911f0bec1bd83569117158c67a42bf953e2244056871515420afc1bc837f0712299c4998c67152d0afe54f888b14ce295c54786b927b628bc056871515424f742a0888f152e157c37b8831057e1f8c1cc96f52b3a134c541488f91be4e9c4cc8a77075207b4522488b953e02b438a8aa10d72222c51796ed133215ac54b8d050ae22a3a445c88b111e0e7446b82b31a0e2a5a52bca57152e237c2b8899894af2a7c056871515424f7435c855f0ace1bdc54188291a16299c9ed8a2f1a12295a685ca9f015a1c54550855f0d72222c44788d700e628bcb7689989a131ae438a8a9f29ba2a844cc83a303da3da44994d078ac64e9c53b4d058a064e9c3eb85410a25291631d84d72ce924ce52288910d7224cc68284fb151d3416b78857d1331340eae794e299ff1ae4b76437180f20d420c4c30b03120dc267ec63b09ae19fa67cc23d04c2098c36c451390e6144a23dc65504f20b8c1d0837d0d123304a19880f08f5) (ReplayFast.packedGroup 6 0x1cec3b88dc3000a4f8469c88dd015211e42f885f328ca021c27184ed042e235c119818f00f603fc735821b2a8a550c73b4dc38b2238026e0cf230b223b9210ac7470be608526cdc0af0e2e1bac35c811f1b35061605786eb0d72047c27e882d030a58a427184eb00d226026cdc4cd1b86339e8208ea11ecd247637580af2a1614543518d770655000e0aa8445025634e43a8800312391f0e07980ef1b910fd633a82d91c3e45bc4468a8e80031f0c1fa8153061e04ac3a887710e761d2c39f80a10cea0b646cd8e0f02ca0b8c16f82e7079a0f4c72a8edd072a064c0008a8f285e387a000c0af061e393438b86b9115a339c0588bad0152400c00084851fba3b6c8004ce79c36339c6e04edd833e456c70381cf015207dc044940a9cab065c0c8810122b63fe40fb81d5034654d474e4d9b8f860fd40a9830f02561d4439d874b0e7e042465281971b36383c22a816509da13ac0fb84790946068c17182df05ce0f3405880c51c2207546cf4d9b8f8632940c98197072a04241fa8153061e04ac3a8873b0e961cfc707871708aa0594aa586b909d607dc23c91e90946068cb76954503aa0b8c16f82e7018a28d451680b10abe366a677d58904611f0e1fa8153061e04ac3a887710e760f640508675015e1f0c907907919de383c72a81a11ba20e5407787170d720b8c05480b10002121480c90671db71434b8e4e558cea41e49078cb5072a065438b8fd50d7222b417182df19cf56042a78a2d151a5bb42b889968f870fd40a9830f02561d2c34783d9014233dc1ca8ce703320b9c187815302561d44707873b1caa14042868edb1bb2421c83584850f853b6e187815302561d44707873b04b2370c1718ea9015202c4001808908f23394aa5843f01fe3972754cdaf1b9a3a8621f87469cab054c187812b0ea21cec28a8e551bb20b8c05480b1011211e47548e669cab14540578153061e04ac3a887710e76096438b86b90a9222b4375971d0ed60b8c75080a90162022400084791caa3aa607f8d4c9d4336bc6e287471c4b17cc10b4e0fa8ae1b72673ccf7072a02bca8581050a2e145422a869b0d461a5427f84fb09da13ac19592e3094635dc9158717204e1714835955320e932d61e9904c8f870b8c058476b822e0502339c73728cd0fd6173876b015e028433a8e0f072a065c0c986731e8a3d246d38ed90e2e022c35c86dd0a8e22b465a86a309fe14341958f35087e1214aba87390f860fd41fd83e50b663cec91585c4996b1ae476c8cb52e3a1a9477e8307052608c46468eca8ce71dac7078193032e028412c86731b5a3b740458ce70d2a1b62673c0370212144428a800702ca353427581f708f2128c0d180ab287a1ce471c84b703a23d04769814d20b919ce3b581091c1e064c0cb839506f2028433993c10e2e1ae436e85490a8e22b4375954b03ee13ac97184672dfa55149a6839903aa5e7402a8e2509fe339c2e24e25a3d202bc35282f7060e2604052827305c60b7c46b8a25145a1a9c2af92ae9c1f1dac0508675194a0f4c7944ca586521a8c2888165000e145434b81092a1607dc27684eb033e073c8f295452fa91dae17383d901423bd433a8eed19ee0e5438b86b90dba151c6528ef1015e09643b586a30a0214341958eeb087e35dc6d084851b863b14024814d1c130b8c8eb4dc38e2e1ae41184d77820a13b427592e3016a19b424581ff12d235d603682208ed70f640508ef50cea3bb467b83950e2e1ae465280af2e3a1a9428a8edf060e542c1188da103323b14149814d05be0f343b58ee91dc21c240298d4f1a9a03fc717967b15e9353e1838515015e123caf7898099ef0ca43518cd6827f02bc38b86b90dba152445686eb027d336e34b823099af068463cd50b0a2910862c88f448143028421090470f1b16448ab442188420284187825718f204b40a682e305be0b9c1e683d9177a4184779945b0e961d4c39f87a706960cd4812878d1fb206f466b89450aca5604516478da10a516c3a8873b0e961cc40ca8dd7015202c4a3280870112120c3c68e6520f640940ed82cb01fe036266bc2a30596399407481b92a6931e6210839501420b64a8483d91eea33dc84487170d721b742a48541130f56240a0477383b24a0a210c0a10842411c1eb913a8843028482942318dba15242a0814081430c3c11880a11e4a10840cb81931c063fd48ab80ef0226022c09487510e76567caba84790906451c8a881091a991086792805306520cbc89d86970d4648f412e9205084232e42f18f9f1c060a540778d7d010e02240458c7b1d323fd421295ca8143261c12b8231061e02840cb8193015e336ca2d81110e961d443b1873b0ee20b8c17387470862339c2888c7928ca2eb43b98fdf19ae402c363971c98f314440578193032e0c3c63c8dc31c4a38a4363971d1bc200042a781bd02dd339e02986a30d2a13fc27d832b247a07f490294b512d2178c03b842899b736ac76d8f5101de0b8c646c115287102864c3823100a60ca4a55832f0d2e1a8c182923d04ba4814a5a85e3197202841658c8d28b61d4439d82e305ce0f4c7048b651d4132361e98f2a81430b640508cdb28b61d4439d82e3079a323265cc0071971336e1e68f308143028428a83e7006532367078bad1ff9261e11893c1061e261c646815302561d4439d8cdb072a065c0c980af05c6)))) (q (q (ReplayFast.packedGroup 6 0xc941878e370406038c07f84e114621f0c49c8db5128604ac3a88da50a2e36a42d988729273173c7628edf1dde36847798e2f009209541498445029e24e23e1c7c3061e054409587510ee21d2c39f8a31057e080c27080ff01c606142518001064a144428b84ff2a2216cc60a82590ee216547378e45836a06c47224e6f85c60b7c10b80c51cdd30562d984a3061e305417182df018a39c417282168f8700040c28325057e28c471b820301fe138403e831f0a22515c28b869b09fe13eca8885c90c3e18642d984a30f8609641879499269617441718ecd088a17dc3fe876d042e166c7804ecd8b223d2a721d34f1b7f0b7c0628ec09463080c03c8e371462066265dc0471c85080e101844f0a2d080e00082bf030a38dc76e94a7063e0c941c78395061e13b42338511015e515c28b81990d36123c51782031976250c09587511b6a420c7bb901f1bb203bca9e4db59bae03bc75d4cbb89da119c34d8a2f09f613fc9718479061e32ec25b8db499770c3c0a8812b0ea203cc01c84ed1dae36fc25a94030b8a5a4c91181e492973f3441191bb0a3e46a2101c4fb0a02515c276846708f2128c1878ef501e63b84027809b096e12e465d8969031e3b3444c820303b6252a517c7170cda0d341a786332d2657bc04296fd145d3b866d68ed3092238e276ec15f0a22066427d876a9c6f542c28b4e3381d203bc6c94da9928604ac3a887711d7609646d48747088a374c108901a9b5336bc7b08293042d32ee28084ff009e026c25b818f12d2178cb1b93bd04111f0e0798ed11b563c0c71b87c3052606b45f5cbeb2b190afe0008185063e0c9416c84e3288611e415f845502ce352c27580e3020a06643698e33197636a47bb97c31bb2366c7334da99b523b7209ac11102693b76187815102561d4436980e31dae3b6e01c82590bc2085491d90b51c2e17cc1084ed78b2246f265dc6d31b5232ec77a4e3382ce28c26d4c8ad1cd532ee07180af197632fe12c86d30d9a3b4c7a08cbf099a052c45f8f3899773b4465d8f3f1e06052c12888bf2b5a3cda518c8ad0ed50afe27192e308f200040c28325061e144428b850109f6113ca85939509d601e407181411c660004288850109f601e40a080e3064a0afc76f8ec51dde3684779825505260124222814f23ad0afe1ca851109f6145c9ca94571d9a36a438b96fb05c60b7c15f81ed0bda266cb768a309b533d3c2cd8f529297056476b859b1b523bfc4a58f089daf0f447974ecd9ea2166c7a64ebba03a3dd46eb8251052657fc3a34da5928600e412c821520de36947b64e7788721d1a6dac0f302a236d409582e30ea238a439d93e09cd74e542148e5587da1452719c0391c6609646da894302561d4410a906f1eda54f480b4db584b200e40a8812b05c61d4446b873b042a17cc9f087471b6938ce72a901d1eea41cc84082511c6539560a8812b05c60b943a8873b27c238567118e151b7238ce21b87469c0b5bb406e4e0182be1daa6e4d0650e8e3dda6e1d23b042a10fc8c64dc19f9a06b47604dbf84b2178410a923b088a468a6d2c4450e8d366e0448d7c982b06d42ca8eba92f331ec01981fd0659250e0aa81491ee105660a581591d99226622284391e791f0e71b80891b55132690e908120e610dc5de4185800202bc0c28109113235243e1845509da4b8c456810908aa13ac0cf82d909da481c0e7871102c6259cb86817d039a119c1a680850fe63054264849f0c4a25e458989431a251f0e08481630a22145c351844f0f863532437c2e305be21ba6a4c10902c6352422a84ed2a164b8c28a86a3065a50b413380230fb5352628885170d46113c1968267130f55dcae148998212481c4c3844f2a163534275819f1132073c67bc66d2f1d261e3698516830b00040d08105030a11540b38cd709da1a8c3e1d2e3065a50b4133802301090dd684483d722f506160d0819b012a570c28b40a18dd6261a00dc29311ad000600080a10cea0c3c0578185229e454c6a48f211c1e1f0c00d8395032e064c38b8dff1fe61ae40778113011604a43a8873b015255d414991451db6427a00dc0a10cea00040c28cf701c603a40778e951bfe013c1ba801b017133de0c28001014219d489c83291c1e1f0c0b28f2104b233dc6ff819f052a0f2489f81cf293607dc7cd80fb1afa022474a4cf786521a8c28a8697065e52ac70781651e4200e4187819102023fcc08988ad046204a47cd8751029208548a587f304ba55923e1c0a10cea00040c284dfa29e16448214215809a137a0c2c001061e061408482151e4e45646528197032638147fb80ef0226022c09487510e7602acaba84791a9a452210ac18502120004707845502ca552c27584792d5e128c10a8197032607dc38b81a30d7255144b781d50f86366c67b943d05c6394471f8c8d1d2d366e07480ef1b2d33de0cb8dbf1b66365c04884b08f873b5c6d28ec9292a38ca10acca5030b00040508259061e33dc0c290491e4e4564079815102561d4439d859b22aa115417182151c0a4f840548479011213b407f8e9a842b542c0828195229213b47fb843f08f200220c2ccf7072a02bc00080a104b24f041878e0f0e2e115435c8549115a1bac48e81990f86047c0c282e31b82370c6e48d9b06461dac80882151ecd370e16f82e304b20c3c0a881ed02561d2c3a8873f0e62) (ReplayFast.packedGroup 6 0x259c0fe84072859085e218843712ce55948ce40cd832e45b4080896f07924602058c16329f61442006c001000a058c008819303220034058867504b23d2470f916f01de0a541578fc30e8e35f421884390be602248cf82111d6e015485e80fb04ce0212058c30f1c523d5407791b5237a45ec241829501621ce43a788ed02523f3408795a2801b000436980cd001a19d400282b70322064c008851128ae145c27f850109f60b9c12c830f042e000ca2d87470ea2111421c873b1c32466405480552aca021c4bc40039f7a000c6db421784b2085c3a3844522d20a5470c42179b6e0a547d140cd801a096433a800500020adc0c8819300220b647948da7052a1b4c0c88da7006e3b2c6848f43088a583439c80a9011238d40e68896801b0004369800c8037136c3a3400d80020044002800d01ee033415b819103260c3c28884e109fe14043a8873b00360124088821706ea388c1fec2e52aa90dd607b8d7d0162021c24184d5030a1d1c12590e4842f03dc17095551c460a548b9401b81ee3e9c6dc82950991003606681910326058c1878d891c3a45b48d8801b01de0a547e0945b1afa1d44043800d01121cec3b888151d6a02c485d804f01f612141338085231e10c400383fd0e8e14044bc824b21bd03367a380458da63d442cc8f4c803702bc0e5978a800b004406682d9000a2a3c90880f3008a0004187801b0cea09647a4894b1202467c3a587510e7e1dc41ba8325217a1ffc7e187470be60b8c10b47ff8a520b7c1e888e123063adc0ee94d486eb00440668374803724e490840058022033490880f300020b641878b150ffe19d412c8f491c3e054409587510ee2068419290bd2f7a085c002801a8fff48441878375064a1ffa58ac011019a06541ba4939a36a16748de47ff81e638a47aa815105c60b940028d392bfe430a1bac375242113266dc8b151f910c66133832c819b01143698000808b1ffc000831903420c941c7851109f614040cc8517294e004416c830f069a0d3c0668939245e011433a906d1ede3bb46959076808b011475d84c8927303cc44c8675182a05444a5812b0ea23edc8cc953d2165033602a8447272a0214086809b019a063a3ffc3190a2213ec0cc8e0100010dd61ba867507ae45ba18ccbeb0cea0c6400880010a22145c27f850109f60d3c0a08c7d0ffe3dbc9179077022214fe28e853e8fff19d40cd8325069e31f41a68259061e05444a5812b0ea21ffc3b8893900aa111c92680850ba202dc0598873006616cc0fc85f70426111485b4c7d9dda30567a2859b1e852fae008889920f642042cc9084899322647794319832a025428884ff0a02061418c82590cea144427d94570a2e55940088001061e380426489390872252c7b78a3185ce1d1a4a5c03904b203cc0a88cc49273328c8cc43198022011428884fb28ae145cab28001061e380418c4899913216742cf91b6913346c42cd91ac89933bb41eb8f288633132418c803909c205443a882e507ae45b42dc916486330f5c795418580a625e2022c0f301ee41ea008c00105b20c3c0c283250022058c08481970326011422a86d312ce13b423c88990d9a0c6244cccd91a224bcc63e8d25011651b218cc0110212011422a84eb09da119c0008185240e058c4b380af032e0c7c16c84cd093e0d343108c852e9221ba022c1850022064c0cb81090002058c1928395061e1444a2b851709fe140427d844f0282259cab28d4d09d611e402282030e2e226448187510e760b9c12c8319057e567c7f0489984b222647698f4f1e0a36b4024814f300d080eaa288fb2f3901160848163089e259c187804509c21d2c3ab8939040603a40778d9c9273042490381a309d623ecaa287171295240e09588ed02aa3f1a18ccdbb1cee385a101c4e10ea21dc43a5873f063211e4101840b04a216cc10b953b052637a2270c12b11da05547e243198e961d4439f873b04060afc1288e14857f0a4c05842039ce23df47ef9559211901167688f4d1b563c0c7858f3f029e03bc14984371205006e2f98d3880230114000818504061b4c00d8ef5064a0b641878c1521120964733901f1bb25f0c074808901521ce43a7876f002204a2022c001030a080c0b384550da6006c77a8325020a542c49c89670a2a403434a84ff09f617141a68d4b1cce03a46e4401b8002061415f820302ce11543698325061e03cc0228a31007205440958751003603fc6a584b717d6091c10a8591234d006e518830f02a204ac3a88039008a0c640798001030a0afc10186d309460c7c19280af197e096476d85e1247610fc2f98da909c21b346da85cd1c26006c8584db5899a21cc30e85c89b53115427692e31b4b0b8c46b4cbf82a204ac3a5873f01e637046df4beb861e054409587510e7613b423c8e2921860a4c9f04a31808a0c640008185057e080c0b386d309460c9451880f31da63c1471c8dad035a02241498bea808b0c640798001030a0afc101816708aa1b4c251831f064a0c3c08281952a1602bc27689670a2a3bec23c869509fe13ec2e2834d010a352c0228cbf02a204ac3a587510e7e369412c8dc29b4b03cc7214cbf81e632fc0798ed11e063cdc79f814b04a222fa18cc00104061b4c49c82d903320c642c897ba982b059c518c34d1a9524e6028816708aa04143e1c34d0109080e15f8001030a)) (q (ReplayFast.packedGroup 6 0x5dc03480cb06eb25a40ff821b03fa0b44335947282ef021401197b30b820dd424c8c8302ed0dd64ab84ec84231a7c34a869b0cd60b844b480972bde0662003c29300065ddc00085eb06ea0de4003851507e208449a6886f0c7216dc6d28603293e57cc40a421185260004364800306ea001c28a8193032e4f041088d1900f6042407d8011060a0c8c9b082d907860b3453b923f0bbe0b4c31890592c0a35cc17184d714e1004619580111a6e1874317849c84230a4c00086c900064ccc1ba80070a2a0fc40c98165032e0de422c93c12eee17ac16c81f52bc2084447083070a4a0b8c43d8aad0ade2a4a43dc6390b6e235c3008909110221ec44588a28b6f4c8435385b691c31164682832b19d600442e195130c4a1282108c28903ea03446828d7f05a1001e14993c100060004003886f0d9233ec00882d511c24b3c27182df29da0842470c307130200340cc8179242d225e17182df14512236667974e90c7138c40acc631013333c362c2df144d14fe0bc8198800f000c9b0800682ef0b8c10884d709a629c2003c003000e4f040bb4523819e04320bbc3c308f90046364845919d6148c2d58604800f000414984592782000cbbb82d9015e1454003819902fa05e40bb854926661b24af08cfb292e1494008853f10e655bc362807b04c6353452287ffae1a507cb0246c599f6181433585e90c66488c23e453fa666180c2008c7b00d235346418a448a4b527c2928980800f1454057837500020a4c22c80032eee06542a493330d9233ec0038307028214fc29381e08d0f1a1c04b85e380d231ea29fd49f001a149603682e10c090ff6006852687eb44e46ff829507833c846ff8e951b363e6a1bac329052600041978269060a11641ba86050b861452167c2d9059d0dd613485fb04410b8633596ca85ab0f0423e42cfa13a0f5c1e990488527000c16a85108423454c1ec907c8007000436880010d9e000a093c631267500462df864e8007000c1ca80010bd6049c1918011000a170c28b40118006049c19180110dd6000436280cd072a0842022c5c1043601140194291809e02740ff8968842f48ac2fd9204842319bc27d82690bd6145c22985c3245612849ca96fd05c6235c8ea8a930ae2267a093d28b0655048e0a8894281634d3431c86f710621f5417182df144e28b426b95e2813f38b476a81ad1d850116144809f05a1004600183950e2d003618386a3016a2602003cceb065617ac2e184530442181464a866b000b4d348ea8da48007000419486a3024d000616c830f000200440068003151e001400386751e92387c08980ef02521d4439d83f5285e0c94bde4007861e38a47aa80ef022604a43a8873b285e223414990c3064a45ea002c011001a0b640018a8f000200140b1830f032e0404022867504b23d2401c811302521d443b880b11f860524091800704ce1fcc2f1919e800f45bc7a4832d000e42f2091c0450cea000c0088f4901623f0c024803904b2003416c8a8f061e46bc22282e7024502c618780450cea000c0088f49001a0b64547811302521d443b88005032e04040008051016208441338525197108468b78f49065a0b3c17090bc808b001408081970022003416c8003151e00040b1830f1eaa044c09487510ee21f140228211236a03dc8de8fcd0522099c3f991a9086a20243a391970496114410b4291a2f63d5419690c3000f1a8c1489527000e085e4b390e684230114187801100063d5400682d9151e044c09487510f8a1dc40028101032e00040b18051042246f410b837504ce1f6c6c68451235220248cb4375a2f63d5419682cf21860b8618282912a4e35048734217886210d421d804112ce46a48cb82670a52559416796128423004400191b4808b004400191b5237a16648dd4003842e01140028001001a0044187819f064a50ac1ba86d304b219d400182e1146211142f98e19042242da170c04904b20b646848ed91b4e3d0c77e8037088a053c1498c8a800709647658db71ef603bc1498002842f000436980050002085c0808197008a096433a81630022144428b86a3065a099c26482e107fa00e40a4945b0ea214fc8cc85e385ce085229fc111088a14fa1fec19702021444351832d04ce13840b18517099213ec7948f431e76147c1fe920689c35abcae9960e87fb3cec38b96fb2de2481461885d31e0d0b86000800502c6040428b81970a221a8c19682670992096433a800d00223b2c7ad8fbd1f6e00e40aa8445202a01343a693ca819b02bc3524045808a03340028001001a0c3c0cf832528560dd436980f707fa13843a8873b0bc61ffc3a3825105c23f7c5d68de08fff110426a8e2319ba40222f1cd511b720a4c7be43fd81ee36ac7a88ed11e063d34241804904a20a4c0a7844123ad0dd60b194fa808b00043698001000a00340668045042e04040cb80f702c60c3c28894570a2e1384351874b065a1d5c13384c907fa1ffc12585e306ea438a2f1d2070346218c86e923d0bc648123ffc11100921d1caaa843523410ff626480f71eba3f140898fb9009a0ff2264c055088e021210bc6d301610336006801100020c3c8028f47022604a43a8873b019a3874077888d285e45b41498325217503361738011000200140668fc1032e04040b186d31e8e1444a2b8517235a1a8c27d832d042e1d1c12590df06eb) (q (ReplayFast.packedGroup 6 0x34f487a8f1d226237e47f884cd02a6022c88a812b090a55043a8911f0e765efc3f9401185aa152436788ad00020c3c008824704c633ac136830721ea40ec78e90cd0282055c0958f9501671d4c19a85ee802302cc16a85490d9e11644568001061e18142e880110a2a1a8c280832b2f6648ac0fc80cb05da43d481d8f1d219a055c095824d0e961cc411a833502823e52065c2d50a92116405980110a2a1a8c19597b30046021407181ff005248ac27e85010c0a1b243678211072a0de49e088ad0bd619ac2f49667028239ac1cc84a3019e0b44b0b965f03321264240818f2bc2043415c8c0b170a032cba28bc08573145427e86a323aa5f9467888d680230b5422c80b30c0a17442a486cf042222b40578001061e14340088307060a0c8c0a082b9047a0bb486690f520763c7484d8f95049a511c0ab812b0e9a1dda15cc8ad000202bc16a85490a1a0044183814104220c1434e84590166181436486cf072a4f0418782e10572485c2858a048573181433581a306ea0ffc1f383e90c9e128431982b9058a43d478e8f952216127619996ba80231b3ca4b832b1a7a585cb2f801081670b5436486cf115a00042fd860301660bb42d98459015e0c3c69e90f51e3a054c09587510ee21f1424e8515222a1a8c427934b223d127669e85b3061e170c266909b1a360faea9d90cc8167180c16a85490d9e11644568001061e02cc28a86a309fe140427e832b04364d84502837583460fac019837501090fae028805300d20bd487a8f1d219a324c7ca40b38c060b542a486cf115a02bc00084010b7e10242e1832b0d3a02cc3378687033257bc24e8c7a8167170c1958603060a127463d860107d602cc0cc8c5f1409127603482f51a9a000a1f5cc7b0c020dd6059853e85ab08441ca8379278222b42f580af0002529c288851728ae1b6c34d86a309fe0fc42298ceb0656082c2e195612f6648ac302802303fe0b540f48c850e2e199c2f494030c6a0dd429183eb093a16ec3f787c70f12204c33c86110cb20a6c51a45238b6e235c291827905361e043c3878909d220c440c97b7195e1a1425789b08a472b745ef89e70abe4fb21bac20b2cce0e641ba83eb2f4e19e4308849d0b761f9c3f784e90f120d5c14d82fd14b912765508727174d0fae5f489ed16fa16ecb518cb286eb16dc46b837504f20a6c3c0878709d220c4359437597be2f542be89e685ab1444351832b0a2e170cbd981ff0052114c6758605245613fcab085010d36515c36d94a704220e549e088ad015e1c5c33385e92ce64e541f594030332123c0c78cf5181d084619783290d460c1428a85c32f65049e81d91310b3644b2022c67f0c0e19f2003d0f520760f3c8854005a23e3c747f8957f1f29000e81d91310b3a449a000c007000a000436a94a7069e09bc0019777061e144428b88ad0a02114c2638141008a4d3443787852a9a042463180c90abe389c75f8f532b764fe448140c985c60b7c5164045800a000436a8511069e22b40038517098e114c27f86a3294e1b2c137833f00065ddc16c8045298255842fd832d06f20e3c06495e10cde1c341cc81e9024e0b8c1ee899f14f629b454d87b50aba01ca093c63905c60f743db87232e9e1bda064d24d019234640848374819349340fa8d4d0f922914bae87fe808b145c22985110a021a8c20486050cd60b843c2954d02124164168922b0476483423480a512d1001e00280010daa145c1f894a700065ddc2f580c906f2001c9a686390089001e003800326c1032600280010daa145c108869f0d461a6c1a7826f0526032443780c2800f000cbbb800500021b54108851708a60fc435194a7069e09bc2f58007269a21bc31c808501920de4022c5b71b4a5e0402240c983420cb405b8d36800f000cbbb800500021b54108851708a614041a784fb02821a7c351869b294e1b2c13782d905260c9416a8007249a1814bc080c9148a19c429184bf024e030a064c5eb05b2132c6a684e301c603fc25186712e760e6408680c905c6032a064c63901925f92086cf531d7e389cad58fca81931954ba886ad17c1001e22984ff0d460b84b4d8007010a25a496280c902190b5634d86a30d3e1b5428b8293064a13eca538e3705aa530429385fb249a0dd62608a4485ab114c2048495000e4dd2149c45303420cb42e19375285a19ac64a4217820a261a108c00500021b5428841e188a60f9c43985fb085505de21a8d2a81972a6c2b48aac81634d34022c0b10ac62232003c6a32d360842002c00300020a4c22c80070d361a8c34a869f09fe140427d84fd0a1a0cac1948ceb0a9200140cb804510de0214084848109322022022c2d90196346403480fb140a19bc10b82d1008a5182065d5e1190a0b8c68988a2800b0a4c2a480070d460004675832b0a1a140434f869b08b24f0400197770bd6032c9a6886f010a00142e0821b0b4225a443180b3033257bc33682d481970a4c2a480070d460ca40008ceb0656143427e85010d3e1a6c22c93c100060b6406581770332078416c8d05010a013c1669361078505de0ca818f013600a400f9577021a5ecc2d085c109c619c4af740cb800e1a8c195829300020b64065819902ee078603480b301f20dd20bbc54919d611640428051009e0782065c0030526001c35183290a920004675832b0a1a116416c819502f2) (ReplayFast.packedGroup 6 0x352c04280e301fa0ff4258903320723d949188420896300042a385491a96013c04280fd0b8107fe8928215222d07960b381a1002200040f281ff0962000c18782ed05ea038c29185df0a460a8c18785e3061e05440958751007217846e085d108860bcc91d825b1f420c942ce90c08bc70544095874b0e7e2a0c2ce84d31c4e50fc75f45dfa0fa37647bb90871cce23b49fc95bc896307fc0f281670166000482b82ed054606649c6830f0962177c0d192268bbf0544095874b0e7e2a0c2ce97c0896338e46d68f530bbe3d220ffc1e52cbe000482b41e582ce06640598001061e22b42a4876b096207942f186ad03fd19fe81990391eca1086221874683cb12c40088167033206841ca80b30da622b42a480af0e2e1bac363811f0ed60e3c18782ed05ea0a8c03480e303ca0ae4300818f010e0fce210847f07e659e4b3f967d02a604ac3a8873b2b7a07147b7442182a204ac3a5873f069606d405f434b8b2e0d2a15cc4211b420ae477644218b2e108233ececb0b3a3b3a258c167033206841ca80b3115a152438b876b0a8e0004187965f0cfa19fc07186ad1cae371c7b280890962128c2568e6b20611ab6356868783621a1a356c15102561d2c3ab873f0d0e1a7e41185910ada3a34ac68df48d0f16447c8467faa961fccbce84ea8cfb3c642c88ee28c3b1d440a89127226637e47ca844300924384179825b21360c9487a46078136013c1c780af023e180e0c7860189fa321c2a945ef894639aa0ffce57206e371c81981ff1ec9178e78c8f151b463b8c71885df8906579a2e8ceb7035a3f0a23fc0391cb2397c71d8e6502a60124476825b08864eea1f9c3f308fe23b43a5873f199511fe6d7924f1ee50fce6e88f6f11ba0fcc476434b8b223aca15ccec51c5e3bc40ffc1c5249d07e60ab814b1d9107961de81e482cf02cc0088001100211fc0fc81ff02ce352c00141ff802207e429392e306ea0004059847f10020cac11081ff000603e4057950b08aa508427585150d3612ca0fcc001002202cc23f8801061e0d2c0b381f9064a000c08287f320763c748998e912136447c0a880e7057107e6059834b02ce0004008847f1002000c66b810508aa1a8c0fc80848697000400880b308fe20041a581950006002605980110002542c08284550a2a13b4351847925c60cac915903b1e3a44cc88a8ff11d22248421f80e7001111fe400847f072a1b4c38b8547123a100620085c18b22165c89145bfaaee02e404291e910ce5ad223fc6d306950b1678c8f151d8e3c4478982c508fe16ee29095488b43361468f453f9e32163c78a434b833602541a5452581ce3ada291cef51ea616747a44459a83a50647444401a06e163c81943fd9e323c542ce8ee286eb013c1fe434b865e0ca435183050a2a088497184010bc625f2059c01100020c3ca53851128ae1a8c28084fb0dba1b5c1a6834f028202cc1ca838f064a1c5c1ba81990696013c04d818f12d2076cb76978f181e090c314820886970c3c00080110a221404a2b86dd0dae0d341a784fb028202cc1c78325072a0dd40cc869b0a2e529c057834b0a46131c291830f08b21494071815102561d2c39f87510a7e44ac7c78df3212a3a2c15c81ad2b1a446425193948a7f166c7c890972a7a44ba292c44f1a9a13ac244848f145d148e81a8e571b8e3b8c7b2903924361114072874686970c3c00080110a221404a2b86dd069a0d3c27d814101660c941ba82ed2cbe0bd415180e30a4614944a1812b0ea21cec1a5873b0a7e166426b8dd52b76398a29fd2011ede54f480c452582a22264095874b0ea21cfc29285a11d623ef40d6853e8b4316742698eb9287e388229fceb111ba3862292c59f0b363efca9e90b88a47148c7768ef10b323bba291c5231e8616747a545238b3e166c7a243758a2e085ca8f837508b200e425080491b0223b43a884c7245e395c81c921b283a48ea263c4c72dfe44a2263c59f0b36448a250cf8f1f2216647c6445998ca3b8a1f5c4451a550dd602780f90a4e100c042434ba0fe39846e995bd20ed0c661f5909a85c30994135832a85ab0c6419440b38a221a8c28b81a103360cb40fc809501650b1671884ad1e25085e2278216857304ac43887508527395c0e28f64836706cc0d68f8884c703b40738d948423368c7188c611e2502ce059807d080625f20fcc02300d250b4086d2e312f902ce27f808512d202dc10d840a8023000400886d104de0d3c36a85170166131cbca88ad0a2214040a085170d460c3c7488f1d22623e54481874b0ea21d8c39d810d1fe2049e048854f19a504360c8920d1bf234dc065c4792b7502ce00886d50da2000409382ed0022000436886d5024e4d8400886d5294e22b450280110daa1444351869b0a2e02bc149951f033209bc17a8069069e529c2808453115a050419286cb02f225a4b4d82852696082452282bd2c8900464568001061e08441bc82d508b21b3c2a486c90022032c1838305064605040fc9795021a43d478e909b1f2a33e46b481532bfa02cc86641f980f6098c1368d19219a43d478e8f950346324a086c2a303d217acbca90f51e3a426c7ca8d690072054cafe87530f4e0d2c199833522160f7c86687b91a3648b41658d050fc6174488f8e9101c6363c02240cb842200440c9819705aa1b242a486cf015e00041878ceb2f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c2a3808500a624842034241890608f209fcdbd1b2a368c6f88def02260244845955a824305940c983950022000418781f700fa01a4071807702420d2c369813e82430e540088001061e0d2c18786d30e2e3934090850d12a208f47448e311d1e38f473f8e850886052412d8018847b00dc02395bb0e721d3c1f48ec71e2a3c6c786814d1b0d048636380af061e25dcb8e81211d1238c47478e3d1cfe39a41f4844319d21d42090c53f060a145436388ad061e0fa43a5873f025224840904129847a090415196fb0bde50fa090c12103821d2c39f83f30586559203bc16503ee37dc6fc86d3027e47fc12d821880870034001808300da01ec03f804300ee067c16a86a3060e07dc2768179130101de0018193001a010c03b807b01060004276944308f2128c03f807b03ee068c18782e1287a393c7188e8d0226022c09442e183460c3c6de8d951b4637d40898091025304a43a587630a9e05ba03bc07b00da020c17682e108fe1a8c1838193288613b403b8980808701fc006800300220004021819f05aa1a8c15784590a2911fe132826b065d11660cf824700fe01ec036830f03ee068c0bc8c7b07ce0d34197826504ba0864203c40704233c5478c84830421101e1f483f31cea38f4200cc931cfd0fce3a8803701ca0b1c0ff43e9a8b604ac1bac1531f090b1e3a587510e7e1cecac684d12b75010e02182c686972a3c78e811302521d4439d80fc86330d3436e42198432368a163c011043b0d3470741ff9f1a05240ff40fd9d22449c038d5bd2261010e0018193001a0044000830f008601c45478f1d224e3a446fc913102263b9cade407180fe01ec036808300e1010e03f807b000607dc0d18193072a091c006801100021c5c36988ad0d8e03f4021821d1d8e3c5478d8f191b4638c46848f0d0092110cade8037029a4b9210ec6eb048e020c057830f0242044c094874b0ea21cfc39d8219043a254428684cd2e3a0c1413882c31d12120c74642c381ca54d4ac682a30946091473596fa843b56ec66e8e88843336546fb8df11b6203ac21041219c9e3fbc7ac8fe91b7a039421040fd80fe01ec00181f701375bb4176400d8006065c008800d1a923292006c0030202065c004800d2d5e138405c832d003e1a8c65c400d80060024bca81010322065c0088001061e00345478f1d022604a43a5873f0166144428b86a30652058c90391271d2213240d1809a816705943f981f70346449c748809bab6a447a006c101032e1c5c35c800d0a22145c36e86a302c6026c203840328ee50b204dc0852aee008c05c92e32859003608081650da6151caa6832f2aee008c05c92e30441002600181010322065c0088001061e020c03682d50d46003428a96190b660874197826104d650ac5478f1d022604a43a887710631000e00880b301fa00240d08199072a000c04d81170432048215cc4b71cd508660cc81a1048e01ec041801100020c3c276944308f212e425b8219223e37e481d8f1d0bf244ca10cc3950e2e1b1c375978f03b6181a0ebc1d701da03d46f841d79b8e03c48194121802203f400481a1072a000c0cc809b022e02cc0eb80010a4602861ca811700da02bc38b86d31c9a02843518307060a0c8c4c08c7b0a2a09c46a983e907ce193cb7d82450cde0b1a08bc06d015e0bb413282e10d3a1a8c183898118f614546a983e90c9e0b0a001c0090166000c07e8117034200040219056822f00240cc8003022e03f4008826b19b60b82001c00901fa02cc00080030432048403d808309da510c23c8e911bf240ec7ca84a30921048607e800900060664176812105c1098e4b691f882431a7403d806d010613b4a218671024108660d08395033201ec0368083002202bcaa587170da6510c45686c70dd619b4090832b0d4a097410c96a50b9625a20f2c2631cae03946e341218d46353a001c0fd01660004090807f00f601b4041800300e30b8434b8070824303f412380110002048422c83fd0b8219fa090c00903420e5438b80b30d8e1b4c09082ec82cf135c26989f082430a8c05786eb0012066408f81a1071e03f40368011061e1804b76818f0572021c1f9812109ba37440728e5e824303b407a80e71b31002607e807f0012024c09081672b8653ec28a4167824203f4004837505c202cc00080030086059a090c0fd00120dd4293809302ce0654036812104320d34195412192d214540908d58814301b43698e4d0d8e0cac352821912d1010e1ca807f015e1c5c45680a08013000407e8167032a010c0f28003069a00220f2c0fd02ce0e5404180b30022079438b86d31239079600080430801027e7ed8e6703723dda021c0fd04be01ec03682e1001a02e4176801104ca020c35185152c3216cc043802b060a0c1c34b82a304d6059c0ca830f18f208c44568043013e079460f84b10e8611fc02d812b0ea21dc46c184dd1faa41e43af906c83cb0544095874b0e7e07b40f880bf0695027e04f85df03ca3bb22efc1f90cfa165c79d8ed90ebe3d1223fc0bf08fd12c63a7876f28b6360a0f2c58f1de1027e6c2809e82cf01ec03682d5001a25f207ec0b3002200040b381a10332079407e84b103ae5954291cf1d061e449c81d8f9501ea187447641d78136013c1c781172a9e075c29586028963597c82b40fd809e066400880010da622b42a485472a9e) (ReplayFast.packedGroup 6 0xd9c33a844304b63bdc3a38f788037101c00d83d91f25006e00d83d91e35006e12980f50035101e07a86750886101c2ce8f90880f094c3a383fc87d717241cb86190c420d7cb874323a4620c8c07b867509b62ef2191cee305af137433f4203a832080c33a8bbc812b1c542a4854700020b5c04a42e1815e0684191819885af585c13280fd03420b5c0cc42bb9a0e063a104d57d0e51043601d85b5087e543204ac7150d8e02540d0800105da4f6c1cb40958e2a15242a3800102060cbc15d819b012a2004036810d0a2a1a8c4b48209050a0bb2086c6cf0206000438a82bb021a151c363819b015e1bac08f850d2c32123424a82ed0cde0faa15dc2bb05c1100638f873f287d0fce91087471edd0fae37586a52526532c31943e98ba62c8a1b3c59d217d0d2e3b68212854f0124153432f80a6097c042432d8b6a270a195c4cb2442110c21a956520e50c96189831520250aee05786eb032a0bb429383970cde0aec9fa967326250c8e2668367072d0b5e132821f05da0e5caae82850cde0d8c16b430786c60e5a170c2ed10020e5c337825f050e0ee416b42c7858e3f9c0e18f58858f06fc0dc8f8885874e0c39c4219ab1a506c6de405d80ba0b8410c42af8b9255ba153c0471c750a4607880e51d6d090601c9520843b1a5c36d4211a2a60f3c8c14035837600d2101cee3204240e4127867e83ff0ac457a41778112557a0b1c0f50a4904fe0a9815102923d9a095c43b07ed004678a9125221e43bc0088f8c8253387c5b28eb6824354b405480891d59045e1ea8f0e81fb013c68540ddaaee02e2006cf151e36368c786800d1e21034e01c84430e8e2a9c7bf40b3848e248400bc0530109004612d8ea0801b055c12d843f0031002634b86d8800b07b460f4003a076440c1ea90f48003005c0088003001a03ec00480b30a2213ec28b844f09fe56c428086a30d3602bc0008d4d09d6123c2598291241a0cac69d9737000902ce28b844f1a9a13ac10e8128802f0024001800d01f6013c008800102ca115400b81f709da13ac0e681d503a25abc25b80d3022e0014050ccf70e2d002600080b30012028489391310b3244b2050c00928ae145c0598003001a03ec027801100020c3c7078163240e23ec0e681d1069a021426484030a4e067c1ca83250e2e5514b7680dd010e05dc05080fd0ea204ac18340fd8e7602ac26b82c2814303c40508fe88013000c00680fb009e0594004854701090286045805b01e2448c7c68043222d0026004824700060594059800d01f6004400081f7039a07540e8819f01423c746fc912722663e54078842081430e540d18247010602bc18780a11c9a1b4c38b802b0052021c06880d30d8e303c215824504e203f419184cd12a204847638d091e1a3c4c4a38f1082430fa43a8873b015603c48778f8d19264322059c003001a03ec00882ed237e0bd423f8395022e034495a4043837a1d7a006c00d0006010cbca80b3024231fc22784550a2d04860008121027e145c22781090022000418784ed09d611e40948e911e3a56ec9fc812a827f145c22781090022000427684eb1bf204a6b5794570a2e383c38b81630992080a090c109061e059422a84ed09d607dc04284790946068c02980fd287a38c47488e3d1cea1b4c20040fd9b4637e46d88de50da6324c6f540b38006010cbca800d000202cc0cf81210a221a8c194832d02ee0c1c18780010a2213ec627812b0ea21cec07e800105c2058c28884fb189e0c3c095874b0ea21cfc39d813f2b7604a40fb81a3039e0b1cac688dd1a6a34c41539104827f3a2c74485991d1904a603e830f000204ac3a8873b0e961cfc28884fb09fe515c28b80112b7611e420588a504361c5c0949565027e44947c6912107d6445a0bbcdf51be216646f941218006059400680b3033e0abc000800300865e54008800d0166067c0908165061e05dc0d181f5039e1fcc10882410da607fa170c0e501e23a22120c3e904821d2c71e8e7f1d061d5c01a424187d20b1c1f9912504b643ba0bbc0010022000c00680432f2a02cc0cf812102ee3c740ffc0fd0e721d3ca2d8f9482ef000c0b281f701c601f40008011001a010cbca80b3033e048418786d302ee3c5478c82411c6105de059800300865e540068011000205dc7448e8f1c7a39fc221825b0e8d05de01b80032f2a0044000830f065e0ca41f4823d0d2e0c143a5875112a2088439f873b114a1c5c45681292aca24840ff813fab7a134426a8f9110da446a090c1651bee37e4157821904b61b4c6f540b38006064c0219795001a000418780b30a22145c28084fb0242068c0f981f5099204fc0a08001060e0044000830f1c1e0c941708e8b1d1238f40bb8e8685c30394023812b07e61d44163806100ca449417990928243000c00680432f2a02cc28884fb0d36515c0c98011015e00041878d2f0242383c192920701c60b84183cf171e2a166478c42e182561d44170873b1c9e3a24ad08e8c8257516c09581551f1d0b863a8873b05c20c1c7f48bb11f190c1e04487510e7602ac3a5873f2b7a13447c895571fd90b863a882c70587128489291212a7a424a090c011000237dc10c8e0f04aa0c946ed40b383260044000830f02ca04840d181f50fe604fc05982c30a8e014404240b3832600041878a8f1e3a044c84580b285871fcc0088001061e)) (q (ReplayFast.packedGroup 6 0x4b8c8a38f99018a1d1c78f400f822e003c8238ce71dc902ce21f85b505860afa007d2e308f2045c059800f087e3dd46eb908505c60f348298369072e0d8c6468fd8801f003c6d78f731a2a04fa0ccd2370b8904feb0182b903ad003e01e8049029a22fc9c096030e520f8c00787390eca02ac1fd8dd71b9e16d42e292371b8902ce23c8f6b20d202cc062c5f31b4902ce0a680491c12373200cc0010d9e1b4c04a81b3001a02a42a3801b022e006409f40a984b2094412b80b32141006636986cf0032031421d843f0332552c07f83d91c063e7c0548e9883330f648a84031843e00c40fe85c4818b03141ec8f98818b0804aa580ff07b237ec74980a9835a0b8c16f8af48033066400c80c52a96138c07f84a304120f6471f804701523e740f595fa84130f646d940c587b23e7c33a8f9a803300f4024814b0032552c27180ff094603140eb80a907b23a5a062c14b00921cb43a181b107b20b7c0628d968033052c024820903ae00641ec914e84130f646ff86751c0506660cc82091f323ed40ab86751f66552c27180ff0946390402380a8841301240a582012a96138c07f84a301520f64749420187b2451433a914683330f646fd413f8a8e006c0d9800d022e1b3c09f81992442419421f84e30fb23dd46eb8e6509460714afd908483331b3c369801b036600342a38117012a48c409f819904023d9c7ba86751ede552c27180ff09460a9c71d8d15015108069188209029a0804821954b09c6411407f84a31cb259f4afd4209809200640eb90792a96138c07f84a30152398a0ebc03d0e5a1ce42429575001e4e020cccdd71d52368209fcdcd20d219d4833954b09c603fc2518e5d01125a2406086730e8102a604480370e5a100439c82dd0151045e07180f301ee03a40778d931b9a36bc6e8954b09d611e425184b70b76373a006c1b30036025438a86d30a8e15043678001001a11e424c81a1033204fc10490291e1a3e1487981d704aa045a104c0350592055c16b8f1b1d8e3c646d18f11009200dc21f820885af00e40eb8db11f263e2c1d8843f2c061ca415cc7392895075e3a382d705720c8a09fc49901c6079427584b9060e5e3a006c1b30036025436985470d9e00040eb800d1e1a43b47c290f3027e516c21f80490ea21d1c17981178166423a006c547012a006c0eb81b30e2a1b1c36986cf000200d40cc82c902ae003400884e32a9603fc17081168647516c3a5873f0eae06c434f41178592045c0ab83231f263e2c71e8f87087e011c189824086471d1c1ea8367087e43e2170c39706c6551216bc2d7222610cc88e42d7887e10e4886400d899602640068747040636c2164cee3205e3d94750903883af038c27681d6806b02cc01a42038e8e00647c541b380361c5436386eb00020b82069cc67044a16c435240b3848e53dc49040998876110c889403584a6096c84c401b812a1c542a486c70da6151c36786eb006a006c04c80b303f2034c7908f0d1e4a3b246558f1f020a03cc12c80490a2a13b423c810d1aee3be2069c3d90dd63c5478d8ec71e2232a4082825b0092145427684791aee3bdc0f8810c816702cc0d980f303b60414275866d09da02d43758515015e35dc24580d304060b2412c825121410b263c680f3087e1d1c1eb8f9684070f5c89b41dba28a3e6c8a8843f04b21d1a0d9c6eb1f0a43b487790f31a4e516c21f81050ea2145427687c508f20fec6bb8c6a816700041ec813f0dd614540578459020a13b4275847925c602d4249866d1aee122c16481b3033602cc1b383d503b6424487c8047021906ce0ca839704062f5c1b094dd00da06cc2df42c98cda041437580e70406066c0edc3cf07aa43dc74081db05925542101c195072e2f5ca6e804f1cd216847478e85062a0cb204cc035012a1b4c3679231013240a4772904705ce339a04cc01b006a025438a86d30a8e1b3c3758515015e02647718eed020a13b427580b50cda122c0698dde8133026491886eb0a2a02bc17382031aee0fca101c4fd0dd60004210810509da13ac05a866d0916034c19282e307a62924521855f20a1034e3518001032a0e5c9fa886f17ad026637590331eca40e49018cdf205e13b4a2d843f08f214543a88d770f8a403c2da83fa803700d404a87150d8e1b4c2a385410d9e000400d8201040603d409f84070cea3e7c8a38049022210ec397824704a22484a7b90a080370b5c00d83d909960ff200dc15701ea132c000851506461a8c27f84fd032a006caae8397124217149fa80990cea03249a6855f09ae464c45f91a4813302647f7912f223a379c889409981ea110c06987470e9a02647ac42d7899648c4910848d065603dc16b448d9dc619d4779432b89962ef433a867e806b025438a86c70da6150436786eb2a1602bc26680350656137a203c59d21e10cae2cb820084073c3433a8f24840340a433a9046806b542c0008407040200d4246839706be0f3c1ec9104806b40cc7b78eed28b61d2c3ab8cb5032a3f541cb803506be416a100c2012a161164101432386ce03d433a844304b60c8a101c00124625574112832b25c6149c1014407aa16101c22c8420891b0f541ec90fa88b30f642e04421a06648c47b78eed20f6406418a95fd0ea20b9c17187711c4a33a2203d50b00350d9e82983d522010c8e3a383d51f0d006e19180f50036) (ReplayFast.packedGroup 6 0x81401981831a0d01de0b281f7020203ec08480e3256a01dc01a823d1d0100c6006816500ba07dc07d81091ada151c367800f064a03bc04a803081530e241c38a7a813314540cf80af26265a4c5eb836e806310bc0b281f70212040407d80e300f64ad40008515033e140427e80990152090c490803102ca07dc0848101093203ec07192b5027e53b416f8077058a080c3a38374813312640c78029043e02646bc801101660f4c0ed40ef801a059402e81f701f6042403d86c70a8e1b3c37580010a1a493405786a5273603bc33684c3114e119c15740ef80ba00340b292b50d9e1bac363850d015e1a940fb807b00020c940078101033e047c68d939b249a03ec08480691ada03bc1b5818329e60dcc166803307fe03e4128811703c60a3c15340ef82ca4ad437586c70a1a02bc35281f700f6346c9cd811f01f604246b682bb274e143405786a5061a081c2a381d701321724128861905a20efc0d789b71f463a748ad81c303cd02660fc8a9706f60b0c01ad09121d20c54787403180220fd41e981e2801f150400793570cda00340b2805d03ee03ec08480e300d201ec03e80af256a064c0cb832503d21bac29e80010d9e1b1c6b68035072e00c426680ef06160c241b2846707fe39b2018d313002200c49fa8da5269a0324353855f0316026215fcb450abe2cfa04cceb31e8a386c8018fbf012235f201ac00d02ca01740fb8d6d0d8e003c33680fb021202bc0c98197064a1bac0008397006a119c82c84990986029428684cd061631a201ac16503ee1b1c6b683970d9e19b407d810901c601a403d807d015e4ad437580ef262614549fa8bd706ee0e6415f809b12a20264195853f1632233c01a834504810afe0f482bf269a0b8c16f8f6914450afe0b281f701f6042407192b500ee0264195853f068e0d2410140ef899a0c2c1848365273625b405281b31aa600ca058c4d71589003e367800e81370b8c16f8a20801f1504007800d02ca01740fb80fb0212038c03d807d015e4ad40c98197064a00043638d6d1cd60e5c04d80ef2df60e5c9cd83eb016103be37584cd105a4fd400882df05e502c61bc835f2626473c08b83f110b62c9c59180ef1641026eb7d8397015e1bac04d80b12736133441693f5002208060648567112d02c637585cd07d6133204dc22705ae0afc17188d7078217b41a08a58801f1504006816500ba07dc07d807b00fa4ad40c98197064a00046b68e6b072e5bec007866f07724dba007c16503ee35b41cb80fb021202bc95a837903d202c41cc800f0136143424c81f929da0d04100929f05c102c6bc7809b287607e40588315033214fa179cab9156a15e455b409b865619d404d42e189a62e3a147c38b147103e60fc94ed01f20b7c1b040d381a655e42d541e79e52083c7d140f989a6135c5c040b183320cb204dd14d22ae3a647cf8ff51ac6380a02ec00d03ea1bac00086cf0a82151c3638d6d2dda0174336954529ba07540e7809b0b5a5c04b528c85296a08dc1cb80b12a96067ca3e80b5051d02c6b7d97010cda1314994847324b621cc4b4851481371bac4fe80952f3a552a02ec6c70a8e150436786eb0002017433396fb0a7210a41f6810c80bb00342a381f509d6026c36396ed1ada150436781a3064a000421780b100ba064407c958103ce0eec1b382e11fd23a2404882f286cf0d9c064934d0cea157ca07917686cf14fc1958367281e0c4c2698b4c86cf163c87f42f38a7e448c7f491171f1a43bc0a9875e80bb0bcc0e7819e8023017400842f38e2618a4b2d842f03ea13ac38996ed000250ec0cf81cd02fa0bcc0f1940f269a0a9c78a831321dd078e794916322da3e8c74e8e070872351a058c00d0a8e07d4275809b0d8e5bb46b686cf03460c940b2800106f2065c0c99581072e0eecbd8853903c60914314943b04e20ddc105931307e202c419681171f1a083c78a432d83f253b4196836186820e8c875432d840209d44648787106209545c784d11709026e363809a83af14340eb40ef8bda16da059ce0722da428c8b0916b21f603bc05942c38cea0b0a192c325001a1504a0643258d9e0c92195c58f21e10c9600681d30dd61b1cbc7862319dd0c8e89c915b079a43ea183c03312d20fba179c1f9153e53b416f837b2c790b86064934d281e157c8b542c982c21daa128c2c904a23ca418a90a285af454485d83151e8d0b26128831306223bf2161c62b214d0afe78a90ef062a424a15cc63929a60952153cb4d16ba15e45a9400d8d8e150400681610dd602bca4742558d525eda128d09f1e420c5c89c4209809a32ea0d7d35d022d06a60d781a9034a3e220d7cfe7035e3d62100c4d7149d07e62698b3a83d7510cb2f41d7821a102a059c485016506ce057956f273102a65e993da806b02a401a402b80565a520ccc2df29d904fe21a85da8063171c2e68031114d045e08b913f1f560cd486b4117822e3e6c1988f80822f0ccc19b90ce821b16bc98b40f981f2024c7029436818b0b7cbd440958cda1314260846f0859006e607866f26dd00660d58f58801f1bac383835f0d49003600086cf0a82151c36986c70e2a025400d81b3001a045c0548019001e0f64062810d087e1e32086d2e308f204340cc8f9d027e05440fc41998092052c704410d807a36cc7018049029604349c088bf1bba0f8c0cc8dfc818b))) (q (q (ReplayFast.packedGroup 6 0x89e6a29257044d05660ac867e842b093c10a400b81d2002a365c6cb224d0fbe1f7910b219a0ac474846cba23e3a4488a8de31fe1093612d824c8d3f1af4475415985521a7a091c15902451acea5291f68b6304e41a84123824616c40a78ec48d5b07e47d246a58a8a150c04246a1949615a452145fd874e1ac496a8bec83f317f40fc453790e614da34fc2ad1cf10c9e1d083268d3b098491f469381365b0a343c44909d519fe8638e8086e301ec1b8467d82ba523a167d4c304d2192c167467581421c42339c2df2d1d197613a86258d6a197c31245ef85f20d042f7463f87360d04b4e46318c622fe426b8c108c63134c9ff462f8c5e15fc2bd8c108c5f305c2c18c2a8c5b333c53c462b85b62a421d5c3ab1aaa490497e462389e2188a312c22f07460be41a087a28c471adc5a4461d985e2bf41da8b908c0f0e8c32f93d08ab70bb488542dd8ba62d5a0c6c18d0ab6320214fc63d05ba09d414f460384f209f451940a7a97a19ec053845b2edd1386bbe96f4850b0a14270441f8cd2107c2fe960a8bff1aec2ff82372ac508e611c85ff1f49069e13e839d034d0c9e1d583268c030b8c23645f9873a32f22f9c8132df1174e32585d28bdf1adc11783a3249219722f6c3412c41178e3f8867685670e7415945df8cd23e9227fc4ff2789176e1a088368ba71024b2945d1ac465b8c8ed433985fa1eb419c42eb850e0baa2e5c6a92c3d17162048b0c8b831ec44198c4a84131b641a682088b7f081467c45bb8b7610ee351843a8b7716ec350862c8b774ec499545b78c4a18bc26245b594d2493472a45398b1a14e22d8c15902463bba21dcbd706ed083e107945b074610ec3a545af99da52c22d6cd0f19da35ec27645a184ce087a2ccc08100f213aa25ed65f1a7609b436e448b897a0dfc1c489ba82cf059c24541758e961d8c0ba428985120292291d55d0a450f1e2298d04833f0f1c825819f2079155e3fc91030796442a199c333122d14fe4b493c5006514e68948595206d149632693ce898f131c93685252065101620284e28a4b166481a45239a8a0b4228ac5eb10410236047808d0fd50ba614a808905d1025e31980972f3d138611d82d089bf188416844db89b6137a261c4c309c113461cf8b7e85871344161435ba8e60d6a25ec9ed06f6271a259c4bd09650d3e1a787c289c345c4828859f22d5137e26f85950b2e46aa26fd07f0b2641e2261c4c30b3616748b444dd884a295a1e4d1850b36418a1e3c4dd07920f1c81444dda07e0f4c81644db8b1a16442c7907689ab4fdc9b844d18b1a164482744c3a09e166482644bd8b1a164484144b9874e2dda259d0870b2a46e2161d1710b2a414211ec2c304790d76322827906b912c62af8c0489430e7c45a87b72f5d126e0278055098112560be83fc89270e841d589a689230e74bb1448d92f64abc31f88d6891727d426789fe88fb059495a447b8ca62e2a23ac655097911be31c926518950f8e1f1967e88db18e4aed8c4a886b19543298a1887df436c15482ad1cf906ee21a8d42837306e41f781bb037e392a1f7ce5303863d7a0dcceab1f6206e47ff42c7858e0fba22cc3e50866105a21dc73f11b910be4f2856713c110b616f8c728853220c4cc8a02884b15dc533442181d6332a20cc63d195d101e31d847a880318e4bb443ff808e1c7a09ac149026905660a8815887fb59a43f243fb8cb25aa21fac0ed08310fce35486f887df3a0c71e81bb1c9d0faeb3f81b703623eb21f1c1b1036a391a0ffc1ff22150f5e4cc8c1a87830ea434943b1ad2e40b21bad7c10b1e164483e41d9a2163e5419990f4800f076423e800686e717c43964369aada0f9c5e94367a4be498462d436185be0b8c515434988ea155a1a3c6370c7a235a196c0ff26f50cae08497c4864b0404a27431f9ae65ba2186c0eb01ee3a420edc1db2d410c1e00680ac85e730842318c3e852718e4aed97b683cb1a1c14940f381e6079216bd3072829006600c968c85a7235c2f68aa481df492c82a403581de00d2167cd450c650b1607380ed1b3d0b0e2b1855d16090abe2e8907c854f41247bb8335204d0a3e233960481df03bc78683111ded03ce0798e32849b0934869425186825872121c9370aba258211ecaef0abe2baa001c2cf000506968d991310cea46f204fc09f034a394c0d68f5e84131a9436c831f2655069e16f95d6834b069c0d28e4a840703242ae880883f317fc04241e7a05a06ec7e741e3a69a157c06441db836a06c472440a588da02920ebd33d0ab106be81581b11f0d067e1e6902a831711a46ac830680bb02bc02e413f81f60b4c90a86310935045e63d832881f3135c59540ef806a0c5c189908e81c70124104402ba96e00aa00cc1b1003102ce13680fc8153275c2f689d48133097c68d4077889610ba02ec4cd093100c61369654802323144e583a113b9003e32a8c22801b1b4c2a08001001a059436780312d4a5574b7d86670b5a01740fb810101f6042403492b51ada1b1c2a3800f064a1bac0cf8e6b26ae02cc24c85cd0c9e5a4c04c83b900ee0044128809a80ef05940fb81090202126403b84d7015228f41c58b4480ef01dc33a934d0192157c8bb407782ca07dc0808109256a254403b40b3806200340b286cf2df6151c73584250d8e16b4375800f00ba07dc080819f023e0004b528069099a) (ReplayFast.packedGroup 6 0x1ec03680830a820da42da81f90db104ce89681331f2a016c2ca903a826744b4063811502b6068c09387590a3a04ca093c74d202a3c72003c1a3223e001c7f890232076031c02d8f95022a04dc0b78df922621d64399854f024e0754885819702e20d54881416f818e447c811903b000e3fc402d8f95029a44c40b6c08b008504de02d8f95029a068c2908132800f031c19f911f000e3e540a690571f2a068c0c881cd039e37e474881d9095a148409b4007818e0cfc02d80068253016c82b41279d2202440638f95029a010a063d0f520ae01ec041807f12ce433413381a3018e07340c881cf03263a446fc8c7703fd031e063805b1f2a01ec041807f12ce43340d18ff1024e065c78e8df92262052404582190a9e3a440b781d50ece442c3ad8130824f3fc402d8f9504ce426c03d808300fe259c86681a322063c7418b96bb11da0cdc3a5913122161d8c0ea81271d21031e02d8f9502223c72038cf1d086211542278449225a445488f815507ca12b428d944c80b7057402d81d302520574560805b03a625bca5891271d2204046fc80c70e7201c2063cf1d1a7a016c3f390f502a657c202dcac11d223c740ae910b037e068c0e58ff1022602440fa821922060d540b687670ed21d3c3a288e721ea016c25184ab095a449c343911e80b70244a0d80c700b60ac4b5c90cd061e56420dfcac11d22442c0ae92e903ee52c47f88101224e37e40df924f226108667f880910226068c0fa81971bf244c4072924f0a9e449c0b787670ed21d3c3a2873b202a0864add912d094611e4bb8429188ae34120a7cf950a3a053a094d2e91fe104861488129052204821ebc3d7085103be0f48fa107aa03ba3d1c22f05b609d43d147c79fae0d8c74f4349830e0d221d4c3a923cd1c36337870c83fb48140fe923f2c1504c608a83370261175e32f822f0bad1ed673e83351c9519163bb92da85371914416963105351d7e02893368c2f4ddcb6a42d7873a0b5c2484157880e055a2fec6bd0f8d14de35397b6897f1b9c30b433985c60b7c513833914fa33fc171899103da0b8c25f85fd14ea140c29b81690aa914de171833914fa12fc2fe8a750a0614dc53086c1149e220431f8a3d190e4b622fec2e30a6e2644530816b03da293c31f88628a6f0b8c19c8a7d097e0b7cb138a26897f0b8c4c88073097e15f453a44bf85c62644527833914fa12fc53085370e2a29ec0f684a110c514de17182df144e0ce49b08a7c897f0b8c16f8a27067229f40c3929086730b8c29b8a61000228f419c8991149e0bec1bd83a10caa0d044618d030bfa1ed48e0433985c614dc53083a1000228f41bd865505be289c16c8a4f0d620d04923833904e608a4ba484be8a6f0b8c377856f00e620dc1c98a4f0ebe20ec3d0853710c7000451e45378d7a0e9c35893eb025a13ec38795d30a8214dc984483785c629ec0008a3d1cb620a48e3875e897f0b8c2b98a7087eb186430f84be82af195431e837d04f21cbc17193b711920f6c33d83df04a6110c0ab83f4900715bc03940e786fa1e12039c83710c630044018c0300e6219c4f9817b2522039c5744867967a07b45c183a51ed22ffa039cb3d18021aa41c48bb7170601ccbdb8bfe9007219c4018bb690cf218c6008b3d14e6477441788290f42471c2bb89f31706472c1da857304522ba43458bf890c72cf44338c0317fe29ccb208b828c631954171863d074209e43449435101e2d64b4f40e785461ae44338c0101ce218c5ff865905be0e243548e5b052620cc31887bb29ba27cc1d48cb090cf1c5443340e781ce3002436c7ab0e4632dc24840e7976e0dfc574827d124e24945c182fd239a1ebc27487910fc61ed44368bff05be196431c8c9b085a19cc0d395d90cf60d0c0ab80e72b7d21b65c18ae92c762eda433c0ad17fd1566b9883932ba101ce2ac8bfd0abe01ca2acc82909d2490c57493c902d220cc3dd86b90ab101ce41484e924862ba435c80732dda27ca2acc92909fa5bb42ac89f3190e5bbc1a08b3c90c72cf441bc00117fd200e5c18a7306fa5d145ff478583da5a7a387c6bd0f0918b635c87150e1d06660cc862d099e2a1c16d8af8894b1294952432790060c9a416c6450de9208654c8307153920261c593a105c64a1a247c001072d0c9e19388088913123c2448632829f053c0889450902b418c0d88fb0891b180c17e848c90270e241c58a4290132b541cd8ae489730e8425c47ff8d7a26143d347f981925b02362cccf0d8a18b2113c0ff26c902be0578226859f02bc167467d815e19f2104c0af04111fc605795a88fdf02bcb9e4097815e025a297c0af0a5d1f9e0578c90871b02bc1c647e5815e23fa3e4c0af12591f1e05796b08f8702bcbc547ad815e48ca3d3c0af2761047e057811e897702bc25d478d815e56223c2c0af27111dde057948c899b02bc266476b815e20b2319c0af0c651d7e53c9651149d1d4e1bf807319e51d1e5c394cf17391cfe72296868c7f0dec31f43ab8cc60eaa29cc53d0a710aee04182ba8a874e14b05444d8a861132397c37d19810a163358284847319ac11c42b386fe0aca15dc06d199904fe083813e823b047415d46818c8a1a0238fc10b08aa31d2121c2430abe158c4954711a81e1c1ea1194248df319c464c46db80de01a4276467f818a5b120f3c9690a2106a60d481e71ec9)) (q (ReplayFast.packedGroup 6 0xbdc0e18044849f28d45528a5d05a6083a125c7d708465bdc0d3959d0d8207cc3758029005a0bb49a68aa303a651c42968249072e1c1c11b424998f6033211bd0fd0b2a40aa00bd71324f2109c20f8237002e04e49934219803a0c1c27d85130fad069e027805509365e7436d401dab3a0e648e996f703fe1b9c25181a3269a086400e8a5d17422b4c5d5863d04f20df432c85a5045e595c464820b04922e14a1e864b034e172439285eb103249ba124c4d708be357a117c6590f021e243c588071032575c22f96f501762e142659328803b0864b7b84a3034600745878a350ca618f498688b90f5e165c89a401d84a208bc32c82fd0c7a0df4986801d05ae1ebca1e87e309ae191a117c0011491088697182cf23bd08662139396842f09e41c285c106ad083e35a82df0f52175c3fa860f0be507fe35c8675077a07cc33681ff041e000459b42158d720c1c36e420f95c60b7c5be8399061e0d043838a6d07b618f413a87b90c4a0fec4f441ff8cea0ef41cc81f3000207fc5588ac30d520d04a5c8a2483ff18e40ff8adf041e20c49ab8b310abe203451d420f8cb21e443f196f5099603e499480bb106a28ea0ffc2df0cb22c5c35483891cb60a4c41987bb0b2e0f7a0fdc6b5045e52720fcc5e30ba907ce336880a83e3138441241d9966e2d145b58abf09ae18ec13e839d2dea4b5c0e1d77d06ad06fe27e800d0a2105c682f81911c1905be59b8abf164e2d4c5a687a516cd029e32a863d05c609e4344837d0e5e203c0534163a3ca574c205415b8f5612ba0abc10103ed053e1d2839b13d50536346927927ce0c149c3414ba77e503409bc6c10eed04ce322852b0f3904a6337812187725e3a08ac6550742055c93740c7816a0a22005c1c3001501c671c80711cce07b40388e6703e2031a038c0711d46015475780511c96065c0c98e391b3e3afc729814902d903760d188a0818f0144725814b0072045474d80551d5e014c73e80511c9601ac0368351061e23b44a287510a3e085475e86d51d8101c6090837f02420e2c06e80711cce031c0c8806900da21fc9b982eb050e000c437889a824301c473380c701ba5ddc0c8806900da048448c937305d60a1c093d34d000504861be80dd2eee227a06ece39022a3a6c0298e7d00a2392c03580dd1912327473940dd818e38e41bc81151d3601ac034802300da01bc2d080dd1ce61bf418b838b11c5031e6cf81151d36014c73e80511c9601ac71c81291ce6031c64e80511c96014c73e8e39025239cc011806d044238e40288e4b061e23b43a880531cfa04a4739814900e2399c02a8eaf00da17842e18ec1049e10e467297950005031e6cf80711cce01a40368121061e031c14a82f5000504860288e4b00a639f40948e73024e4a52063c0551d5e3ab421980511c9605246cf88ed0e961d443aa868f0e761f4c09080c72b4e3af2063c0551d5e0f9421980511c96052408881151d36014c73e947b08f255c425184132aa6031c7604129852e3222093cead00a2392c0a4811100aa3abc2d9807f9b220492038c02300da01fc09380511c96052c02a8eaf00a639f4035806d007609240948ead026638e40388751042e16e475b413380a639f40288e4b1b3e0a5c6448e388253014c73e824900a2392c0a580551d5e178421981291b3e0b1414b91d7090a3afa094ce3900a2392c02a8eaf00d601a4036806f01ba11e4455407f80aa3abc0288e4b00d601a4036806f1c7201fc1628163042e037423c88ab1d5901fe18780511c9638e447687510f8a1d3401c814b022a3a6c02a8eaf00a639f401185e1042a3b040948e73064204cc394824b000604dc756807f004635d209bc5c32c4904ce02a8eaf194210cc21b8ead1d7a1b242664129861e01447258e3911da1d443b880390296015475780531cfa01ac03685e1049207ec3ca82130b7248ec6cf85b31d6e10ccafa8eac822b014c0288e4b0f6a04a409981151c7104ce011806d061e04cc093413587a6000a099c3151c7104a60288e4b00aa14847574127843e39ca08ac2f10269031e28f86d51d7901fe2d9884e80e30c5c476405b870e0e244cf4003a04640ec02d800300e23e540de8ff080e3408c81d805b1f2a000c0e28e911e3a04440e3910b11f643d446d82cb219a0cd40a681250e961d5c2b8813480073c74001912d204640ec02d814e800744c4811903b02ca000ca58858f224d001ea45941a8007415c0018007225a05940388e911a964892038c007225a016c7ca800300e2148488f805508963212038c0bb00e2001c89681a300fe1154228844b0d9501fe0018c8500e2016c7ca8ff10346015488f84ad00fe1d744118f1c80ff1d143e7958d2b6a186c6fc91272a164452038cf1d039a3a44038912709560c340e7910b000e44b40b2805b1f2a000c0d181490222129c88f805508961fcc3ed8df92b1a1d0c3a7875b066643d4ad2837080e3073c88581cd1d22001c896816500b63e54001810908aa005c04290cd059a0ac4454400780e23fc40f9800680e3016c7ca851d0346045411f81270eb1001e0e7910b039a3a4402d8f950a3a14f40018f1d0222164c893810900e2021400b875f219a0b3415888b28007001c7f880c700fe37e40c88195067e000a03fc1291f2a001c7f881a320ae07340e78e912216083c78e4007800e031c099833f00fe) (q (ReplayFast.packedGroup 6 0x1c5cb2f800305a201c20d3c0510042069c465818711b2157c2ae88e323c623420d3c1a7003e014448a887f2c8223ba0d3c0dd000a01a403787010c9a13b20b8c243030e24642b1890481bb007c381800500d20154027806d00de13b4275871708ce597c00191f900e321bc44d82db1175014606e801f074205a4002806900aa014c037807100a21ec441f81710c9a13ac93d81f302fb25cc053889282e31b6c00240dd800a01c4b5786da80e3007c01080710742015402985770abe037434086510cb64f4c4ad817d10ad0376420817d111101c644f837d0c6225fa028c359276e21d2010c04f00a200841f180dd004301ac034802103d201c40b881cf03ed05c602a804f00a205c47978fad22fa3a9c04480e50222052429084ad284e0302038c01f034e05ec1d383a111dd008600f802100e2069e1d3884680e3008400f870300e221540c383c300aa013c0288fad22fa3a9c29084ad10a247644264021803e05f40bd80210ad2242a010c17d02d259841cc80210f6220fc00f856924f6256c02985730ade250493c8952804359841cc801f0ad20082038c569003d00869db8888803f008400f9357000a0084034806f09ca4e9c44e4025ae562042010c069000a01bc0d384ea803f2594998856512b1001600281ad003e013c034805500a601b417a800310de0b8c37c831f1109007e102897f00aa013c0ff820512fe008400f8023004a56dc038821512be4c0449784cf0aba46ca10ac17d26c508164c18021003e008c012849b2b6e01c42bf895f272647ac497407180d601a4038885e835b00140d680ad093625220ffc8a70df506b6002804f00aa0c7a038c1f7009e01549c5807100a20abc0d684a91f7507ee407975283e719a49e941d98d12203c629400583f607640278055098201440f9894d03fe21344508005040a241c0c389410abe0f8a102c051009e0154260884d000a008400f8353031e59a42b8893a83ff013c02a84c103e607ecb8a893b0aca518c4a041f383f60154028856703fe15b40f9853328c6254a0f9c56d001a07ca0ffc57510aa59a42b6885083f74cc4027805509822914ac0817d10d507660ec804f00aa13040fd8715129d07ee38a806b00d201b4037856d0ace15d44ac89652e4621a20f9c9552cd2257a0ecc57303b1058e011802500de0e544528163262650b20ecc04f00aa1304998856f127504dea6a9377026e0f0a0e1d3a70d821bb42a0876b15461f5c3bb861703c24e720a6c6572ea904b61768b13000502ee3158afe812f025c89140a18a7244a42c89034812f16348904045873652ea01fd793002d006e27c9774802f011400d801728c6310c5d781f317e62c44554934d06fa31cc62885651866109c3eb401ba8c6006c0f9801715c22f8c5bd83a3007e15945ec403f83e6005c5708b7b0dd613ec3e48aa30fae0bdc0a6812d081a27a432f81fa8037005c0f9866d0dd60dfc00d80a12c76490c3d8883328c602ec2338097101a5c5c31a803f11ad025e2af8097186d02ee05d8563096102ee1bf92430f6220cc9f8880d14f1028600b80a126ae2e7a050c017115a15945ca401b802e4d5c58186eb0cda07cc1bf8ad10736006c57685610c861bdc41484e90c06473200dc4670abe006c04bc64b007f10248ef8097093d006e58486a70919005e336978f07320c1c02281ff002e006c0f9803f06fe0004a7a8397014207a416140a1af6e20cc3dd880907be288c7b4869281370d6c2d686dc808b51541de80a0807f0b7c022401b807e0b6404d83bd01ae282c00d92772e19026e01f82e305be07fc00b8a2305be19b418386b905c60dfc37581c326ae000411e8c4b105213a48e686110c2a289c1bf8c4b105e1e6441887e30faa18e426b84870cee0fc42f585cd0dba082c19f831b013501161bf86390dce196413e839d008900fe00b81ff06fe18e4373866d2f1e0e6401f865904fa011602286f50d061a1416b849101761ebc3f187eb2dea116c934404584fa1964373883110521e443f184e92bae5bd430980bb09965a6201fc1ff002e00fc336978f07321ae4b7692cf0c7201140ec83070dba17ac1029357047908161bf8c4b08de20a4308865309d2473456741d98cda1bac0e1404586fe0cfc36883db0f6e1eac39191c52e2e05a4b7392e3047900fe336978f07321ae4b76837f0c7217e4b3685fb042a4b8c19f826107b6550c3db82050e461dac11e9716802f00fc33686eb038607fc33a8045002e0b7c12883bd03e6000438381d8841f0b7c10796e31a45005e00b8b9728c615945d041c388ce000411040458cea0ef400b8b0128c61594582403f83fe1ae4b76866d2f1e0e64000803f16162afcb1c8a34807f00040ff86b9060e00fc42d85d1164d00fe16f81ff04fa19b4bc783990d7209445b18637118e2d9c1fd87af261a292200ec00116c5005eb7b866d24e2086447b8017049609143eb841d003a31240d3959d0732474c36081ff0dce07cc176934d068e093c13c837d007e01140e182370da61a94138934304162e84569822f09cd08de1be83990a6a08dca5281e9190a0cfc1a688b929762c9a0e1c6cf0da208dc87e934303d2164cb3a8ad2808b15041cb8535069e1a8c36e8ceb0c0900fe20e96f70cda23dc00b959d07321b040f986eb03a6077401f81390a5a4ca404284cb046e0e5c18c80cd0bd6) (ReplayFast.packedGroup 6 0x1662d385a307ee0fe4095843108f257b46b0405780ae338c0a88cac80af015c15b8cc3029232b202bc0571a7e054c6564007895a001a02bccd1195a052466181551aca044c02c805700c2051c2d485a704fe31b408080630ff61cc438c8091191e074411682311a2d018e36a8d6b00c601842d285a30bed09fe6688cad02aa359436a8d6b0226016402b806300c216a42d385a50b46022c38d87fd0bed08c62d485a504660a8c06c802725b508b60e880fb04c252244ae87f3281a53e434e94c4844b4ba4b3e42038ce218ca054c64b015106fe1d0827906fa198209bc9c9041a2682096c7170259005600a95248137140418580cc810b0e4c1c881a32dba021409b88af28fe026ca3f91e523e259c431a82ed044a0bdc0df8b2514b62e9416d95c8837f198c37186b1076a20f441d883f0f421eec19e81bf1532291c44a8a7911ae0d0498593eb08be168c5a4822d0fd613dc27884f9054a09fc1f0871b0eb2546a0dfc3b5107a198c13a81bf16b62d845a185a3194d06fe35885da81371b8c5818abd15a222bc3588225161228cc2d186ab070e0834348854d21490216b6e947f0722026c457822505da02145578a232cd62b32042d651107a1f8c8f280852dba22bc1a391f10caa06fc33d84cb29da0fd4439850f0a825d4c40141bf8ad2032204dc09b026f0e642ac409badba04dc16f87030dfe5b7417688af28fe0e4411290ff212e026c2a086d321e20c445a8409bace21a5c8f886192dba0bb4457808523ca143c43985430136448c26b8531100504deb388697115e02148f28203026e200c2a085130a6104de32a87032ea6157440791c70ade0ed493d861d0ae615043a340a988ce1f9200dc0a9003604dc5ed96f713da15ac0df8be4826f15c42b689ed007e2f3a054c71526c1014e217856b0aea2f1a00dc56305e2190c37086f126c219bc35c978f2dda0e6417a813713c627ac425802100a6135c4f4865301522794000848b13764fc423686a91ed20d0417c82b9105e0b9c17283f3103a17c400d40a993d21ae4b76802113c6128c337978f07321c0c2a5858b0fc208c435c96ed015108c6329884910961bc424589bb08da3da415c82e705ca07bc1b9413783da0bc4337978f073204dc5ec8b751ed2000459741378ad64d8417886f10d725bb4337978f05ea158c321805313d204dc37986f70d521c4405482d2826f15acbc786b90dd620c43f191d917c6244c55185eb026e1ddc11842f585ea15ac2ba8bc503862f1a17ac9e313c2159c0e189e4800b140cb93800485e333fc0df85650ae22792169cbe300022cc20dfc2d30cde4d7c38a81bf17e50b4e321935728c6158c16982f113c20bd40008bcc85eb1bc459687110dee20bc3d093f316e50bc62b682d3a8c64d5c0e189e30aea2f12167c2cf05e22b64169972315b50b4e169856915c90bc6169856f15c90b5e1718270859f269c1698ae5059e162456b42cf85a62b944d382cf0b0e2b62167c2d315ca269c16786ed0b022b6a167c6bd05a62b9416784fb0a821c3c3eb8aa30d8610343bb86170a2a27a2169c2d715ae0b4c175d59d19aa005c1df42d385a62b6c2b28ad885af0b4c2b38ada85a7518c9ab82d3134e2b642c28ad685a71ae41698ad72a8a474c1df42d38946518c0e141f98bd607e2167c3c109250b162b48b9a856b134c5c042afa3a231142b28c3482b70e7c0f680e710121edc342815a81530ff428185fd0f5a0c1421180a8853f0e3cb3b41d98caa076214bc1ed073e0f7445a87b6852b22d43cf42898c720dfc1ce82b305be0a243db881107be1674b7a428986fe21b2073c39f01cd09c6176800284cf05840ff426384162322127c2fd06ad092616f8002800b0014124424b800a0d22122c0050ffd090e002871e846f001443e41e7800a079a117c0050d590636002818c844300142dd4219800a171210bc00508750856002853e840b00141a74117800a045a0c5c0050315030e00280c283ff001448d41f3800a19920e7c005116d06b60028c86834f0014642417d800a0db20b8c00517dd058e002850a81bb001463a40a9800a317a053c005181902160028bca80df001494d406d800a25d2035c005102d01a6002897080ab00142344051800a25a2019c0050065013e002808480470084bc989da804319b435c80232f1e4d7c027802100a601444e84053800a49e49f38427059608ec36785310a0e098a028c56526ae274a027c9a505be19642518051139a013c4c6838b04ea203423788310bd61e1c3c896a5053e08a415a405189ae244435480011371013e4eb865305be26341c5846f0bd64b8c05440238ac6157c4e693a713a50086336978f0772272c1bf898d05c60e644eb8653042e11b434285971011007e1ce839b158d001600f802301ba01b40b1821f00d60d44002806900aa014c03784ed0ba647941c9804f11de232c43f890f0fda27a200fc0dd02c600840028069004601bc27685d323d247941bc804f2662193400f86e300a205f432d927b1076029cb9f88751112221c31188d6814f15a447840718c9a029a028c01f07320e9c1d091ef11dd013e034806f009e19a4275404f80aa014c9e94021809e008402881a702c605c400f8703000a01a4036806f09d61c5c17a8467000601c43f2891505c621fa027c1a702c6007c381800500a6013c03686190c42))))) (q (q (q (ReplayFast.packedGroup 6 0x7348af8ffb066e04c43bd88528077192c20494ef25c6119c24f929d020a115c02785490a2d00de132806c805f32b401b8d6500c200ec0208ce3005e31b40c8805919a100be01b8d65195a017c01d804119c6042401e8061005e330c088804b0092015c2d485a70b4a516c00a874b010e02243478c8f0fbe011c06d403d834600ee0178cc3195a044401b8d6500c208fc3ac802f19862da46564037806e018c0d04037806e00ec647806f1aba018c636802f1986015cae58cd102da359a01bc05f0076323c07f806f1aba018c636802f198632b4088804b006e356c22780490b52169c2d284a30a42106c3e587d10f821c6c3ba87610116208c6998cd10346071c671832d1aae059415182cb009e5dcc68b403b80de35740318c6d005e330c65681110096017c01b8d5b009216a42d385a501ca0224390871b0eea1f2c01d84a3007a106c0338415008204bc6b5806519c608d40b28109078e345a01dc5a70b5200bc6618cad0222012c024806318da022438d87590e821c640378d5d00be015c03f8093104654a446e840f05460ffc1158d17296a340401d82531a52090c69f409380be00bc661804b195a04440318c6d0092169c2d480890e3a1ce40208ce3019655c203fc02f198632b4088804b0092018c636808901ca017c01e8041012501be0318c6d005e330c6568111009600dc6ad80490b52169c1f3806f2b0e146403f8c8f01120714964407f814e00dc6ad83e700c631b402f806f2b0e14646b3802f198603fcb17847900fe068c0de822719a1029e0318c6d00be01bc07680938656338a03fccad005e330c41187590b221cdc671959f2b963342037c02f198632b4088804b00be012425184b7191e039404481c50079019e2d385a508721052031c05f006e542c6ad4061805e1474661405f9ace163c6b04059805e54dc66140478946106c6ae403d8b52169c9b44037807a35942d185a7006e10f2020c02f0362330a01ec0370b4e168c01e8d6b087e0fda01ec6cf1add00ee12b82591a7e1b546b540378f661d540178cc328b632b2017ccad006e0adc668802f1ab600f42d485a7022600ec0e88c8f008e024438c87bf00b100ee01b82b719a2044c0178d5b00ae1694a06851900761f2c22c8d5d0a523594a298150807700dc0178d5b0eca016201bc03719c631642ca8d651ade05843c68140806f00dc671802f1ab6169c2d285a30a3204ec2ca8d6528e235742199546806f338c0378cad005e356c02b85a325b61e74294810f00fe3572017c0411ac208c401d8cd100be32b401b8d2918b250349df802f005a009c08c80611ad6019c0538d3f022e1dc411187510125018602f940d195a00e401b8d290082358407b825900c60182053c027005a00bc6568c5900ce34fc08b825702aa088c680409385423402033c5070fe100ee02f80411ac20adc913803b19c5017e0208d6100be01862c98d6480bf017c67180410b2e358202fc1a30082358401b8d290b52169c2d282b703a607446688d57191e06ec15680470122357421094710e82043c38d804b807232b2020c0371a52316422780411aca017c6718c7f056e091c66881330346074c0e88d57191e0ab40748091017e1d0c3b787790096345c130825d1a7e019c680405f8b22359a020c0410b2a338a025c5a90b4a08cc15482ab1aae07746474041889e00dc69480570b52169c0ae8c7f056e04241238cd1008250349df8519004e043c656803900be34fc06189671ad6345c222804b00c2323c0748091241501862d487df11aa357202fccad004e16942d1805f1ad609a41488d011a2e0c542ee82a305560364647405f995a33440a387fd0e9a4052020c2b719a2091c0ae80371a5216a42d281d303a2355c64780e9055a1a643a187790f9a08cc68b8261078e34fc0a38d6a806f00dc22780411a7e0184671815d18fe029c12382651ad6340402f8d65028e1ff43b6806782aa32b202fc15d18b2017c0a0878d1add018601b80411a7e024c65680611aca099c164824704ca33440338d00812700dc02f806f9aca01862cd8d6680bf058413380a7048e09946b5805f1a010106135810a806f35840308ce3006e00ee2cf8d64806f018467180411a7e358402b85a90b4e0584228803b1ad609b4059806f191e040c0238c6d006e02240498141021e005465640938b4e14642948d5d02ee1d24acd403b82c203d402b85a90b4e096c221803b1a02099402780fd0206323c6368047006e4d4404480630e32043c0a0403b84b600ec03182c919a232b4033c73502a901860208d3f0b4a168c0338d6508a2073c036812b1ad609341328d171a02017c3ce81d303a232b46ab8c8f062a0ac42ee405f807616942d1806100c6017c3e84067820e05740208d3f1ac2015c2d485a50882057c197804f1a2e091c1368265009635ac680814700761fec3ee877d00ce1cc439580eb046631b464782a30126074406c415f8b4e114c2238d6b1aba051c3fd868f2c2101066b08c590b4e16940af826b04be010426484511aba08b467182b70fce33446ab838d03760744647422d845a359212fcd61020e08c62cb8ce2845b167c6b0410b889e042c02041558b52168c18a821282a3169c2d1843c828f16942d1825b088a17da095c25f00d9018e2948d5d009a015c03084392b5d01862d385a50a3214a46ae8439082d) (ReplayFast.packedGroup 6 0x58c014802d02e6154c9ae83c3040e187c31392a923e203841768199032603da098c3952ebd00966b6802480e309e41be86e70cae134c17194c90c7a204440c87ab0f065c6c3dd93b706ae595c22e846108ca0f7c18082ff2dca182a012d75f072a5ccc07a9357004a04c44f089ff132601c44de4131a6ae03d4b99975f072a15cc012ca03134227bc50e89c90cae134c01294c881eb03d400883990c5903d61c99733192e0042078c14f13b100464628011075a134206dc57718690346ac081690c7e297a00fc01f059e0e8c5b9408f897237b2046c2e30c7a195413c872f03b2101ca1a94bd248e58e404785f507b61cf41ef401d81a20b8c31e8655002e5904b2886b1074e20f441d883906ce1e1c3f187a10e46532422184d9003a0e2cb0f808d1896327c62e868504ee120c1a28343067a04c2068c017003a02ae31e82e30d620e9c1b386552ca220f43f194c9088620fc3dd883b0f421e1cb20838b2c3e023464f8c5d07be1a1413d8277068a0d0c07a833d0e521cdc3b680ab01a1007600b9641003a01fe00b80012ca220f43f1964100fe0b8c32a975323ca2d0203fc65506f201fc06d80172c825cfc5b18393166501c617181d9027201c42f5833f0d3d036e06d9651107e1eec41c87ab107a1f8c3c3807f072a0e3c4b5811517d101fe03f8379002e0236171863d0caa1b8c5948c5d2ca21ac41d38345107a20ec3c987870fc61e843418685193e595ca64833d01e233840468d8728b104c6394834b053101fe03f848f04ea0e3c0a581311575052e03f827306f21c0c0a583b702f6036c1bb8b2918ba1a5c2f5833f2fa9052e1c785770262270a03fc27504f209cc32a8393059e01fca64880f238e2fb400b407f8dd2134c26b8bc900fe2eea0a4c4af25fe039a007c2e3008a35b400b8279070e477c9d2803b25c6082c00785eb119252b493741478ca657540fd404586820112069c6490df61ba4ac084fd0302529c36386cf01a6495209ec37b02d60e7c4584139874252ea099c339000504c6b20801682570bb43fc8002824f0bb41244071880e01c44014125841a16f4b598298810b05ec0424123af560f12068c2130531031e0bc80d1018d046e38a8b5e82330e2c30040bd8766104405e8ea481f703ecae581d6822f071c0db8f76809f115c084804e8223006c167410f8d8252dc002410b867e0de41ea819e813b4a4407d80df01b219b404e970e81fb067c81f83cb07a243a202fc67f0ff215f402f40f7876207240db8e5681db03b472881b51fa103b60e081ab1cb101fe326807e81d72c142b38afa81d32f942b38bce81cb2ddc2b48b7e802f2e9406d8ba9015a005c38a8ba6802f036c5d486b901ca2e2401080e901ca2e240758b9b08e2036c5d486f10d72551400b866d0dd60efc0be86332942193a075c0db175203945c480210d7218e42af875316f24f6c566979711ad0396072856717350396072857513a903a69ed8b7902b6235a072c0db175223cc47a8cff11be2b341448b7881b7036c2bb89d481b70b142b997391711032e1bb819506dd030e36680cc814f048c05381db03ca1cfc12c8445048103067998317215902fe2f586532dad02ee1af876a812b4e8c98180948167186426f40a7acf606d40d88e2a8137026c60b85651821026e2b685671855024e6128c1d2c762e32048ca1d0ade281a044c089012216042c38a8c81232a742be8a94811326844cb857b1329021e97184090c964a3424f8457290501fe233820280f7074c87b406f88d608642a4936a80db0bb40934067872e1c4400540658bd258d42f24063889a0812030c37b052d0016376800480bf0d8405d4021807e0082011c03f0045016612e81fc80af1bac0a5404d8d3614ba025c07b0575012634a93da808f1bbc04d40438a82533a020c6bd0a8a020409c8504807b151c2a4804e8073060c0194037843a1a5c0e786d8802704f40a1850702321f22005c037000f012c009819b296645e40098ffb000e3ea479681490016457c0ea8ea30122153c021975722ce1464020400b834611540848165009e001c7d48f2d029200e41218967040a327400190d52152002c01e8ea28073001c7d48f2d227a127498f8265008d004e01c80130a32001c7d48f2d2b1639ea01cc0130a323cb40038fa91cf6415400381b11f51004e0038fa90026459c29080388027004c020c45502ca042402783691cd616d425a85ff045e08e467c40399e5a001c7d48e7b03465c1c1139357259e281201bd1750b1a45e2003c0070027010482a4007a2f2001c2c69174800f01240258007027652ca003c04b08aa31fc15b8ffb009214ac294851902ba04f40e881d31d46457c02b8f2d1d4602440d1810908aa459c0098003055a03a405f80070e8610e43a7917b046e09a489e82a12151004e8b3826b039e11fc19780370bce44f48bd90d5263e0cc41f4400780723a8c0488247009a0304003874300261cb40a9913d04de09ac130917b02b21dfc86a404ba2de163c8bc404982ba05043ce8c4f1ff6012c7058f2d1ae2068c0e88ea301ca015ca0d8743009244f4366867c80af128c256940722cd012e08d8119189e3fec080832503a2074c0c4915f22f215542a784b90b1e45bcabd93d705aa0c9c5d18d0d16be0aec9e640498e9e043c0a98124808f0f3400140418b2245e201ec1a303aa)) (q (ReplayFast.packedGroup 6 0xbc62af89ae85cf00044de42e58af2281a05ecbe3185628345818c17017a30f2036c67f04f21fe42af806c85c31aa43538b3285b717ac072415f85b6057c5e185691772476440142db82be2f0c2b98bb485ab15c4039415f85aa057c5dc42d584aa2efa0afcbbf0002057c5958e5b10661eec2b38bb5007e277cba38b7081cb1b7407286d684ab0c1ca5341b7939617b44dd410b82162a7416a882909d206dc5f3930d174506de0db838905aa20bc3cc86a917460be41a0942918de082c61d81b70712311412a88310fc62a7417186a9061e2e8c2f68341160e52e41d28a1102f6593c16d8c410ca65f5c2f596d32ea6301a16dc5fb0472023499642d5a3ba06da169c2f90639026e52283070135025604a8a04859304b42b487f8858b2e4c1c38b50857f00fc04d4271811a083e09685690255054613c82708247048c9ec401f848e007c0ee81d9041e081a049c09315f103ae0e081510b06053a007c00f01d503a600780e88127003c049412d801e04b20b7c00f02dd016e007805a8577003cbd042b1801e1c42156c00f2d010aae00782f2847b003c11e41e3801e078a154c00f05c106ce00781b2854b003c15f42a1801e2fda14cc00f2eb50a5e00796828523003cb42427f801e596213dc00f267109e6007934c84ef003c99a4273801e2192137c00f10c109b600788bc84cf003c4604265801e23f2131c00f11f1097e007893484bb003c5d5425b801e2df212cc00f1741095e0078b9684a7003c582424d801e2afa124c00f1411091e0078bce8483003c609423f801e280211bc00f169908d600789b48467003c4ed4231801e2f6a117c00f166d08b60078a0e8457003c5f24227801e30b2111c00f187d08760078b6a8433003c50f4213801e2b4a103c00f171d080e0078bb283fb003c4f641fb801e285a0eec00f1841076e0078a1a83b3003c57d41d7801e31520eac00f186507460078c24839f003c61441c9801e302a0e3c00f18ad07060078aac837f003c5f941bb801e30620dbc00f188d06d60078c428363003c1cb419f801e2c9a0cdc00f16dd066600789c6832b003c5a94189801e2d720bec00f149105e60078b6682ef003c5fd4173801e2bba0b6c00f13ed058e0078b8482c3003c5a2415f801e2f020aec00f126105660078a7a82ab003c51a4153801e2a6a0a8c00f1525053e0078a888297003c4cf4139801e2aa2098c00f1871046e0078a12821b003c58540fd8dda142408640e58da6529a046c00f0e2d01b63e383ea8043003c07e80e514ba046c52d8639011a00848ec8a5500da589c3a98a4c8237003c07e80e514ba158c2af8a4f2e122952002c00508461eb207eca5f0262263407e8a53023629548ec858914a104c607e8a5302365c8c52a411b8ad2297a07ec56f14bd03960078a5d14a6296c046857100410236072808c81eb000403340e599fe01b2046ca510aea2632036c00f1446196452e806d05be0234526871701ca2954000855f14722114354838910660a4c3dd84d314a200840f683a881cb237c4c6857526ae2942046c00f14ba21dc43c828880db296c0938a2280cf003c0334025801e1c5c036400f9ada22b40078025172501fe0008a90803b2a742b589a0801f003c00e8d6d00fe00044568c3480ff003c00e8d6d115a01fc5aa8c3505c601145cc407f804a22b46178bdd0726478c61a807300020b8c2ae84d716aa0e1c956401d803a1c0c01288ad055d007600e800f000215dc03f9641010b22b44e8407f915a26fa00ec001003a01fc04280250ad22cc203fc0e506fa0e84046807e81cb09e432a837d0d1207643c085eb01e9007632a838701ca09e434483a103b258e43c085eb01ea0072072c0852c821c0c01280e4810b009404240f584c64952047c5a301e9003e2b78565004a003c07e96af011e535c5af408f804a478c9808715188a2a7461d8be7011e58e207ec00f004a03f408d8715188a2a746038c3b070e083417186ab02621e6ca148ba282631e1c3f186410c225d4a08dc0fd004a1c54085cc4500022d7a07ecd6d001e0094bbb8b5f004a30ec6038a9d061e083462284d705c6000c95592f12179003e32480fd0236003c37d8715004a2a746038c4502162e8a007c5b3004a4c0438a8a9d001e311208dc649004a4d64b15811a82170df413c82e3239a1c9c3d7820b0fc649542f58cfc81fb03f4457802517ce2ee438a801b025503f60129301115e1c545f340f58d6e034e355978281a3067c07e810b079e0f6487b40979b964f1a012d463004900b604b85930b1e44a2014c39b22b5009601494d7004a15dc014935723d219348f88195032600940f685cf2e6604c407a802d14962ce44748b4f00e22db2016c02526ae00b42ba8a8a805b00a49ab91e90c9a47c40ca852509960de4b99802501ea00b45fa8bd10cae53246e58784805b0094014846b0c9a47a48f88195093e0fc4b99813101ea0bec1c081490f5e4bd42de80d3189900a69ab80f5004a5ccc0148d6d09c607b401681390786416cae29795220a0b8c2bb973301a229ba09cc02d1ada5ccc09880f526ae04e45258b3911d22d3c4728070827315dc012402d9ada5ccc0989357005a2db45a58a47166a06fc5a1402d804a07b49ab80f502625ccc0148d6d09c60f0c4ec905b068244fc1b89206805335b49ab8131004a5ccc21285fd0a06) (q (ReplayFast.packedGroup 6 0xa8c0b2804b256a000c36a805100b248d40ab959700223844755800105d2462202cc16500964ad402880592b2e0b3202cc1652b21012e369804b0daa1542025c6d50da61b34415806b009601740398059026615bc604405d8d9a1b4c36a882b00c607d402e406380a21b4c02c86cd008e01d437786d5105601ac0b281f502f6018c4b39299099a083c1b29749148901d6a79824b2db6083a031c1970901012e9d3804b0d9a1b4c36a882b0da601ac00186d500a205940fa800112ce06940f180672db601d40cb943a80971b4c9d3804b198e01640d38239041d012e02c805102ca2914233806301ae012c3388d1d0fe6493409f4063a3a204b202ec20500cd016636993d700a3016436980070a8201440c995810135014602e805911f6059436986cd0daa107c2ef800700d6259c1b881092ae61dac0018669257216dc262820908e6014414282c880bb016447d81650da61b340038541257201740fb8171032609ac13096e70b6a000cb0097490591017603e81092ae613042db934a80b31b4c071837911f6059402c81f700ba024c0318205010605c400e82770541018e071805912de018a049c37901c601640b281f700ba25bc47d803f28aa018c9d186d5040a0c1c03b845508a24d7c30c85c7063e024a02ed69107760634107405983ea0404083810901c61b3436a805900ba007400081bf06fa04e202ec3030f4e4db4375850d00ba000c24086c480b3041c1bc88fb07860f1437787a700664ebc1818287023e060c90680f305a201641f6818481e719c41eb40e386e205940fb854105620de41dd818d0589032e021821881830e141ae40a9803a002a02dc0c100150126971816c8087016c021829700921f8c0ed82350cb25d4c0b6864b0f221e1c0a5863d04ea10640a685eb0b92082c14e943d04fe575a02dc043052e01243f1879103b608d432c811b0c6e234c33c81fb0bd65a94114814b04fe2012024c7b90086076c00082ad033208cc02d827f2da1010e33781210086028c0ed81fd0cde5e3c1cc826f04e6032a021c23303b601240b6863b0dd602a436084fb00861f5c551870f0a82135c0fd840d0eee185c32986b503f102a6124856526ae08b2024c049115a0922047c00d09f61442024c08f045a13f4047822d029601240fe866f2c52076c051826f04e6210c038404980924ee2047c12903fa076c054819904de09cc119839b011e028c065c071029502a600081da811f13c437281db02960b8c0478045023602a40fe40bd803a5eda051c0a313f602f42b78a02817b27fc05e82e6814727fc05180a7047e032c07193a7025227c40b389ab0ac62442071c9ff14061954065823f13fe18e405180a70d7a1504a5080e5049e27c2065c4fb014e0f5c35c80cb0f4e26f2065c3d7017b27fc053823f139e17b409489aa814727fc051823e814f08fc4f089cf017a26f435480a6817b00044ff40a7ad9e264a00ac341002a0b4a051c6a905cd01b69d3978f0cde1ae4aa286eb023e303c5f880a3256e3f4c2cc94430196100c20495f52472181404d8bf127de038407180f3274e028436e81a106f201b41a8830f0002029c05e82e50125032e35c9545181e5e3c375811f0146189c30c849f2906151c28b40a38c4e186424b93a70c52186491c943b0146063c0c58309019502fe08b88148127024c5e640bb87460e9c51b4089803615dc015401b805601fc00d81ed155600841d28f690002292a03fc02b0ad600ac0378577021501be015856b0051017e176805f000500ae0378995005626842b2802880df01bc31c899c80df00ac4d08029003a157c37b88310fee01bc2b3899280df13ec4ce802b13421bac55180430a821f5c387838d0042266cb6a840d017d00ae037802b132647642b4899680571c0c015857f132d01be0378703011101be381802b93420084015898b070611dc4c7402b934200ac0104033830e4eba015c29f131e1c1444588d700de2642014c029048a006e05d8021006607b403f810f0a064d6c0108033074a07b401580bb003a06c482583bf0aea03ec00d8a6081f712841454033817600ac00e899d060e00040d882c2805700ac12a899c805702ec18083bf03d2140c36091d92e4e03ecac08181056e00ac01992ed0a76112c23e8285085507a60f48021017601fe2b8807f05e90c0601083a52b8a5cb42b886b92f1e551454892b72f2a19bc53f84d306c2441217aca6309422902145d357147d02ee0c386b92cee02ec94c4245a8c600a61228a430d520a2c41987bb00420d0400e96ef132e2a642f68a2d077a00fc54088310fc610042f584d30d721c0c41086dd06e2343c27582f5036200a453242f5877a0a960bd8217842e1442145c01d2f6e2a62122c0011531048e2b182a4803b0bd418583790246597418283010716007417a830306021bbc1c58569132e161c3878a8c82470bd4185830506020e2c091828b051a09145c9430b860a0c041c4838b0d410c1617a830107120e2c1bc83052db65bc41dd869305da28840108a430746157c884430586020e241c58305131615ac521430585ea1ae43d383010716000427d8a91153215f44ce430185ea0de4b3b42ff8892460a17ac2f507160dfc53542f580020ac2127c5eb049d0a0628c812f1265093e4b1935283df0ebc638824e802b223c1ee828103de0052179c5ef13d1) (ReplayFast.packedGroup 6 0x26a4406801d250a32ca016c0270036006401385af000a0c1c05040278032004c002803f11be138c09494ed047a08048914019825252840098027001e009c00c800500aa20c43f18013115a080431c814d15e615945784027802600643818005007e009c06589af134a012c4c480c500aa20cc3dd802d0732008c1ed89a3067e4f02016c013007e56742b289ac804f004c013856b04a5009e01f80130032001400e801b00de015441987bb19661e1456583992b3a15f45644019a94204a400c803f00261c0c01a803b000a00040f1802d0abe2b2c5168027157100b6109827f02aa043412681ed041a1aac1c383df0f2e50a2013c3a50045006602e8129004e068c35c8047000a0c1c37782ed03c6006403680e106d61c3c3b9802d03c901b6a3f8215051a02d40ce9409014900660d186ef06be0d8c3878145003200b695b802c80bb04a401381a3000a0c1c0368216804f004c3818027006b0bc40654027800a0c1c1dd82a480471aa4b6c401b800a09e4171808880270a8c176800505be006c0d1802700ae0204009801b004e0d4c002800d00460d8c0cb805d006a3b1c7ac8f8f1b62044c80a854f011605d201ac03500bb3e440de8fec806b06f42c68fea80470014040801b0106004c01382a303460034ae287090dde008c01692b70f7a16bcb3b8467015e00d42b588130311008e7c38023038a06f403c8e812aa23f92013c0810036068c1518005004e00640f2832d001a131a013c01b0346020435c86ef000a023c3f740138036017407b805d0036068c15186b9002606a4aa280e08027009cace80df00f2004a013c143028a01e4013405d8036068c151805d11b6027202ec01b0346020435c8005001a015c163819325160dbc31487128047068c7c381af038a565200dc0050002024400d80050cb2012c02e846d1896134c41980a30f76008c2cb867280bb157c01485ed08ee274a014c4771381006e1dd88df007e0014b78817b2f62006c32c801d0052134c03e846d0d521a9c2af82dd00b900a618380930052159453f40938cb2024c58d8b470746157c88381190b3e4a22049c275003a196435482ef0bda58ccaee829b0bd6005c26b820b2da62e02048c70301960eec46f803f0d725bc4002809109a60aa40a78237074609d41a083870c4a4f1c0ee87b90cce1e3a048c0050cb20244103814f046e53241a08387012d02462b38c0f04b2054c0c4865d0445020e000800481030a8c093800480fb00741494075803a49f202ec12300b900ae015814a80c7007429b4055803a312a026c6a3009900f635a87a2802b168c0694005800a15ac00a403982fe00e200dd7030cce2fc200ac8ad000a00542b28a06802b0054002854b057d0056002854b055d001601e800506a6309a002c063115a00145ec857113d50016031803d115a001450393570aea3042002c0750d7200f427e8005035a4aca002c063000a15c44e24005807a0014a07807500aa018c07886a900fa217442c801b13ea22d430486430ac64d4c3db84f309ea2434417882905061e64274801480fb015435b812f0682001402a82fd00c603c414a833a80eb018c03a88ad012101d6456857101b5018ea31803d800a007403a8a0d007a00fc60b88ad0ada30aa01ecc4500fa2f8c03a8a0d115a0154002806316b61aa401e882f10521e848e391cb076a08a4317868b1605018e622807d17c601d45068055115a30ac35b8081076e2c0cb8888390e46018a040c07d17c601d440d8a0c80fb0154031882909d24c3454c4075915a15c4615406ba6ae070a02ac055173d00f600293210dea30dc321803c80c7001499097eb186e00f601e8c0480ab518c4ec401b800a27ac17d86a90e0647a40b480c1003500f6971803b00aa477c134840900c6189c2358bd30a2e1b3c01e80b70932101407f85230e16083a031c03b010d01568ef821b25c609a4204864b293e145c2808055251a127c082803c80b70e3c18184fb0652030c2884005800a06d402d856703a1016e002805b0532071a02dc005036a00fc2b581da800b309c03181db00b6140c03581c70d8227642ba81ed03a247840b4863f000a0872035c0630aee076a031d72300b7016c0e3856f03a9016e02d81db007e07442b681d480bf17ec9cb966d272a55742e6405b8ae20752025c703003a032a003c00700b6418c1ea914306f2461c0d08103009603741e4404b800e016c83183d5228609ac040804a80b7016c00383790322461c7088f3308fe017c0d181cd0396069c7558fb10862351c92782ff22fd017e1bc800700b6041c903847d25160ca202dc2b11e66001c1bc94f300be016c8a183d50626418c0c88007003a5854b24817c80b70de4003805f29e60074135821f00b605f4400964880bf0b6491a855a800f017c1bc855720c6001c8c2858d230d017e09a9142804f009c06c405d82c215740c4405989ae134c0bb405189ba4d5c502404b896607fc1ba402f805e12fa008c0bb0041001e003810908aa0594369801112ce090c028832b19ee5ce4b86820e802352cc003c0070a821b4c0b2804b256a0144ae2959706a200044ec801107de2bfc4d983a50501004636685bf0ed6017a003c6d300a2001c35c870c800f150436a86d302ca012c028800703ee5714acb807d03261b34110879d2b0206e404a80a71cd60c7a003c6d3000e)))) (q (q (ReplayFast.packedGroup 6 0x6600785650ace15ac0168240801f00640118047001e0064011804701d20064011804705be006c02484e300b218ec6af82ed1a61012622e845f0375011eb9183bf2e59008e175801980020064b7b80470036012426b8022809301243eb4023a3b21bac01180150dd62a8c387811d00ae3fcc0d59042809300542d78ced0b5a1f6411280ec808f5bdc00a856b0aea01ac0dd4023871a2a8a00cc01904b6005c01f80230732098c132820700e20082011c6e7002e00fcb7b801b0c76303c14882070426097422e827d028d00661a0801b0c76008c01f804700020d0400c8567046d011eb7b86c1092a4b6411782b1049a189c13e82df085a07bc0bc402380d60d0401140438ad608aa011c0150ad600040c4401b8046006c00a804702be010c0e4801705fa00140a48158808f008c02180130391006e00280430046072402380730026057cb7b801a808f008c02181c904be0574002801302be011c01f817702c60e6c0388158803700040b981610036588a023c5710029008e01180430092011c2b28c06808f011ca318014809322b4039404785aa008c021856b180e1af42a0939d01ca47640f094d080470014009815f004600540ad80888047004c01f804719fe008a023d46319fe012405e882909d2004c0af8001008e20942b38aea8093004c0af86a90002011e5598123119e23341594043915a200a01cc01d03360e1c0e04037a886013a01ac1f30131005e00a86b9006a001400980370106005c18380390aea2dca01cc0390ad62c7a01cc39f0c721aa49c888b502d620445c380612dc65da200bc0050026020c01b80350d72005401c83070086011c00b80e50bd617ec23d802129b649bc3548819162e1eec073404780260074031883125ea1e1c02384cb056a0084171815b024a2c5a023c013105213a402388310fc618e435c82db0ced011e308865716e62c6c1cf888e80870c1c009801d0d7211e402180fd01ca52fc9ce404389ae03942f585fb08f60ae458e4039806a070a01bc037000a1ae400a876b05ee00e40a480208073004c12d4037802a15ac12c4035a6ae00d40028013002a15ac00a8b7702b601fa01ac0150ad64d5c12c403183da18fa016c03f00290026006808c800f0b8c00191bf00ce0b5c0038399001205ec0c9801525d202fa004d1bf26e2019c143800906ee207c016400785ae0b8c0018035002a019c00991bf00124ba400393b3032602fa003c2d705c6000c01a8009237e4ba400a93710152002c1c38007033e0af416080ef256a0a9a004c067237e4dc43778009104e005401886df0a82050c95a809e806300548df9663020e027c9998142801300548df8009006e1f0c018809e806b46fc9b88067076e207c0bd964f005b46fc9998009006e050401881de8057023407a4029978e2bcc49e893f0511008e0af891f12460a245734015800a008c009808d002a020c011801300522724354801d1cb620bc3cc89dd2852082c41887e3005604dc1718a150006477c8df89f926e2332421a97528053008c00a8083005a1aa42b48028805b005400e97b70ade20a48e396510109008e016802313de15bc45689e28047020c01689bb002a1ae401a82cf0cde272c0159501004500d600a8083036e00b6015802d115a0142016c00500020d4c00a83070d720b8c00e81b1005a43fc019c58d21f900b68df84bd256a130a00ac035023600b41198043019600e401980cb0d621b8c00a802a806706640198569045900e601680cb00721af4124857b08ee08b201cc4ef0dde032c02380cd0612092c13d4035800a052c065865504661ac41d3925f107a1f8ca6484cb05c618f41b385eb005a59040cc87f70f2200d40fd8607046a00e411492050bb21724b69840d02da5cbc05188a705964ff201cc23301961ac41d3800524be20f40a587e305c618f41b385eb0072028cb9780488073001401c804302960b8c0468002807300140a58233019659040cc83a70d62195492f883d0fc653242658791006a07ec3038235005a00e4025804d051e05b2026c0cb04661ac41d3800524be20f43f1814b05c61954ba9404b85824ff201cc23301961ac41d3800524be20f43c8814b006a07ec30382350fc659040cc82e30c7a0d9c2f580390ce21954a6484cb005a012c3d386bd249a50442e3805502da02cc2938950809708cc06586b1074e001492f883d0f22052c01a81fb0c0e08d43f1964103320b8c31e83670bd600e4338802d050e1954a6484cb06061bbc34a804d00960154387956480ab171c2e6861f2cca1312025c67105a212ec06a80cf0c9602e40b689511546559201cc0a324725cbcb5e816c806b0014021814b0196195411986b1074e497c41e87e329920b8c31e83670bd600b4b20819906061e4437786e3272e1aec2d583ed006a34842ef83c5046a0bb405188351a5a129201ac043019608cc3588005029659040cc802d04520eac11a823b00724eba016c23301960e9c358827303fa001492f883d107220fc3c387e30f561eec08a802a804f0234005401b82c60d040b0401983120d0412c40118026009400d8013000a1bbc00e8027146e004402d8018804f0014009808d05ad006e009812d0026001404682d70ade28aa00cca210b960082009c01302520bb2009c4770252004c00c823d004e001400d802d224602c426b8a2702e6) (ReplayFast.packedGroup 5 0x8400f845b1122118c26980010312012400d860d00261afc11581f104a6008c06380332bc100be000800d08b622440c4803702a500ae11b802f040d008601f800d011a054401f808d007e000400680f506a65b6c929802b06f2001c16c81c108ea008201bd64104b100d606380692f0900ce33580090d7613fc032823b03cd007e01388ad003e47ac522401f804e0234663801f0472069c35d88ad0cd60004006805909c6362c0198035050e5e1402f932b03661b549844035801a0062019c00d00b2138c83e8211076e03d2017d641029d00ae11796db000e05f2013c6b92dda007e001800d003e0042011c00d2dee008c00fc1d904ce09b4109839b00e20552001c01f000602b40068013001e1bac000800915461c3c3eb84ff02764e3ca6584470856303c33381d30912136a011c00d00265c8c0744003803e023416f80030546000426a9332803f007c0118001001a00ac013819b046e160c0ca402b8406095c2c18206804f03ac1a082f907461964b20803d03ad007e0118001001a004ca3183070d720b7c151816f003e009c12c857904ad009e12882f30461008e0118659000200340128013001e518c9d282b103620d1c01780e8804b0a8c006802480470034103825728c615e412c400d803a009cbdb8829238e20c43f18023001a518c31c814d05c60084b2885670215009e01185670d521a9c011800d28c6042c0008b1f2ca220f43f18a432e5e02aa011c00d28c60074011808d004e00ac3548001000e290a015c00d011a518c011812b28c60034011810b003a5edc41491c72ca200cc015800d003a009c04694630046042c25c9691000e0082015c01d2f6e20a48e3965124be1abc01581f3172100cea31800d0046042c00e80332f6e20a48e39651170d00ce3548001168d00ae00e86392c3e01d45ce40238046007431c855f0dee20a48e3800d004e0234015838f2f0a001c010965115161594929868b006a2a52015c00d0055004600882ce80530234033400d8002004c0d8800d09a61ae401f801328c65bb40118028801b003435c803f003a00cc0f584c303ea5e54b31826b0db900ce006803f28c6007431c803700660e641de804d21fa4b342ca96748067003435c803f28c60074b768c0f15ee0134019846c806f003435c8001007e518c00e96f7008e0e646078041006e012c87d804d80460322025d4430b625d8201bc32301a22a1401b84490d65011eb7b800d28c600740118aa30586032403d400d801a02a2016c56308d9008e00080230abe06c4158802705da15ac2b38015007e225c87f40238a96004c13840198056003e12a800f0032089c2b8802d0575)) (q (ReplayFast.packedGroup 3 0x4dac01d8052801b0074001801708f2044432c82df0bda03e4016400b8052001e00180130016007404680070111002e009808d038200e4003c0070015000e00680210046009c0078003004a0042001c003001e023407a80c7003e00840bd83b7103e00d4bd888ad00ee062a001c027001e02340108001001a006c22e8003002215cc00c96db000e0702013c00f011a0d4c07a400f803e0084000800d0026003ca31802708b60aac2318087031204c43f48152803f0084006801f0047008c0e7814f001a00840098247000208dc1718045040d008e0068021000200aa00fc021003e116c4488463004600bc0854023801a) (q (ReplayFast.packedGroup 2 0x5c17e801502920222003c00b0012001c00c8003002e0bf400a800d0682003c00881ed027900460018017002a0bf40a48152801f000c00b801523d205a4018400d829205f2004c00b000e00240018015001a091c9ab8042801b000c2ba80148013003400d8003002a005c1d281ed011203d4404800905c2) (ReplayFast.packedGroup 0 0xa000c00a85770002002c00480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33086 : (runProg 6 (evenMask 217) (s33086,get4 s33086 0) p33086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,Z7371,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5678,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2706 124),(R Z6835 u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4144 u86 86),Z7481,(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R Z5140 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨(R u57 Z2914 57),Z6972,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4368 u91 91),Z7650,(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6361,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7091 u74 74) u110 110),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4718 u120 120),Z7785,(R u78 Z632 78)⟩,⟨Z1505,(R Z5443 u91 91),Z1505,Z1505⟩,⟨(R u47 Z2417 47),(R Z6650 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3527,Z7221,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,Z7411,(R u65 Z25 65)⟩,⟨(R Z913 u86 86),(R Z5057 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z6874 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4186 u86 86),Z7520,(R u65 Z218 65)⟩,⟨Z1102,(R Z5181 u86 86),Z1102,Z1102⟩,⟨(R Z1976 u110 110),(R Z6100 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2943 121),Z6999,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4470,Z7673,(R Z436 u74 74)⟩,⟨Z1316,(R Z5321 u91 91),Z1316,Z1316⟩,⟨(R u47 Z2207 47),(R Z6434 u110 110),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3325,(R Z7122 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4920 u86 86),Z7825,(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z5486 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6733 u74 74),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3575,(R Z7247 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4052 u86 86),Z7436,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z967 u91 91),(R Z5079 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z5831,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z6909,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z303,Z4247,(R (R Z7563 u64 64) u110 110),Z303⟩,⟨Z1163,Z5207,Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6174,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7036 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4524,Z7703,(R Z543 u91 91)⟩,⟨(R u32 Z1395 32),Z5357,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6494,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3384,(R (R Z7157 u64 64) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u47 Z720 47),Z4944,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5530,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2599,Z6773,Z2599,Z2599⟩,⟨Z3633,Z7281,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4113,Z7459,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z5103 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1883 53),Z5966,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2820 53),Z6941,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z333,Z4306,(R Z7622 u64 64),Z333⟩,⟨Z1195,(R Z5231 u120 120),Z1195,Z1195⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7069 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4644,Z7742,(R u68 Z581 68)⟩,⟨Z1475,(R Z5404 u120 120),Z1475,Z1475⟩,⟨Z2356,Z6545,Z2356,Z2356⟩,⟨Z3430,Z7188,Z3430,Z3430⟩⟩,⟨⟨(R Z753 u111 111),Z4968,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5561,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2659,Z6804,Z2659,Z2659⟩,⟨Z3753,(R Z7319 u64 64),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,Z7390,(R u1 Z11 1)⟩,⟨Z859,Z5027,Z859,Z859⟩,⟨(R u106 Z1755 106),(R Z5704 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2722 53),Z6846,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4160 u86 86),(R Z7488 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R Z5146 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u57 Z2922 57),Z6976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4388,(R Z7656 u110 110),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5299 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3246,(R Z7102 u74 74),Z3246,Z3246⟩⟩,⟨⟨Z637,(R Z4904 u86 86),(R Z7796 u64 64),Z637⟩,⟨(R u32 Z1513 32),(R Z5458 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2421 47),Z6668,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3534,Z7229,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7423,(R u65 Z29 65)⟩,⟨Z917,(R Z5062 u86 86),Z917,Z917⟩,⟨Z1813,Z5752,Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R Z6883 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4196 u91 91),(R Z7530 u64 64),(R Z249 u14 14)⟩,⟨Z1134,(R (R Z5188 u86 86) u120 120),Z1134,Z1134⟩,⟨Z1984,(R Z6122 u74 74),Z1984,Z1984⟩,⟨(R u57 Z2953 57),Z7007,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4480,(R Z7678 u110 110),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5326 u91 91),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2224,Z6453,Z2224,Z2224⟩,⟨Z3351,(R Z7131 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z708,Z4925,(R Z7832 u64 64),Z708⟩,⟨(R u32 Z1561 32),(R Z5498 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6743 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,(R Z7256 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4065,(R Z7443 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R Z5086 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5855,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z6915,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z310,Z4258,Z7572,Z310⟩,⟨Z1169,(R Z5213 u91 91),Z1169,Z1169⟩,⟨(R Z2029 u111 111),Z6210,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 Z3086 124),(R Z7042 u74 74),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4540 u120 120),(R Z7711 u64 64),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z5368,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6512,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3390,(R (R Z7162 u64 64) u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u47 Z725 47),Z4951,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u32 Z1608 32),Z5536,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2608 u122 122),Z6782,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3642,(R Z7288 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4118,Z7466,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z5110 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z5982,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),Z6947,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4311,Z7633,(R u4 Z340 4)⟩,⟨Z1205,Z5249,Z1205,Z1205⟩,⟨(R (R Z2080 u112 112) u120 120),Z6316,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7073 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,Z4686,Z7754,Z599⟩,⟨Z1481,Z5411,Z1481,Z1481⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z6554 u110 110),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3446,Z7193,Z3446,Z3446⟩⟩,⟨⟨Z758,Z4974,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6816,Z2665,Z2665⟩,⟨Z3776,Z7337,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7400,(R u1 Z15 1)⟩,⟨Z887,Z5035,Z887,Z887⟩,⟨Z1782,(R Z5721 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z6855 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4168 u86 86),Z7502,(R u1 Z186 1)⟩,⟨Z1087,(R (R Z5161 u86 86) u120 120),Z1087,Z1087⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R Z6981 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,(R Z7663 u110 110),(R u1 Z389 1)⟩,⟨Z1299,(R Z5308 u120 120),Z1299,Z1299⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z6400 u64 64),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R Z3261 u111 111),(R Z7110 u74 74),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4909 u86 86),(R Z7807 u64 64),(R u78 Z680 78)⟩,⟨Z1533,(R Z5473 u91 91),Z1533,Z1533⟩,⟨(R u48 (R u47 Z2458 47) 48),(R Z6710 u64 64),(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,⟨Z3540,(R Z7234 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7427,(R u65 Z33 65)⟩,⟨Z938,(R Z5068 u86 86),Z938,Z938⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z6889 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4212,(R Z7545 u64 64),(R Z254 u14 14)⟩,⟨Z1146,Z5194,Z1146,Z1146⟩,⟨Z2004,(R Z6142 u74 74),Z2004,Z2004⟩,⟨(R u57 Z3012 57),Z7022,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z514,Z4505,(R (R Z7684 u64 64) u110 110),Z514⟩,⟨Z1346,Z5332,Z1346,Z1346⟩,⟨(R Z2236 u111 111),Z6469,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3357,(R Z7143 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u47 Z712 47),Z4931,(R Z7838 u110 110),(R u47 Z712 47)⟩,⟨Z1566,(R (R Z5505 u91 91) u120 120),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6752,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7264 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4088,(R Z7449 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5091 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5864 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z6921,Z2806,Z2806⟩⟩,⟨⟨Z321,Z4268,Z7586,Z321⟩,⟨Z1178,(R (R Z5218 u91 91) u120 120),Z1178,Z1178⟩,⟨Z2033,Z6253,Z2033,Z2033⟩,⟨(R u124 Z3096 124),(R Z7051 u74 74),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4590,Z7721,(R u4 Z557 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5382,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2320,Z6528,Z2320,Z2320⟩,⟨Z3417,(R (R Z7168 u74 74) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z736,(R Z4957 u91 91),Z736,Z736⟩,⟨(R u32 Z1614 32),Z5541,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3649,Z7296,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4126 u86 86),(R Z7470 u110 110),(R u68 Z164 68)⟩,⟨Z1018,(R Z5127 u86 86),Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z6002,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),Z6957,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4340 u91 91),(R Z7639 u110 110),(R u4 Z347 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5259,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z6330,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,(R (R Z7078 u74 74) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R Z622 u14 14),(R Z4694 u120 120),(R Z7759 u110 110),(R Z622 u14 14)⟩,⟨Z1496,(R Z5419 u91 91),Z1496,Z1496⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6568 u64 64),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3493,Z7197,Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4991,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2672,Z6823,Z2672,Z2672⟩,⟨Z3784,(R Z7342 u64 64),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,Z7405,(R u65 Z21 65)⟩,⟨Z892,Z5050,Z892,Z892⟩,⟨Z1790,Z5730,Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z6869,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4175 u86 86) u120 120),Z7510,(R u65 Z208 65)⟩,⟨Z1097,(R (R Z5168 u86 86) u120 120),Z1097,Z1097⟩,⟨(R Z1972 u110 110),Z6078,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2939 121),Z6990,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4416,Z7668,(R u65 Z427 65)⟩,⟨Z1308,(R Z5315 u91 91),Z1308,Z1308⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3317,(R (R Z7114 u74 74) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4915 u86 86),Z7818,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1553,(R Z5480 u91 91),Z1553,Z1553⟩,⟨(R u48 Z2465 48),Z6725,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3566,Z7240,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,Z7432,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R (R Z5073 u86 86) u91 91),Z950,Z950⟩,⟨(R u4 Z1828 4),Z5826,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4238 u120 120),(R Z7553 u110 110),(R Z277 u86 86)⟩,⟨Z1156,Z5200,Z1156,Z1156⟩,⟨Z2013,(R Z6162 u74 74),Z2013,Z2013⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7027 u110 110),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z526,Z4510,Z7691,Z526⟩,⟨Z1363,Z5339,Z1363,Z1363⟩,⟨(R Z2240 u111 111),Z6486,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3375,(R (R Z7151 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z4937 u91 91),(R (R Z7845 u64 64) u110 110),Z716⟩,⟨Z1594,Z5524,Z1594,Z1594⟩,⟨Z2582,Z6762,Z2582,Z2582⟩,⟨Z3617,Z7276,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4105 u120 120),Z7454,(R u4 Z149 4)⟩,⟨(R u4 Z989 4),(R (R Z5097 u86 86) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z5914,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z6935,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z328,Z4284,Z7603,Z328⟩,⟨Z1182,Z5226,Z1182,Z1182⟩,⟨Z2046,(R Z6292 u64 64),Z2046,Z2046⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7062 u74 74),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4620,(R (R Z7729 u64 64) u110 110),(R u4 Z564 4)⟩,⟨Z1470,Z5392,Z1470,Z1470⟩,⟨(R Z2346 u110 110),Z6534,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩,⟨⟨Z743,(R (R Z4962 u91 91) u120 120),Z743,Z743⟩,⟨(R u32 Z1623 32),(R Z5555 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2639,(R Z6792 u64 64),Z2639,Z2639⟩,⟨Z3689,Z7305,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4131 u86 86) u91 91),(R Z7475 u110 110),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R (R Z5134 u86 86) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨(R Z2881 u64 64),Z6961,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4361 u91 91),Z7644,(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5264 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z6346 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3183,(R Z7084 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z627 78),Z4706,(R (R Z7765 u64 64) u110 110),(R u78 Z627 78)⟩,⟨Z1500,(R Z5425 u91 91),Z1500,Z1500⟩,⟨(R u47 Z2412 47),(R Z6626 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3501,Z7203,Z3501,Z3501⟩⟩,⟨⟨Z811,Z5001,Z811,Z811⟩,⟨(R Z1737 u42 42),Z5654,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2691 u60 60),(R Z6828 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3792,Z7356,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7384 u110 110),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z5011,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),Z5679,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2707 124),Z6837,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4146 u86 86),(R Z7482 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R Z5142 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,Z6038,Z1939,Z1939⟩,⟨(R u57 Z2916 57),Z6973,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4374,(R Z7651 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5288 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3211,(R Z7093 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),(R Z4720 u120 120),(R Z7786 u64 64),(R u78 Z633 78)⟩,⟨Z1507,(R Z5445 u91 91),Z1507,Z1507⟩,⟨(R u47 Z2418 47),Z6654,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3528,Z7225,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7414,(R u65 Z26 65)⟩,⟨Z914,(R (R Z5058 u86 86) u91 91),Z914,Z914⟩,⟨Z1802,Z5746,Z1802,Z1802⟩,⟨(R u117 Z2742 117),Z6876,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4188 u86 86),Z7525,(R u65 Z219 65)⟩,⟨Z1129,(R Z5182 u86 86),Z1129,Z1129⟩,⟨Z1977,(R Z6110 u74 74),Z1977,Z1977⟩,⟨(R u121 Z2944 121),(R Z7000 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4471,(R Z7674 u110 110),(R Z461 u14 14)⟩,⟨Z1319,(R Z5322 u91 91),Z1319,Z1319⟩,⟨Z2217,(R Z6446 u64 64),Z2217,Z2217⟩,⟨Z3331,(R (R Z7124 u74 74) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z705,Z4921,(R Z7826 u64 64),Z705⟩,⟨(R u32 Z1558 32),(R Z5487 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6736 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,Z7251,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4058,Z7438,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u91 91),(R Z5080 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5833 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z6910,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,Z4250,(R Z7566 u64 64),Z304⟩,⟨Z1165,(R Z5208 u91 91),Z1165,Z1165⟩,⟨Z2026,Z6193,Z2026,Z2026⟩,⟨(R u121 Z3039 121),(R Z7037 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4530,(R Z7704 u64 64),(R Z544 u91 91)⟩,⟨(R u32 Z1399 32),(R Z5359 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2276 124),Z6498,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3385,(R Z7158 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z722,Z4946,Z722,Z722⟩,⟨(R (R Z1602 u91 91) u96 96),Z5531,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2602,Z6777,Z2602,Z2602⟩,⟨Z3635,(R Z7282 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4114,(R Z7460 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z5106 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R Z6942 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z4308,Z7625,Z334⟩,⟨(R u32 Z1197 32),Z5233,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6309,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7070 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4646,Z7748,(R u68 Z589 68)⟩,⟨Z1476,Z5406,Z1476,Z1476⟩,⟨(R u48 Z2362 48),Z6546,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3441,Z7189,Z3441,Z3441⟩⟩,⟨⟨(R Z754 u111 111),Z4970,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1659,(R Z5562 u120 120),Z1659,Z1659⟩,⟨Z2660,(R Z6805 u64 64),Z2660,Z2660⟩,⟨Z3756,Z7330,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7397 u64 64),(R u1 Z12 1)⟩,⟨Z864,Z5028,Z864,Z864⟩,⟨Z1761,Z5707,Z1761,Z1761⟩,⟨(R u53 Z2723 53),(R Z6847 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4165 u86 86),Z7490,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5147 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R u57 Z2926 57),Z6977,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4392,(R Z7659 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z6386 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3258 u111 111),(R Z7105 u74 74),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z639,(R Z4905 u86 86),Z7801,Z639⟩,⟨(R u32 Z1515 32),(R Z5459 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2427 47),(R Z6672 u64 64),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3536,Z7230,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7424,(R u65 Z30 65)⟩,⟨Z922,(R Z5064 u86 86),Z922,Z922⟩,⟨Z1814,(R Z5792 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R Z6884 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4198,Z7533,(R Z250 u14 14)⟩,⟨Z1135,(R (R Z5189 u86 86) u120 120),Z1135,Z1135⟩,⟨(R u47 Z1986 47),(R Z6126 u74 74),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2955 57),(R Z7008 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4484,Z7680,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5328,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2225,Z6454,Z2225,Z2225⟩,⟨Z3352,(R Z7135 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u47 Z709 47),Z4926,(R Z7833 u110 110),(R u47 Z709 47)⟩,⟨(R u32 Z1562 32),(R Z5501 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6746 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4067,Z7444,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z5087 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5856,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z315,Z4260,Z7576,Z315⟩,⟨Z1172,(R Z5214 u91 91),Z1172,Z1172⟩,⟨Z2030,(R Z6218 u110 110),Z2030,Z2030⟩,⟨(R u124 Z3087 124),(R Z7047 u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4546,Z7712,(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),(R Z5369 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,⟨Z3412,(R (R Z7163 u74 74) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z732,(R Z4952 u91 91),Z732,Z732⟩,⟨(R u32 Z1609 32),Z5537,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2609,Z6784,Z2609,Z2609⟩,⟨Z3644,(R (R Z7289 u64 64) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4120,(R Z7467 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z5111 u86 86) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z5986,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z6948,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4312,Z7634,(R u4 Z341 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5250,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6322,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7074 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z615,Z4687,(R Z7755 u110 110),Z615⟩,⟨Z1485,(R Z5413 u120 120),Z1485,Z1485⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6561,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3488,Z7194,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z764 32),(R Z4975 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1698 65),Z5576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6818,Z2666,Z2666⟩,⟨Z3778,Z7338,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,Z7401,(R u1 Z17 1)⟩,⟨Z888,Z5045,Z888,Z888⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨(R u53 Z2732 53),(R Z6862 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4172 u86 86),Z7506,(R u65 Z202 65)⟩,⟨Z1088,(R Z5163 u86 86),Z1088,Z1088⟩,⟨Z1966,Z6066,Z1966,Z1966⟩,⟨(R u121 Z2936 121),Z6984,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4406 u120 120),Z7665,(R u1 Z392 1)⟩,⟨Z1300,(R Z5309 u120 120),Z1300,Z1300⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6402,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3263 u111 111),(R Z7111 u74 74),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4910 u86 86),(R Z7813 u110 110),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),(R Z5476 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6716,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3543,Z7236,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7428,(R u65 Z34 65)⟩,⟨Z940,(R (R Z5069 u86 86) u120 120),Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z5812 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z6890 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4220,Z7546,(R u78 Z256 78)⟩,⟨Z1151,Z5196,Z1151,Z1151⟩,⟨Z2007,(R Z6146 u74 74),Z2007,Z2007⟩,⟨(R u57 Z3013 57),(R Z7023 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z515,Z4506,(R Z7687 u64 64),Z515⟩,⟨Z1347,Z5334,Z1347,Z1347⟩,⟨(R Z2237 u111 111),Z6470,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3359,(R (R Z7144 u64 64) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z713,(R Z4933 u120 120),(R (R Z7839 u64 64) u110 110),Z713⟩,⟨Z1567,(R Z5508 u91 91),Z1567,Z1567⟩,⟨Z2560,Z6753,Z2560,Z2560⟩,⟨Z3613,Z7266,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4090,Z7451,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5093 u86 86) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z5865 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z6931 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z322,Z4270,Z7595,Z322⟩,⟨Z1179,(R Z5220 u91 91),Z1179,Z1179⟩,⟨(R u48 Z2038 48),Z6266,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3097 124),(R (R Z7052 u64 64) u74 74),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4592,(R Z7722 u64 64),(R u4 Z560 4)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6530 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3418,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z737,(R Z4958 u91 91),Z737,Z737⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4127 u86 86),Z7472,(R u68 Z165 68)⟩,⟨Z1023,(R Z5129 u86 86),Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2872,(R Z6958 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z351 4),(R Z4345 u91 91),Z7641,(R u4 Z351 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5260,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2097 57),(R Z6334 u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3179 u64 64),(R Z7080 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4696 u120 120),Z7761,(R Z623 u14 14)⟩,⟨Z1497,(R Z5420 u91 91),Z1497,Z1497⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6578,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3495,(R Z7198 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z785 78),Z4993,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1724,(R Z5582 u120 120),Z1724,Z1724⟩,⟨Z2678,Z6824,Z2678,Z2678⟩,⟨Z3786,Z7347,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7406,(R u65 Z22 65)⟩,⟨Z899,(R Z5052 u120 120),Z899,Z899⟩,⟨Z1791,Z5731,Z1791,Z1791⟩,⟨(R u117 Z2738 117),(R Z6870 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4176 u86 86) u120 120),(R Z7511 u64 64),(R u65 Z212 65)⟩,⟨Z1098,(R Z5170 u86 86),Z1098,Z1098⟩,⟨Z1973,(R Z6086 u110 110),Z1973,Z1973⟩,⟨(R u121 Z2940 121),(R Z6991 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R Z7669 u110 110),(R u65 Z428 65)⟩,⟨Z1310,(R Z5316 u91 91),Z1310,Z1310⟩,⟨(R u47 Z2194 47),Z6414,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3319,(R Z7116 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4916 u86 86),(R Z7819 u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5482 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2467 48),(R Z6727 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3568,Z7242,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R Z7433 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z5074 u86 86),Z956,Z956⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z6902,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z4240 u120 120),Z7555,Z281⟩,⟨Z1158,Z5202,Z1158,Z1158⟩,⟨Z2016,(R Z6164 u74 74),Z2016,Z2016⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7029,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z532,Z4520,Z7695,Z532⟩,⟨Z1364,Z5352,Z1364,Z1364⟩,⟨(R Z2241 u111 111),(R Z6490 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3376,(R Z7152 u74 74),Z3376,Z3376⟩⟩,⟨⟨Z717,Z4938,(R Z7848 u64 64),Z717⟩,⟨Z1595,Z5526,Z1595,Z1595⟩,⟨Z2583,(R Z6763 u64 64),Z2583,Z2583⟩,⟨Z3619,(R Z7277 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4106 u120 120),Z7455,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z6937,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z329,Z4290,(R Z7604 u64 64),Z329⟩,⟨(R u32 Z1184 32),Z5227,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u48 Z2047 48),Z6294,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7066 u74 74),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4632,Z7735,(R u4 Z566 4)⟩,⟨Z1471,(R Z5393 u120 120),Z1471,Z1471⟩,⟨(R Z2347 u111 111),Z6537,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3425,Z7182,Z3425,Z3425⟩⟩,⟨⟨Z745,(R Z4964 u91 91),Z745,Z745⟩,⟨(R (R u32 Z1628 32) u64 64),Z5557,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2645,Z6794,Z2645,Z2645⟩,⟨Z3726,(R Z7306 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4132 u86 86) u91 91),Z7477,(R u68 Z169 68)⟩,⟨(R u53 Z1033 53),(R Z5136 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1928,(R Z6026 u64 64),Z1928,Z1928⟩,⟨(R Z2883 u64 64),Z6965,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4362 u91 91),Z7646,(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6348 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7087 u74 74),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z628 78),Z4708,(R Z7768 u64 64),(R u78 Z628 78)⟩,⟨(R u32 Z1501 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2413 47),Z6630,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3503,Z7209,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),Z5003,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z5661,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2694 124),Z6831,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3793,(R Z7361 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,Z7386,(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z5021,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z5683 u120 120),Z1750,Z1750⟩,⟨(R Z2715 u120 120),(R Z6838 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4148 u86 86),(R Z7484 u110 110),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R Z5143 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6042,Z1942,Z1942⟩,⟨(R u57 Z2918 57),Z6974,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4376,Z7654,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5290,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3233 u64 64),(R (R Z7094 u64 64) u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4730,(R Z7790 u64 64),(R u78 Z634 78)⟩,⟨Z1509,(R Z5452 u91 91),Z1509,Z1509⟩,⟨(R u47 Z2419 47),(R Z6658 u110 110),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3530,Z7227,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7421,(R u65 Z27 65)⟩,⟨(R Z915 u86 86),(R Z5059 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1803,(R Z5748 u120 120),Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R Z6879 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,Z4190,(R Z7527 u110 110),Z225⟩,⟨Z1130,(R Z5185 u86 86),Z1130,Z1130⟩,⟨Z1981,(R Z6112 u74 74),Z1981,Z1981⟩,⟨(R (R u121 Z2945 121) u122 122),Z7002,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4477,Z7676,(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,(R (R Z5323 u91 91) u120 120),Z1325,Z1325⟩,⟨Z2219,(R Z6448 u64 64),Z2219,Z2219⟩,⟨Z3339,(R Z7126 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z706,(R Z4922 u91 91),(R Z7828 u110 110),Z706⟩,⟨(R u32 Z1559 32),(R (R Z5495 u91 91) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6737 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R Z7253 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u91 91),(R Z7440 u110 110),Z88⟩,⟨(R Z969 u91 91),(R Z5082 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5834 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z6912,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z306,Z4252,Z7567,Z306⟩,⟨Z1166,(R Z5210 u91 91),Z1166,Z1166⟩,⟨(R Z2027 u111 111),Z6194,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u124 Z3083 124),(R Z7038 u74 74),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4536,Z7706,(R Z545 u91 91)⟩,⟨(R u32 Z1400 32),Z5361,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2278 124),Z6506,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3386,(R (R Z7159 u74 74) u110 110),Z3386,Z3386⟩⟩,⟨⟨(R u47 Z723 47),(R Z4948 u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5533,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2605,Z6779,Z2605,Z2605⟩,⟨Z3637,Z7285,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4115,Z7461,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z5107 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),Z5974,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2822 53),Z6944,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4309,(R Z7628 u110 110),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),Z5234,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2078 u112 112),Z6310,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7071 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4648,Z7752,(R u68 Z590 68)⟩,⟨Z1478,Z5407,Z1478,Z1478⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6549,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3443,Z7190,Z3443,Z3443⟩⟩,⟨⟨(R Z756 u111 111),Z4971,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6806,Z2661,Z2661⟩,⟨Z3759,Z7333,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7398,(R u1 Z13 1)⟩,⟨Z882,(R Z5032 u120 120),Z882,Z882⟩,⟨Z1765,Z5717,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z6852 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4166 u86 86),Z7499,(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R Z5157 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u57 Z2927 57),(R Z6978 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,Z4398,Z7660,Z384⟩,⟨(R Z1282 u91 91),Z5302,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2164 106),Z6394,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3259,(R Z7107 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z641,(R (R Z4906 u86 86) u91 91),(R Z7802 u64 64),Z641⟩,⟨Z1518,(R (R Z5460 u91 91) u120 120),Z1518,Z1518⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z6694 u110 110),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨Z3538,Z7232,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7425,(R u65 Z31 65)⟩,⟨Z928,(R Z5065 u86 86),Z928,Z928⟩,⟨Z1815,Z5794,Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z6885 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,Z4206,(R Z7538 u64 64),Z251⟩,⟨Z1137,(R Z5192 u86 86),Z1137,Z1137⟩,⟨(R u47 Z1995 47),(R Z6129 u74 74),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z3010 57),(R Z7015 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R Z4498 u120 120),(R Z7681 u64 64),Z493⟩,⟨(R (R Z1339 u74 74) u122 122),Z5329,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2230,Z6457,Z2230,Z2230⟩,⟨Z3353,(R (R Z7136 u64 64) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z710,Z4928,Z7835,Z710⟩,⟨(R u32 Z1563 32),(R Z5502 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6747 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7261 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4080,Z7447,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5088 u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5859 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),Z6917,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z316,Z4265,(R Z7577 u64 64),Z316⟩,⟨Z1176,(R Z5216 u91 91),Z1176,Z1176⟩,⟨Z2031,(R Z6230 u64 64),Z2031,Z2031⟩,⟨(R u124 Z3088 124),(R Z7048 u74 74),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4548,Z7716,(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),Z5371,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u47 Z2296 47),(R Z6518 u110 110),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨Z3413,(R Z7165 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z733,(R Z4954 u91 91),Z733,Z733⟩,⟨(R u32 Z1611 32),(R Z5538 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2610 u122 122),Z6785,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,(R Z7292 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4122 u86 86),Z7468,(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z5113 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z5989,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z6953,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4314 u91 91),Z7635,(R u4 Z345 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5254 u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6326,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7076 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4690,Z7757,(R Z620 u14 14)⟩,⟨Z1487,(R Z5414 u120 120),Z1487,Z1487⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6562,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z4977,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u65 Z1700 65),(R Z5577 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6821,Z2667,Z2667⟩,⟨Z3780,(R Z7339 u110 110),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7402,(R u1 Z18 1)⟩,⟨Z889,Z5046,Z889,Z889⟩,⟨Z1788,Z5724,Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6867,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4173 u86 86) u120 120),Z7507,(R u65 Z206 65)⟩,⟨Z1090,(R Z5164 u86 86),Z1090,Z1090⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4408 u120 120),(R Z7666 u64 64),(R u1 Z398 1)⟩,⟨Z1302,Z5312,Z1302,Z1302⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6406,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u124 Z3291 124),(R Z7112 u74 74),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4912 u86 86),(R (R Z7814 u64 64) u110 110),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R (R Z5477 u91 91) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6719,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3546,(R Z7237 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7429,Z35⟩,⟨Z941,(R Z5071 u86 86),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5813 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z6895 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),Z4230,(R Z7551 u64 64),(R u78 Z263 78)⟩,⟨Z1152,Z5197,Z1152,Z1152⟩,⟨Z2009,(R Z6148 u74 74),Z2009,Z2009⟩,⟨(R u57 Z3014 57),Z7025,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,Z4507,Z7688,Z517⟩,⟨Z1349,(R Z5336 u120 120),Z1349,Z1349⟩,⟨(R Z2238 u111 111),Z6471,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3372,(R Z7146 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u47 Z714 47),Z4935,(R Z7842 u64 64),(R u47 Z714 47)⟩,⟨Z1571,Z5521,Z1571,Z1571⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,⟨Z3614,Z7270,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4092,(R Z7452 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5094 u86 86) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5868,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z6932,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,Z4278,(R Z7596 u64 64),Z323⟩,⟨Z1180,(R Z5221 u91 91),Z1180,Z1180⟩,⟨Z2042,(R Z6278 u110 110),Z2042,Z2042⟩,⟨(R u124 Z3098 124),(R Z7053 u74 74),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4608 u120 120),(R Z7726 u64 64),(R u4 Z561 4)⟩,⟨Z1450,Z5389,Z1450,Z1450⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6532 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3420,(R (R Z7172 u64 64) u74 74),Z3420,Z3420⟩⟩,⟨⟨Z739,(R Z4960 u91 91),Z739,Z739⟩,⟨(R u32 Z1618 32),Z5553,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2634,(R Z6789 u110 110),Z2634,Z2634⟩,⟨Z3675,Z7301,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4128 u86 86),(R Z7473 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z5130 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R Z6014 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z6959,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),(R Z4347 u91 91),(R Z7642 u64 64),(R u4 Z352 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5262,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2099 57),Z6342,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3180 u64 64),(R (R Z7081 u64 64) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z624 u14 14),Z4702,(R Z7762 u64 64),(R Z624 u14 14)⟩,⟨Z1498,(R Z5422 u91 91),Z1498,Z1498⟩,⟨(R u48 (R u47 Z2410 47) 48),Z6594,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z786 78),(R Z4998 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),(R Z5583 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,(R Z6825 u110 110),Z2679,Z2679⟩,⟨Z3787,Z7351,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,Z7409,(R u65 Z23 65)⟩,⟨Z905,(R Z5053 u120 120),Z905,Z905⟩,⟨Z1796,(R Z5739 u120 120),Z1796,Z1796⟩,⟨(R u117 Z2739 117),Z6872,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4182 u86 86),Z7515,(R u65 Z213 65)⟩,⟨Z1099,(R Z5171 u86 86),Z1099,Z1099⟩,⟨(R Z1974 u110 110),Z6094,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2941 121),Z6995,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4420,Z7671,(R u65 Z430 65)⟩,⟨Z1311,(R Z5318 u91 91),Z1311,Z1311⟩,⟨(R u47 Z2196 47),Z6425,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3321,(R (R Z7117 u64 64) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4917 u86 86) u120 120),Z7821,(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1555 32),(R Z5483 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2469 48),Z6729,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3570,(R Z7244 u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,Z7434,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R Z5076 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5828 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),Z6905,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z301,Z4245,(R Z7556 u64 64),Z301⟩,⟨Z1160,(R Z5204 u120 120),Z1160,Z1160⟩,⟨Z2022,(R (R Z6166 u64 64) u74 74),Z2022,Z2022⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4521,(R Z7696 u64 64),(R Z540 u91 91)⟩,⟨Z1367,Z5354,Z1367,Z1367⟩,⟨Z2242,(R Z6492 u64 64),Z2242,Z2242⟩,⟨Z3378,(R Z7153 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u47 Z718 47),Z4941,(R (R Z7851 u64 64) u110 110),(R u47 Z718 47)⟩,⟨Z1599,Z5527,Z1599,Z1599⟩,⟨Z2585,Z6767,Z2585,Z2585⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4107 u120 120),Z7456,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R (R Z5100 u86 86) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R Z5958 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z6938,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,Z4294,Z7616,Z330⟩,⟨Z1186,Z5229,Z1186,Z1186⟩,⟨(R u48 Z2050 48),Z6298,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z7067 u64 64) u74 74),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4634 u120 120),Z7739,(R u68 Z577 68)⟩,⟨Z1472,Z5395,Z1472,Z1472⟩,⟨(R u48 Z2350 48),Z6541,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,Z7186,Z3427,Z3427⟩⟩,⟨⟨Z748,(R Z4965 u91 91),Z748,Z748⟩,⟨(R (R u32 Z1629 32) u64 64),Z5558,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2647,Z6795,Z2647,Z2647⟩,⟨Z3732,Z7314,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4134 u86 86),(R Z7478 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z5137 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,(R Z6028 u64 64),Z1933,Z1933⟩,⟨(R Z2884 u64 64),(R Z6970 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4363 u91 91),Z7647,(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6354,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3206 u122 122),(R Z7089 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4714 u120 120),(R Z7778 u110 110),(R u78 Z629 78)⟩,⟨(R u32 Z1502 32),(R Z5429 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u47 Z2414 47),(R Z6638 u110 110),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3505,Z7213,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),Z5672,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u124 Z2700 124),Z6832,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3794,Z7368,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R Z7387 u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z5025 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),Z5686,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),Z6842,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,(R Z4156 u86 86),(R (R Z7485 u64 64) u110 110),Z175⟩,⟨(R u117 Z1064 117),(R (R Z5144 u86 86) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z6046,Z1945,Z1945⟩,⟨(R u57 Z2920 57),Z6975,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4380,Z7655,(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z5291,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6377,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3244,(R Z7101 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z635 78),Z4732,(R (R Z7793 u64 64) u110 110),(R u78 Z635 78)⟩,⟨(R u32 Z1511 32),(R Z5456 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 Z2420 47),Z6666,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3531,Z7228,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7422 u64 64),(R u65 Z28 65)⟩,⟨(R Z916 u86 86),(R Z5061 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1808,(R Z5749 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2744 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z4194 u91 91),Z7529,Z228⟩,⟨Z1132,(R Z5186 u86 86),Z1132,Z1132⟩,⟨(R u47 Z1982 47),(R Z6114 u74 74),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2951 57),(R Z7005 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4479,(R Z7677 u64 64),(R Z464 u42 42)⟩,⟨(R Z1336 u122 122),(R Z5325 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨Z3341,(R (R Z7127 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z707,Z4923,(R (R Z7829 u64 64) u110 110),Z707⟩,⟨(R u32 Z1560 32),(R Z5497 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6742 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,Z7255,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4064 u91 91),Z7442,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z5084 u86 86) u120 120),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5837,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z6913 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z307,(R Z4254 u91 91),Z7568,Z307⟩,⟨Z1167,(R Z5211 u91 91),Z1167,Z1167⟩,⟨(R Z2028 u111 111),Z6206,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u124 Z3084 124),(R Z7041 u74 74),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z546,(R Z4538 u120 120),Z7710,Z546⟩,⟨(R u32 Z1405 32),Z5365,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6510,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3388,(R Z7161 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u47 Z724 47),Z4950,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u32 Z1607 32),Z5534,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2607 u122 122),Z6781,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3641,(R Z7286 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4116,Z7462,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z5109 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z5978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R Z6945 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4310,(R Z7632 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1202 32),Z5247,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2079 u120 120),Z6314,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7072 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4678 u120 120),(R Z7753 u64 64),(R u68 Z592 68)⟩,⟨Z1479,Z5410,Z1479,Z1479⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z6553 u110 110),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3445,Z7191,Z3445,Z3445⟩⟩,⟨⟨(R Z757 u111 111),Z4973,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z6812,Z2663,Z2663⟩,⟨Z3775,Z7334,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7399,(R u1 Z14 1)⟩,⟨Z885,Z5034,Z885,Z885⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z6854,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4167 u86 86),Z7501,(R u1 Z182 1)⟩,⟨(R Z1070 u86 86),(R Z5159 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1962,Z6061,Z1962,Z1962⟩,⟨(R u57 Z2928 57),Z6980,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,Z4400,Z7661,Z387⟩,⟨Z1288,Z5305,Z1288,Z1288⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6398 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R Z3260 u111 111),(R Z7108 u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z651,(R Z4907 u86 86),Z7806,Z651⟩,⟨(R u78 Z1532 78),(R Z5462 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 (R u47 Z2456 47) 48),(R (R Z6698 u64 64) u110 110),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,⟨Z3539,Z7233,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7426,(R u65 Z32 65)⟩,⟨Z935,(R Z5067 u86 86),Z935,Z935⟩,⟨Z1816,Z5795,Z1816,Z1816⟩,⟨(R u117 Z2749 117),(R Z6886 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4210,Z7540,(R Z253 u14 14)⟩,⟨Z1143,(R Z5193 u91 91),Z1143,Z1143⟩,⟨Z2000,(R Z6130 u74 74),Z2000,Z2000⟩,⟨(R u57 Z3011 57),(R Z7021 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z512,(R Z4500 u120 120),(R Z7683 u110 110),Z512⟩,⟨(R (R Z1340 u74 74) u122 122),Z5331,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨Z3355,(R (R Z7141 u74 74) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z711,Z4929,(R Z7836 u64 64),Z711⟩,⟨Z1564,(R (R Z5504 u91 91) u120 120),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6749,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,Z7263,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4086,Z7448,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5090 u86 86) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z5862,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6920,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z317,Z4267,Z7582,Z317⟩,⟨Z1177,(R Z5217 u91 91),Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z6234,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u124 Z3095 124),(R (R Z7049 u74 74) u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4552,(R Z7719 u110 110),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),Z5372,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2299 47),Z6526,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3415,(R (R Z7166 u64 64) u74 74),Z3415,Z3415⟩⟩,⟨⟨Z734,(R Z4955 u91 91),Z734,Z734⟩,⟨(R u32 Z1612 32),Z5540,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2611 u122 122),Z6786,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4124 u86 86),Z7469,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z5114 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5994,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),Z6954,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4316 u91 91),Z7637,(R u4 Z346 4)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5256,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7077 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4692,(R Z7758 u64 64),(R Z621 u14 14)⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z6565 u64 64),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3491,Z7196,Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4978,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨Z2669,Z6822,Z2669,Z2669⟩,⟨Z3783,Z7341,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7404,(R u65 Z20 65)⟩,⟨Z890,Z5049,Z890,Z890⟩,⟨Z1789,(R Z5728 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R Z6868 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4174 u86 86) u120 120),(R Z7508 u110 110),(R u65 Z207 65)⟩,⟨Z1093,(R Z5166 u86 86),Z1093,Z1093⟩,⟨(R Z1971 u110 110),Z6077,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2938 121),(R Z6988 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,Z7667,(R u65 Z424 65)⟩,⟨Z1305,(R Z5313 u91 91),Z1305,Z1305⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z6409,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7113 u74 74),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4913 u86 86),(R Z7817 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5479 u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6720,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3564,Z7238,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R Z7430 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z947,(R Z5072 u86 86),Z947,Z947⟩,⟨(R u4 Z1827 4),(R Z5824 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),(R Z6899 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4234,Z7552,(R u78 Z269 78)⟩,⟨Z1153,Z5199,Z1153,Z1153⟩,⟨Z2010,(R (R Z6154 u74 74) u110 110),Z2010,Z2010⟩,⟨(R u57 Z3015 57),(R Z7026 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z518,Z4508,Z7689,Z518⟩,⟨Z1358,Z5338,Z1358,Z1358⟩,⟨Z2239,(R Z6478 u110 110),Z2239,Z2239⟩,⟨Z3373,(R Z7150 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u47 Z715 47),Z4936,(R Z7844 u110 110),(R u47 Z715 47)⟩,⟨Z1593,Z5523,Z1593,Z1593⟩,⟨Z2581,Z6758,Z2581,Z2581⟩,⟨Z3615,Z7272,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4104,Z7453,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R (R Z5096 u86 86) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z5871 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z327,Z4282,Z7599,Z327⟩,⟨Z1181,Z5224,Z1181,Z1181⟩,⟨(R u48 Z2044 48),Z6288,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7057 u74 74),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4618,(R Z7728 u110 110),(R u4 Z563 4)⟩,⟨Z1469,Z5391,Z1469,Z1469⟩,⟨(R (R Z2345 u110 110) u111 111),Z6533,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩,⟨⟨Z742,(R Z4961 u91 91),Z742,Z742⟩,⟨(R u32 Z1620 32),Z5554,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2635,Z6791,Z2635,Z2635⟩,⟨Z3684,(R Z7303 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4129 u86 86) u91 91),Z7474,(R u68 Z167 68)⟩,⟨(R u53 Z1030 53),(R Z5132 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1917 117),Z6022,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),Z6960,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4354 u91 91) u120 120),Z7643,(R u4 Z353 4)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6344,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3182 u64 64),(R Z7083 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4704,(R Z7764 u110 110),(R u78 Z626 78)⟩,⟨Z1499,(R Z5423 u91 91),Z1499,Z1499⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6596,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3500,(R Z7201 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5000,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1736 u42 42),Z5586,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2690 u60 60),Z6827,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3789,(R Z7352 u64 64),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R Z7410 u64 64),(R u65 Z24 65)⟩,⟨(R Z911 u86 86),Z5056,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u117 Z2740 117),(R Z6873 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4184 u86 86),Z7516,(R u65 Z214 65)⟩,⟨Z1100,(R (R Z5179 u86 86) u120 120),Z1100,Z1100⟩,⟨(R Z1975 u110 110),(R Z6098 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2942 121),(R Z6997 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4469,(R Z7672 u64 64),(R u65 Z431 65)⟩,⟨Z1315,(R Z5319 u91 91),Z1315,Z1315⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨Z3323,(R Z7120 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4919 u86 86),(R Z7822 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u32 Z1556 32),(R (R Z5484 u91 91) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 Z2472 48),(R Z6730 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3574,Z7246,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,Z7435,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R Z5077 u86 86),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5830,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z6906,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,Z4246,(R Z7562 u110 110),Z302⟩,⟨Z1161,Z5206,Z1161,Z1161⟩,⟨(R Z2024 u111 111),(R (R Z6168 u64 64) u74 74),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7033 u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,Z4523,Z7699,Z541⟩,⟨Z1394,Z5355,Z1394,Z1394⟩,⟨(R (R Z2266 u42 42) u60 60),Z6493,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3382,(R Z7156 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z719,Z4943,Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5528 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2598,Z6768,Z2598,Z2598⟩,⟨Z3632,(R Z7279 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4108 u120 120),(R Z7457 u110 110),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R (R Z5101 u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z6940,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z332,(R Z4298 u120 120),Z7621,Z332⟩,⟨(R u32 Z1191 32),Z5230,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2053,Z6302,Z2053,Z2053⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7068 u74 74),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4636 u120 120),(R Z7740 u64 64),(R u68 Z580 68)⟩,⟨Z1474,Z5396,Z1474,Z1474⟩,⟨(R u48 Z2351 48),Z6542,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R Z7187 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z752,Z4967,Z752,Z752⟩,⟨(R (R u32 Z1630 32) u64 64),Z5560,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩,⟨Z3733,Z7318,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4136 u86 86),(R Z7479 u110 110),(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),(R Z5139 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1935,(R Z6030 u74 74),Z1935,Z1935⟩,⟨(R Z2885 u64 64),Z6971,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R Z7648 u110 110),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R Z5281 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6358,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7090 u74 74),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4716 u120 120),(R Z7781 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),(R Z5430 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2415 47),Z6646,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3506,Z7215,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),(R Z5676 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2701 124),Z6833,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3795,(R Z7369 u64 64),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33086 ok33086)
