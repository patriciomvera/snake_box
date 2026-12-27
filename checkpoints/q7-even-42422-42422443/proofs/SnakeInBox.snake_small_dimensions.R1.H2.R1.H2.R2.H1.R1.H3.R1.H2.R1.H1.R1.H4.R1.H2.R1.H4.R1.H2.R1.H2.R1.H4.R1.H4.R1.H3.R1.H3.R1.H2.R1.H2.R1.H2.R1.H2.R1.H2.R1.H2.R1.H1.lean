import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1035923579860729902) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022435875822960708) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 7674638259462424887334) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 963870383869182006) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978771065159822) (lf 999887087736700942) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057856721) (lf 1153043563014766652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243022086067363844) (lf 1035927978913873974) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101717107957911) (lf 138553766936676) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376776) (lf 8191183113528157863958) (lf 14564376776) (lf 14564376776)) (lf 16577781975)) (node (node (lf 14832279693) (lf 119855828107354) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 124805308399638) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 936845490254381104) (lf 843875) (lf 843875)) (lf 3383707))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 112162266251316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 140752723837016) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 7674692308155511570480) (lf 1663147) (lf 1663147))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 11879702673) (lf 138550948364346) (lf 11879702673) (lf 11879702673)) (node (lf 6107586627) (lf 1153029266276384782) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 1153035866970128452) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 1135009369605242938) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 9298140915524447191126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 1153042460952985622) (lf 121510733439179) (lf 121510733439179)) (lf 2056379)) (node (node (lf 1335331) (lf 1135039056419192944) (lf 1335331) (lf 1335331)) (node (lf 21475328056) (lf 124806382223408) (lf 21475328056) (lf 21475328056)) (node (lf 9003056068993060733092) (lf 936852087324147772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3440993) (lf 1351813) (lf 1351813)) (node (lf 12685025445) (lf 9371909858729212428340) (lf 12685025445) (lf 12685025445)) (node (lf 121510062301387) (lf 999887087602483212) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 1153049059767681072) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 981880385204600878) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 104464343269396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 8191345275000580702288) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 14630469637) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857240) (lf 9372081016405773746266) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 1153024869035114522) (lf 8389369933) (lf 8389369933)) (lf 9445872513899808129212)) (node (node (lf 15369281699) (lf 100067235512366) (lf 15369281699) (lf 15369281699)) (node (lf 11953940561512800755716) (lf 1022420480512458788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 999907979665588294) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 102266795671606) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415751) (lf 8191020979543525720078) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 8560280143281303289912) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 119861129461846) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 720660612841160726) (lf 122609976533143) (lf 122609976533143)) (lf 16443547829)) (node (node (lf 10805797013) (lf 16912539772) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150619963546) (lf 124807724097604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 936838893184614436) (lf 8523604059) (lf 8523604059)) (lf 9445881521099734106334)) (node (node (lf 127005338443943) (lf 131953073193006) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 1022424879901212728) (lf 14430036163) (lf 14430036163)) (node (lf 1080992019110461640) (lf 140753058922600) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178809)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 9372080992216517935150) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 140752723673156) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 8117396146029278461990) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9298239977124063477814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 1153012773601722382) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314385) (lf 1044949475510779984) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 810731505810817156) (lf 1135007170581987382) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 138553901154406) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 936853186164686870) (lf 119311374549144) (lf 119311374549144)) (lf 66527500640313)) (node (node (lf 990879889287708812) (lf 1080989263955099748) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866551) (lf 1022425977131155478) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 1044931881311469616) (lf 1859747) (lf 1859747)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 9371864822732938641460) (lf 1400995) (lf 1400995)) (node (lf 14698504387) (lf 720654015100207116) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 140750240481328) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 1089543) (lf 13758505101) (lf 13758505101)) (node (lf 1080961229026295952) (lf 9298122885732774887482) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 8191345238716696985614) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8191345268403510935620) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 13690830855) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 8855473100950141190230) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 828750302701617178) (lf 122610245066907) (lf 122610245066907)) (lf 14020088513050675347516)) (node (node (lf 12013838499) (lf 139646903238776) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 16845881504) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 140750106132540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229))) (node (node (node (lf 188423) (lf 3539297) (lf 188423) (lf 188423)) (node (lf 15906349233) (lf 9371927873127721943092) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301381) (lf 1153022669072302092) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1153024871048380472) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 1035923580867362862) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 999887088139354132) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 1153049061915164752) (lf 1859763) (lf 1859763))) (node (node (lf 3959644179) (lf 15301910628) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 9298240002412830916708) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 140750240301082) (lf 16980353243) (lf 16980353243)) (lf 1720444884832141422)) (node (node (lf 125906229469349) (lf 9297978763947629002798) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1022420480646676518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 999913477223727184) (lf 66528037642343) (lf 66528037642343)) (lf 3309863))) (node (node (node (lf 1646727) (lf 3482023) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013425166) (lf 9297996782744185028662) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027382927) (lf 8117243010447808053262) (lf 14027382927) (lf 14027382927)) (node (lf 1974385) (lf 972881985733853244) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 14362280022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 846764700942696470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147495)) (node (node (lf 10403094669) (lf 17046757502) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 1022438071088152588) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 140748495519780) (lf 17114587355) (lf 17114587355)) (lf 9408965512754617893054)) (node (node (lf 127005875298467) (lf 8043744282121173909550) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 124807321976892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110232232) (lf 6936804524210208047140) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 8043600170231632674868) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1044959921408114758) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 990896382766972966) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 8117396132835138928654) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014928) (lf 140752253861980) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84023517546404981246148614) (lf 918836587625283642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 139654083887216) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 140750240268310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 13872496543862660726840)) (node (node (lf 990895282853150860) (lf 1144039658604183652) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1144019321196298414) (lf 1044959918186889238) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280612) (lf 882806692772347960) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 126455917625396) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 1153002877862707212) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 8191291214212866113584) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 837765197262700590) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 9298140900131284402234) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 720658413683654676) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8560262136579375169606) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1035940073541779532) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 9372026971011221946454) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 999887088542007322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 8338730055520019054755) (lf 7527082325669036064814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 124809066578008) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 118760007794776) (lf 135805324288199) (lf 135805324288199)) (lf 3359007))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 846773498378748044) (lf 9371972909123995729972) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306155323533) (lf 140750240186380) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 1044939579503476792) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 95666572296238) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 9371927886321861476428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 1153018271562596372) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 1153049062452035672) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 15436144742) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 9372081021903331885156) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6376087639) (lf 1153040262198132762) (lf 6376087639) (lf 6376087639)) (lf 141304358953199)) (node (node (lf 56628003282983) (lf 112161863598126) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1022438072832983078) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 999917875270238296) (lf 66528037642341) (lf 66528037642341)) (lf 3391797))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 117659958689846) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939847) (lf 747685508603494414) (lf 14966939847) (lf 14966939847)) (node (lf 13577312605488510795824) (lf 8560172059089269456956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 1135006071070359604) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 126458467762266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 990879889018814486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 14832328845) (lf 1035945571099918422) (lf 14832328845) (lf 14832328845)) (node (lf 1423205656064114740) (lf 140752723230734) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6376104017) (lf 936839992696242214) (lf 6376104017) (lf 6376104017)) (lf 141304291885296)) (node (node (lf 8486322021408760414342) (lf 9298122879135705120814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 140752723607612) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 1153024869706203172) (lf 1007725) (lf 1007725)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 7527109350565335220276) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 140752723771472) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1153035864956862502) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 3539325) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703081) (lf 125356808634426) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 936853185627815950) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 8560181070686570725444) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 819738705199775878) (lf 12483354682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 8412697199984778100822) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 8117540252421261557782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007675)) (node (node (lf 6375530511) (lf 126452897874022) (lf 6375530511) (lf 6375530511)) (node (lf 1144019321196298414) (lf 1022424877887946778) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108474179749) (lf 999900283084193848) (lf 128108474179749) (lf 128108474179749)) (lf 3326221))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 139650057355316) (lf 11879669925) (lf 11879669925)) (node (lf 51132458639373) (lf 828750301762093068) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974509) (lf 8191345257408394657840) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 11678031918) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 738678309751390228) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 1153049061244076102) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 1144026464464650316) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974313) (lf 9298194960918998990938) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1153018271965249562) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 88255274414891845003001860) (lf 8855247898978539700270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 17181728928) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 17181425824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 1062952877562298508) (lf 9372026952319524274228) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707800064226900869260) (lf 1153040261258608652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974511) (lf 1153035866164822072) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 1144009971924451374) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 1035940072535146572) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 140750240251924) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1153049062854688862) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698373275) (lf 983047) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 1144040757646000230) (lf 105015911276699) (lf 105015911276699)) (node (lf 778327) (lf 792723705108496420) (lf 778327) (lf 778327)) (lf 141304358756543)) (node (node (lf 88859811084653856798556166) (lf 9298077843139431333934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1022438073504071728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 1044956070567280732) (lf 132506789404873) (lf 132506789404873)) (lf 3408183))) (node (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 12214796342) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845455) (lf 104464343220238) (lf 16040845455) (lf 16040845455)) (node (lf 141303419363537) (lf 8191327249606954909756) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 837769595174993974) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695334) (lf 139652607492186) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882073) (lf 1153012774138593302) (lf 66526426882073) (lf 66526426882073)) (lf 7986667575)) (node (node (lf 14832378005) (lf 117656804851798) (lf 14832378005) (lf 14832378005)) (node (lf 1548475) (lf 1022418280415428628) (lf 1548475) (lf 1548475)) (node (lf 193520355475544) (lf 140748629737510) (lf 193520355475544) (lf 193520355475544)) (lf 3195139)) (node (node (lf 2751782949) (lf 8855464071760653877294) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 17181728958) (lf 7047028805) (lf 7047028805)) (node (lf 1007727) (lf 8191345250811324891172) (lf 1007727) (lf 1007727)) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 9298194936729743179822) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1022438074846249028) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 8560081975002093977638) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 9298122883533751631926) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065127054) (lf 1044923084010487822) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057856689) (lf 1153049060572987452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 1080963975187660854) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 1153022669743390742) (lf 119311374549144) (lf 119311374549144)) (lf 16577781943)) (node (node (lf 14832607381) (lf 1135026961925505114) (lf 14832607381) (lf 14832607381)) (node (lf 16980091061) (lf 1022420479572934678) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 972874287273410608) (lf 1876195) (lf 1876195)) (lf 3178761))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8043699249423435006004) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1044959922884509788) (lf 1663171) (lf 1663171)) (node (lf 9224444023323630321834) (lf 8560136023695180660784) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 139650460008506) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 1153030365788028942) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 8191327254005001420868) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371927891819419615318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1153043560464629782) (lf 121510733439131) (lf 121510733439131)) (lf 2072701)) (node (node (lf 2617548835) (lf 1144046255673950320) (lf 2617548835) (lf 2617548835)) (node (lf 21475328048) (lf 124806919094328) (lf 21475328048) (lf 21475328048)) (node (lf 9003074083391570215076) (lf 972880884343177276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3473761) (lf 1613957) (lf 1613957)) (node (lf 11879620749) (lf 8855419039062914973748) (lf 11879620749) (lf 11879620749)) (node (lf 114912724082829) (lf 140748226920460) (lf 114912724082829) (lf 114912724082829)) (node (lf 2072813) (lf 855787295641927736) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 981880385338818606) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 119860458373196) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 936836693356052500) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056403) (lf 8560280156475442823248) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 14630821978) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 1035953266674679908) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1567320846287716428) (lf 936853186433122330) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 9335178535360133824700)) (node (node (lf 125906229436579) (lf 7896026214343152943150) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 1022424878559035428) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 140750777221190) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (node (lf 61026184060967) (lf 7896044233139708969014) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966989003) (lf 1153002877996924942) (lf 14966989003) (lf 14966989003)) (node (lf 2089199) (lf 1153042463234687032) (lf 2089199) (lf 2089199))) (node (node (lf 3422740499) (lf 12080701492) (lf 3422740499) (lf 3422740499)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 8117261029244364079126) (lf 135804653068439) (lf 135804653068439)) (lf 138554908639412)) (node (node (lf 10805797005) (lf 17046683653) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 124805308317708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604055) (lf 972867690203643940) (lf 8523604055) (lf 8523604055)) (lf 9445881521099734106302)) (node (node (lf 127005875314855) (lf 11677925422) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 1022438074040942648) (lf 15503777987) (lf 15503777987)) (node (lf 1080992019110461608) (lf 1153012775078117412) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 6863008549512073887796) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1022435875957178438) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 8560118003799113007142) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1135007169977974838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 8191147080333092323342) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314353) (lf 140751448555600) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 1135007170716205110) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 139653412798566) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564262040) (lf 972881983183716374) (lf 14564262040) (lf 14564262040)) (lf 13872496543863466164312)) (node (node (lf 990895282853200020) (lf 125353252028516) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866543) (lf 1022435872735952918) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 140749300826160) (lf 1876069) (lf 1876069)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 1532075) (lf 117659824472116) (lf 1532075) (lf 1532075)) (node (lf 14698504331) (lf 1152999579327774732) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1153029268558086192) (lf 7584194637) (lf 7584194637))) (node (node (lf 1679501) (lf 810743599364210734) (lf 1679501) (lf 1679501)) (node (lf 1466419) (lf 9371909862027747311674) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1153042460416114702) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1153042464039993412) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 13691314252) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 1035945570093285462) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 104464343318554) (lf 122610245001371) (lf 122610245001371)) (lf 14020088513050675216444)) (node (node (lf 11476983971) (lf 139647037456504) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 124807724400708) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 107764891516996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162391))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 15906250893) (lf 8486529193584326639668) (lf 15906250893) (lf 15906250893)) (node (lf 114912724033677) (lf 7674692288364302270476) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 936853188446388280) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 1080959577006932014) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 13691191372) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 140748226986004) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 8191345279398627213400) (lf 1728691) (lf 1728691))) (node (node (lf 3959644171) (lf 15301640199) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487963) (lf 9372026978707803340900) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353229) (lf 8191237158922709663770) (lf 16980353229) (lf 16980353229)) (lf 1720444884832141406)) (node (node (lf 15369412773) (lf 102266258800686) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 124807321796646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 1044949473497514064) (lf 62129454243881) (lf 62129454243881)) (lf 3359023))) (node (node (node (lf 1187973) (lf 3506545) (lf 1187973) (lf 1187973)) (node (lf 11142328842320922066958) (lf 112162400469046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845521) (lf 1153003977508569102) (lf 16040845521) (lf 16040845521)) (node (lf 62129454063665) (lf 999903583498125372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 104464343285782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147479)) (node (node (lf 12684845205) (lf 981902375571374166) (lf 12684845205) (lf 12684845205)) (node (lf 8389107771) (lf 140752723214348) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 828753601639153702) (lf 17114587351) (lf 17114587351)) (lf 141304359002353)) (node (node (lf 127005875364007) (lf 8486466139891008454702) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1022424880169648188) (lf 1646665) (lf 1646665)) (node (lf 1080992018976014504) (lf 855785095276462116) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3375437) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 8855256909476329340980) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 140752723689542) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 140750240399398) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 3288719401) (lf 918836586618650682) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 1153022669206519822) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014896) (lf 140752388079710) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100615582834835) (lf 12482723845) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 16912449656) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 8117459187627968741398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1024123)) (node (node (lf 1812127759) (lf 1144039658738401380) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044470) (lf 140752723296278) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 936849888300892216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 1153003977374351372) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 1153035865627951152) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 918829990421299246) (lf 11745239183) (lf 11745239183)) (node (lf 3959840803) (lf 1026922977675739194) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 1153003977911222292) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056437) (lf 1153040265150922822) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 1080976069681348684) (lf 10805780631) (lf 10805780631)) (node (lf 8120639529) (lf 1135024762164019286) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 1044923084815794202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719037)) (node (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 124809335013468) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 120959031050332) (lf 135805324288167) (lf 135805324288167)) (lf 3408159))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 1062952877965000868) (lf 8855473082258443518004) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121509793800333) (lf 1153029266142167052) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 140750240546872) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 1135002772535476270) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 8486529206778466173004) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 855785094202720276) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 8560289170271767347292) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111123) (lf 16107217008) (lf 14698111123) (lf 14698111123)) (node (lf 11585104749883086422042) (lf 9298240003512342544486) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604059) (lf 8191345245313766752282) (lf 8523604059) (lf 8523604059)) (lf 141304358953183)) (node (node (lf 30239724199971) (lf 7896125293534955274286) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 140752723427366) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1044953871544025176) (lf 66527500738633) (lf 66527500738633)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 119858981978166) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 792721504877281294) (lf 13624729743) (lf 13624729743)) (node (lf 13577312604388730732592) (lf 1153029269363392572) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 1135006071204577332) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 131956025983066) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 999887088273571862) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 14832607387) (lf 1080981567239487574) (lf 14832607387) (lf 14832607387)) (node (lf 12685107381) (lf 140754333843470) (lf 12685107381) (lf 12685107381)) (node (lf 6376071249) (lf 972868789715271718) (lf 6376071249) (lf 6376071249)) (lf 17249059056)) (node (node (lf 8486322024707362447494) (lf 981880384332185646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 140754334220348) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1153030367264423972) (lf 893003) (lf 893003)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 102266661453876) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1022438076188426328) (lf 1679563) (lf 1679563)) (node (lf 1859755) (lf 1153040263003439142) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 126456320278586) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823225868432) (lf 972881982646845454) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818463007429755056) (lf 1153030369411907652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963853893275631750) (lf 1026922978548154426) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 8486484176279750525014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 8191327228716233981974) (lf 122610379350227) (lf 122610379350227)) (lf 2072827)) (node (node (lf 157236471218198) (lf 1135033558995271782) (lf 157236471218198) (lf 157236471218198)) (node (lf 4094107697) (lf 1022438072027676698) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229124) (lf 1044936279357980728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162383))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 12685025451) (lf 8043744285419708792884) (lf 12685025451) (lf 12685025451)) (node (lf 100344827939109294114947140) (lf 846764700271607820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 8560280138883256778800) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 11677319175) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 1135009369001230394) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 792721505279934484) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8191327260602071187536) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 1144026464598868044) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 9298239996915272777818) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241869901) (lf 855785094605373466) (lf 6241869901) (lf 6241869901)) (lf 9445872513900345131228)) (node (node (lf 11342749859) (lf 9297969756748374245422) (lf 11342749859) (lf 11342749859)) (node (lf 55530505150531) (lf 17181925536) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 990899680899203140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173))) (node (node (node (lf 598033) (lf 3391851) (lf 598033) (lf 598033)) (node (lf 1062952877964951692) (lf 1135006070466347060) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898132620) (lf 1153042460281896972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 8191327247407931654200) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 819754097153851444) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1135019264605880396) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976631447) (lf 8191327227616722354196) (lf 122609976631447) (lf 122609976631447)) (lf 7852564533)) (node (node (lf 120409073868947) (lf 1106040) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 9372081023002843512934) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 828752502127525924) (lf 1040479) (lf 1040479)) (lf 140204310388927)) (node (node (lf 88859811120682653817520134) (lf 117659421818926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512067) (lf 140754334122032) (lf 13490512067) (lf 13490512067)) (node (lf 132506789404841) (lf 140752253616220) (lf 132506789404841) (lf 132506789404841)) (lf 3424567))) (node (node (node (lf 1646745) (lf 3375481) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 138550679928886) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065159878) (lf 936836692953399310) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363505) (lf 1153040264479834172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182836929063844724740) (lf 12214902838) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968695318) (lf 126459138850916) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120901705) (lf 1153018271696814102) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 12684894349) (lf 1135024762902249558) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 1022420479438716948) (lf 16980091067) (lf 16980091067)) (node (lf 193520355475536) (lf 828759099197292592) (lf 193520355475536) (lf 193520355475536)) (lf 3416479)) (node (node (lf 3288670247) (lf 1026916380605972526) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 17181925566) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 8560280132286187012132) (lf 909387) (lf 909387)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 9298239972726016966702) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1022439174357893188) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1153018272770555942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 981884782378696758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 140748226936846) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419347153) (lf 140750643249220) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147925139) (lf 100064484589622) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564376728) (lf 8560136009401529499670) (lf 14564376728) (lf 14564376728)) (lf 16577650871)) (node (node (lf 14832607373) (lf 1144034161180262490) (lf 14832607373) (lf 14832607373)) (node (lf 2072765) (lf 124807321665558) (lf 2072765) (lf 2072765)) (node (lf 1892579) (lf 990888685782925360) (lf 1892579) (lf 1892579)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 8855355988668131672116) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 140752723869788) (lf 1794251) (lf 1794251)) (node (lf 1941613) (lf 1153024870511509552) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3506559) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 8855401027962940342330) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 1153035863346249742) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8560262135479863541828) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 13690830853) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 1026938370838528086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1153049058022850582) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366109)) (node (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 21475295280) (lf 124807187529788) (lf 21475295280) (lf 21475295280)) (node (lf 1892455) (lf 990895282852692028) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 15906250917) (lf 981883682867068980) (lf 15906250917) (lf 15906250917)) (node (lf 112713566560397) (lf 1153012773467504652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 7969840217733447778360) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 972865490375082004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056371) (lf 1153042464845299792) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 14630469639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717040758936) (lf 9298194966416557129828) (lf 101717040758936) (lf 101717040758936)) (node (lf 139103053766861) (lf 972881983452151834) (lf 139103053766861) (lf 139103053766861)) (lf 2089087)) (node (node (lf 12148088997) (lf 8486322024702932336686) (lf 12148088997) (lf 12148088997)) (node (lf 125907840311491) (lf 1022438072698765348) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 972891879459455056) (lf 62129454243941) (lf 62129454243941)) (lf 3211559))) (node (node (node (lf 1253511) (lf 3441009) (lf 1253511) (lf 1253511)) (node (lf 11142328842871013457958) (lf 8043618185729653817398) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027415695) (lf 720658413281001486) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 1153043562746331192) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 963869285229969460) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 126458199326806) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 792721505414152214) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 12684894363) (lf 17046741118) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 124807321583628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 990882088713158692) (lf 14967070935) (lf 14967070935)) (lf 9445881521099733975230)) (node (node (lf 100617059360931) (lf 138550143057966) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 140749837197368) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 7674638258362913259556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 7527091336166825705524) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1022438074980466758) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1153022670817132582) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1144014369366933558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 1153018271159943182) (lf 7583965201) (lf 7583965201)) (node (lf 132506789224625) (lf 999917877283504216) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691175955) (lf 1144014369836744758) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669463) (lf 16107110512) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 990896381693231126) (lf 1794139) (lf 1794139)) (lf 13872496543863466164280)) (node (node (lf 990895282853200012) (lf 125352379449351) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551833775) (lf 1022438071759241238) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 846777895753318456) (lf 57731139018789) (lf 57731139018789)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1400971) (lf 119858847760436) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 720657313635139596) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1153030368069730352) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 819750798753185838) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 8855419042361449857082) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1153043559927758862) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 1153049061109858372) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 963882479369502796) (lf 5972893717) (lf 5972893717)) (node (lf 8120639543) (lf 9298194958719975735382) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 936836693758705690) (lf 120410684874907) (lf 120410684874907)) (lf 14020088513050138345532)) (node (node (lf 12013854883) (lf 1144052852743716988) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 124807858618438) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 108864403144774) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 8855464075059188760628) (lf 12684927117) (lf 12684927117)) (node (lf 130306960662733) (lf 8560136003903971360780) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584210991) (lf 972881985465417784) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 1080959577141149742) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 138552156323916) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 7231862348601457147924) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 1153042465382170712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6107127819) (lf 15301927012) (lf 6107127819) (lf 6107127819)) (node (lf 11585104750433446281258) (lf 1135032458745413732) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 138553297944780) (lf 1153035864151556122) (lf 138553297944780) (lf 138553297944780)) (lf 1720444884832075870)) (node (node (lf 8412526037914533249156) (lf 8855274920576303972398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1022424878693253158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 140751448309840) (lf 66527500755017) (lf 66527500755017)) (lf 3457327))) (node (node (node (lf 1253509) (lf 3539313) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 8043699250522946633782) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988943) (lf 720660612304289806) (lf 14966988943) (lf 14966988943)) (node (lf 13577312605488510992464) (lf 140750240579644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 1080962875541815348) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 936836693490270230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147447)) (node (node (lf 14832328853) (lf 1026938371710943318) (lf 14832328853) (lf 14832328853)) (node (lf 68723570860085) (lf 124805308334094) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943790294) (lf 846768000148668454) (lf 139652943790294) (lf 139652943790294)) (lf 141304291885296)) (node (node (lf 6715398561535624495238) (lf 8855401021365870575662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 1022438074309378108) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 8117396144929766834212) (lf 909421) (lf 909421)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3391821) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 9297978767246163886132) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 1022438075651555408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 1153029267886997542) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 117660227125306) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 8560136005003482988558) (lf 14027432081) (lf 14027432081)) (node (lf 8892402629997261095088) (lf 140753059168360) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782161559) (lf 12483338298) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 17046683768) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 1153030366324899862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1040507)) (node (node (lf 6375563287) (lf 1080990363466727526) (lf 6375563287) (lf 6375563287)) (node (lf 139650796044462) (lf 124805308432410) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 972878685319921720) (lf 134705812644037) (lf 134705812644037)) (lf 3260685))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 12080578612) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 855768600991186956) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 8191327243009885143088) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222795) (lf 918829990555516974) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 9298185936127558189114) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 720660612706942996) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 8191345269503022563398) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 112159112495180) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 9372081014206750490710) (lf 8120639513) (lf 8120639513)) (node (lf 9224362949183415074970) (lf 140748227035162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304224653533)) (node (node (lf 10773132748219717271556) (lf 8043591159733843034158) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161633475) (lf 124809469231198) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 122058542678110) (lf 128108608413863) (lf 128108608413863)) (lf 3490079))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 1062946280492531852) (lf 9298194940028278063156) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132676) (lf 1153030365653811212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 1153029269094957112) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 1135002772669693998) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 8855464088253328293964) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1153022669609173012) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 1153043565162250332) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 16107233392) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 9372026979807314968678) (lf 105016045559987) (lf 105016045559987)) (node (lf 778331) (lf 1153042461221421082) (lf 778331) (lf 778331)) (lf 141304358953151)) (node (node (lf 56628540203047) (lf 8043699246124900122670) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1022418282294476848) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738601) (lf 140751985180760) (lf 66527500738601) (lf 66527500738601)) (lf 3522869))) (node (node (node (lf 1384593) (lf 3506547) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 125356540198966) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966939791) (lf 828750301896310798) (lf 14966939791) (lf 14966939791)) (node (lf 132507192074449) (lf 1153030368875036732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 1144013270325116980) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 14630715482) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1044923084547358742) (lf 8120901719) (lf 8120901719)) (lf 7986798679)) (node (node (lf 10805747853) (lf 1080981567373705302) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 124805308383252) (lf 12685107381) (lf 12685107381)) (node (lf 6241853521) (lf 999890387479543846) (lf 6241853521) (lf 6241853521)) (lf 17249042672)) (node (node (lf 8486322024707295297670) (lf 9298140893534214635566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 124807724646468) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 8560226089090658467876) (lf 892971) (lf 892971)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 9297996781644673400884) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1022439175700070488) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 3383707) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 999903580411117582) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7969930296323065118788) (lf 974965) (lf 974965))) (node (node (lf 7896026202252887867526) (lf 1080966174076698682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8855419057754612645974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 1153040261929697302) (lf 122610379350219) (lf 122610379350219)) (lf 2089211)) (node (node (lf 157236471218190) (lf 1144040758115811430) (lf 157236471218190) (lf 157236471218190)) (node (lf 175925887434800) (lf 124805576917028) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003074085041039229092) (lf 140749837697080) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 11879669901) (lf 8486466143189543338036) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939109294114947084) (lf 104464343203852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 1153042462697816112) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 963865986695086126) (lf 3288473615) (lf 3288473615)) (node (lf 12550856883) (lf 1144016568390189114) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 828750302298963988) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 14362386518) (lf 14563877013) (lf 14563877013)) (node (lf 833265998702641304) (lf 9372026973210245202010) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369947) (lf 8117396139432208695322) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345131196)) (node (node (lf 99517145063587) (lf 9371756733043346669614) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505183301) (lf 1022413883442593828) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 999906880153960516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227941))) (node (node (node (lf 598041) (lf 3457387) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 1144013269855305780) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1153043559793541132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1153040264211398712) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 837768495663366196) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1144026463994839116) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1153040261795479572) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 120409073868939) (lf 16912523388) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 1135039055815180400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 846766900637040676) (lf 69825364451415) (lf 69825364451415)) (lf 140204310257855)) (node (node (lf 88859811120685952419553286) (lf 119858445107246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1022420481854636088) (lf 14430052551) (lf 14430052551)) (node (lf 132506789388489) (lf 1044957170078908510) (lf 132506789388489) (lf 132506789388489)) (lf 3473719))) (node (node (node (lf 1646761) (lf 3408249) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 139650191573046) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 972865489972428814) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507191877809) (lf 1153042463503122492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243006692703223812) (lf 12214919222) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512780695877238806) (lf 131956697071716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901657) (lf 855785094336938006) (lf 8120901657) (lf 8120901657)) (lf 17114783959)) (node (node (lf 14832377997) (lf 1035947770123173978) (lf 14832377997) (lf 14832377997)) (node (lf 16980091067) (lf 1022424877485293588) (lf 16980091067) (lf 16980091067)) (node (lf 193520221225040) (lf 846773497706807344) (lf 193520221225040) (lf 193520221225040)) (lf 3514795)) (node (node (lf 3825541159) (lf 9298185929530488422446) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1022425980218163268) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1153049058962374692) (lf 909355) (lf 909355)) (lf 3473729))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 1135002771931463726) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1044959921273897028) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 7969822193439333613606) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 8855464076158700388406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1153011674090078222) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 990906279982235728) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 100064618807350) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 15436021862) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374549144) (lf 1153024868766679062) (lf 119311374549144) (lf 119311374549144)) (lf 66528440164409)) (node (node (lf 846764701211852940) (lf 1035953267681312868) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911309487) (lf 1022424877619511318) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859779) (lf 999895885037682736) (lf 1859779) (lf 1859779)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1433771) (lf 918833288083767348) (lf 1433771) (lf 1433771)) (node (lf 1663115) (lf 140753059471464) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 936853187909517360) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 3539327) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 963872582892437562) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1153040261392826382) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1153040265016705092) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 13691297868) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371972927815693402198) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 792721505682587674) (lf 122610245066955) (lf 122610245066955)) (lf 14020088513050675347548)) (node (node (lf 11476967587) (lf 138547391594616) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 15235268768) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 999902482107449404) (lf 57731273252903) (lf 57731273252903)) (lf 3293461))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 12685025421) (lf 9298140896832749518900) (lf 12685025421) (lf 12685025421)) (node (lf 121509793849485) (lf 1153018271025725452) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8117414170323392626744) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 126457528238156) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 990879888884596756) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 1153043564356943952) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 9371981942711529554020) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832853197) (lf 999903581216423962) (lf 14832853197) (lf 14832853197)) (lf 14093884496544902529118)) (node (node (lf 15369314469) (lf 819750797746552878) (lf 15369314469) (lf 15369314469)) (node (lf 918844288368394372) (lf 140752723410980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 990906277968969808) (lf 66527500755045) (lf 66527500755045)) (lf 3227943))) (node (node (node (lf 1384583) (lf 3457393) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013457934) (lf 837769594302578742) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14966988999) (lf 6124994650483552600078) (lf 14966988999) (lf 14966988999)) (node (lf 1958063) (lf 1153049060304551992) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 981883683739484212) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 131955757547606) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 828750302433181718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523817079)) (node (node (lf 14832378011) (lf 17046683655) (lf 14832378011) (lf 14832378011)) (node (lf 1548349) (lf 1022424876948422668) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 999889287967916068) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099197104318)) (node (node (lf 127005338427555) (lf 139649654702126) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 140752723574840) (lf 15503909063) (lf 15503909063)) (node (lf 1049465172316979368) (lf 1153018272636338212) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 100067638165556) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1022439174492110918) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1153024869840420902) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9372080996614564446262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 855785093800067086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419117745) (lf 140751985426520) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5838921751) (lf 1144014369970962486) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 138554572243056) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398278171) (lf 999903580947988502) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543863466033208)) (node (node (lf 990895282450497676) (lf 125353386246244) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015844192430) (lf 1022439171270885398) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076773038304280644) (lf 104465953980472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 125356405981236) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 7231790286609372577804) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 8117504237917893689392) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154255887) (lf 837765197128482862) (lf 3154255887) (lf 3154255887)) (node (lf 3959857203) (lf 981886981401952314) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 1153049057485979662) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 8117540278809540624454) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 981896878013235276) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136297) (lf 1080981566367072342) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 990879889287249946) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852565098911132447113276)) (node (node (lf 12013887651) (lf 1144052852877934716) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 124808529707088) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 114361961283664) (lf 131407277777063) (lf 131407277777063)) (lf 3277079))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 15906152589) (lf 1026919679140855860) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301325) (lf 1153024868095590412) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 990896383974932536) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 95666438078510) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 139651667968076) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 1153011674492731412) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 1153043564893814872) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 15436128358) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446281242) (lf 1144039658134372452) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826911) (lf 8191327230915257237530) (lf 1826911) (lf 1826911)) (lf 14093884496544902529118)) (node (node (lf 1368103) (lf 9371783754641110941742) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 1022425978204897318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500754985) (lf 990910676015480920) (lf 66527500754985) (lf 66527500754985)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 918834387595395126) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730767) (lf 8117261024846317568014) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488510992432) (lf 8117450201319434911804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 98964972961844) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 972865490509299734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 12684845197) (lf 1026938371845161046) (lf 12684845197) (lf 12684845197)) (node (lf 8389107765) (lf 1022424877082640398) (lf 8389107765) (lf 8389107765)) (node (lf 6376104025) (lf 104464746020902) (lf 6376104025) (lf 6376104025)) (lf 17249059068)) (node (node (lf 8486285992611741450374) (lf 963865985822670894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 140750105632828) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1153022670682914852) (lf 893027) (lf 893027)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 9371765743541136310324) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1044959922079203408) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 8560226090190170095654) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 119859250413626) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 1153024868229808142) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 7674737355146901635140) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782145171) (lf 12482723847) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 139654889193596) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 1153035863883120662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007707)) (node (node (lf 6375563279) (lf 126452763656294) (lf 6375563279) (lf 6375563279)) (node (lf 139650796011694) (lf 124807321698330) (lf 139650796011694) (lf 139650796011694)) (node (lf 134705812644005) (lf 990893083829436472) (lf 134705812644005) (lf 134705812644005)) (lf 3293453))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 8191048000041778364428) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177933) (lf 1153040263674527792) (lf 16175177933) (lf 16175177933))) (node (node (lf 783705509597364358) (lf 11677319173) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 8855473085556978401338) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 855768601528057876) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 1153042464174211142) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 1135019265344110668) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 1026940569861783642) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 8191147086930162090010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653501)) (node (node (lf 10773348921001831055364) (lf 8412526041208705155118) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8338874188302428700867) (lf 127558583844968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 127556100817000) (lf 135805189808295) (lf 135805189808295)) (lf 3522847))) (node (node (node (lf 204807) (lf 3457383) (lf 204807) (lf 204807)) (node (lf 1062952877965000844) (lf 9371981916323250487348) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8117504253868195217548) (lf 1153035863212032012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 8191291218610912624696) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 1144009971790233646) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 1026932873280389196) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1153024868632461332) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 1153049062720471132) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 1089656) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 1135033558257041510) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604055) (lf 1153043560733065242) (lf 8523604055) (lf 8523604055)) (lf 141304358887615)) (node (node (lf 88858040197222780681601030) (lf 918829989548884014) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504451858438) (lf 1022424879364341808) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404901) (lf 999920074293493852) (lf 132506789404901) (lf 132506789404901)) (lf 3359031))) (node (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 131953610063926) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 846764700405825550) (lf 14966907023) (lf 14966907023)) (node (lf 132507192074417) (lf 1153035866433257532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 1144013270459334708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 140748227002390) (lf 66526426882121) (lf 66526426882121)) (lf 7986798647)) (node (node (lf 12684894357) (lf 117656670634070) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021045) (lf 1022407285298987028) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585318752055656528) (lf 1044926383753330726) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3162371)) (node (node (lf 1384489) (lf 8486529190285791756334) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 127558584090728) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1153040262869221412) (lf 909411) (lf 909411)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 9371783757939645825076) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1044959922616074328) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 1153022671488221232) (lf 2056363) (lf 2056363))) (node (node (lf 1207006482650996740) (lf 3408255) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11879702697) (lf 12483231802) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 140750240202766) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8560226106682844512324) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 102263507845178) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 981902374564741206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 8191345243114743496726) (lf 122610379350171) (lf 122610379350171)) (lf 2056411)) (node (node (lf 10805772432) (lf 1144040758250029158) (lf 10805772432) (lf 10805772432)) (node (lf 175925887434800) (lf 124805711134758) (lf 175925887434800) (lf 175925887434800)) (node (lf 8707908163813707907236) (lf 104466222415932) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 11476967565) (lf 8855401024664405458996) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082885) (lf 936836692819181580) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 1153043562209460272) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 963865986829303854) (lf 5435957263) (lf 5435957263)) (node (lf 12282388643) (lf 9372080998813587701818) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 846764700808478740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 1153040265822011472) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 14362402902) (lf 12416458905) (lf 12416458905)) (node (lf 101717040857256) (lf 1135026961187274842) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725718605901) (lf 1153022670011826202) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345000124)) (node (node (lf 12148056227) (lf 7527091332868290822190) (lf 12148056227) (lf 12148056227)) (node (lf 11953832472922519257092) (lf 1022418281489170468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076843046387410583718) (lf 140750643003460) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260709))) (node (node (node (lf 598057) (lf 3285391) (lf 598057) (lf 598057)) (node (lf 26941189349415) (lf 9372080995515052818484) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 720657313769357326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958119) (lf 8191345261806441168952) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 9372081008709192351820) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1153043560330412052) (lf 135804653068487) (lf 135804653068487)) (lf 16980549813)) (node (node (lf 981886983751221386) (lf 16912449543) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 1144052852273938552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 104464611803172) (lf 6376087639) (lf 6376087639)) (lf 140203773386943)) (node (node (lf 100617059377319) (lf 125356003328046) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 124807321944120) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 140752387833950) (lf 132506789388457) (lf 132506789388457)) (lf 3522871))) (node (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 8043744286519220420662) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074081079438) (lf 990879888481943566) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419347177) (lf 8560289152679581302844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836929063844724740) (lf 1026920779524898870) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091763) (lf 15301804132) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900403601495359512) (lf 8117396137233185439766) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783927)) (node (node (lf 14832607393) (lf 119855693889626) (lf 14832607393) (lf 14832607393)) (node (lf 1548469) (lf 1022438071625023508) (lf 1548469) (lf 1548469)) (node (lf 827491) (lf 104465417109552) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 7046766631) (lf 8855473078959908634670) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1022431477776384068) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 6789194543922755797030) (lf 811083) (lf 811083)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p34245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a439c88110e61aba3e8c8910fa11e6e444879aa0731c7438f856c903f207c3c8c88b0f2140de1ca831ca06b0504819c0d500fd40c606b807ea05f029c12b502d8f761e12815ceff0fb11e263c480fd10be1e92410c78710f220823dec8790f7940a64c8899300fd409e066807ea04b042c0cd50239dce0e7a810c14300fd407e151865b051540761a887ef0a31406e192831d01da04d408d50198e3e198c21287690d7a14ba80bd0010a6a188c25684ab045a405611480329de70de47795013858a0b0c2104fa98e3a19947d447ef8fde200441b4f178e323b8a416cf171059404606a819e9fc73f8c3b148259102209244dc5610e99215e40087ee8fbb1f743f2c86910ad1d2644d87e50e2a1d24353834ca01f3c6c446500d8cde0a441434f798e323de2793c719029e3ba41a786031e4d402e24f85510a21402638c814f0aaa14523c0c82d0f02401e41e857aa00b224441f50038dde193c3a34fb58dae18b47da50018c321b1c29a4fff884a188a7fec29107453fee4228f949ff317143374ff784360d1a7fac4e106493fce249847e9fe3106c22a4fef881a01fa7f6c7211dbe0d8c77082c3058a3e7a7f5c6350ee53d967b280609dbf1c843108235046e3b7a7f4c49f09813f9e2da85e69fcb18dc3484fcb8c963f2a7f1c6bf06b9217632587468c0b21743024fe18cae1d827efc6391fbb10947dc4fdb8cb60a1a7ecc10f1a453f5e37e87609fab1c4c378874a9f3b1c8436582c3058a3e7429b477b8ef6223a7c4c717083218c47c44fd38462188a7e5c717108a3f2c7ca4fd18e4208c41c5866506ba1afc3b44fcd8c8a3f327e7c22b06f23f3605582569f9720b43a387810d3a22343934fc9913a20b27cac7170a2a144c2fd8f9482bb1c8411b815d06c53f1e1f38eda9e1f1c847874fc582ce377a7e1c6570ecd3f0644788910ff13efe7db86229f7b19647a648458e26226c44f87810ef622344178fbc8efb1df44224fbd8a2a144c2f9869f0e4d141607681208a03140403d850489df20b43c088610ce113a627786bd09d13eee38a86f30e913ee632c86229f6f109c21180329f6b1c543938fb39efa3ec638a86ef0c9e1d222d6c5810b593ebe2c2865f07ce1c042e04fad88363e327d5c76b0ec53ea61c587629f4f0e343b14fa5842608342ce4fa38b0a16240f748598c0a223444e8858906b1df441a4f8b8e423e2a7d0c891105d3e7e2158f9d885200ca210c421083a00ca78acf15105d3e6e3668f9981260ed407a80329f2f0dec32182529f2b1a943a34f938b0e1624019474d8e2a1d3240cc86910313e46447889110c53e3e77288609f1b19147a64f8b86fa1d0a7c4c89f0ef620bc44d8781111a14fc393869f0a213e1e3258f858e2a1d227c1c5830dba18ec2ce4f81835a0af40fa4f7f8b0618fc7a64f7d9ede226a42ac88110a90996112826486830d043024f6d81a20aa23a7c74f1eda09927bdc0ab04b13de6158834c9eef04dc08c47478e2a1d1a7bac143068d3dce112829704c93dc64168f6f913a22323e6c8690f9909ae38a822504d61d3c7b6c7cd10d2228a7b5c1ed0cc207c27b4c0e502113d9e02981ed0cc23cb27b2c85f0f1116be16086cd01e20c7a13bc0530b5e09dc0f74f63808208340d281cc85e70c1419e42e985d21ae41794f6180a6083c13981ec81d303ac07486cc9ebf0adc1ae4f5d82321c1408d4f5b856a0c7a76dc7031db5133e35f86cb09cd131e26384cf0d99374e7ad8dd307fa37127adc3ff07f6372a7acc03f027601fa7a0c5b5080e3d027abc053044e08a40f74f559b5a0fcc6db4f539e9a188c38f815e9ea3083c10682529e9f18f431b85e49e9b1c8411586229e97197c20d86229e83014c7a04f4980a6084403f4f47871e19941c94f458a56188a7a1c2270c8a107c3114f4183e200c41f44f3f89be13643664f3d80aa101c03f4f3b9bc219ac6e64f3999961d646644f379b0e1d646c54f358b0a1c7437d86cc9e6705d40bd82f09e63104434485e88f77222c3dd4f2d841a3cb2797c13f033d3cb602981a503e13cae029820f03e53ca603083d50f06202e444880a8fdb1c4c3f287ed0f021df444688350a26145434f85f30e5d3c9e35685169e4b08ac12c817106c53c8e38d863b0dba1cf2790c41100fd3c7e44687810fca21bc1a686010d5d17be2f785f50d5e0d3443988810fd13c7633384849e3722743f24f198e2a0ac437983531e021d2278bc89d10793c563bd889e9dbb3b7429b4f1386520e82788c2b705e1166e2c1859a9e1f0d7c1b086b90c1e1d0a786c7050d99216e38f841f0a691ffe38f885a8eff1dfc3ff4f0b829e0d4a784cee510793c1e087819a9e0b1c7c2528565084a14ba781c71f094a159421285369dfb1c5478147e78e2a3bf43c0888d1dee1f9c3bd889f1e071d2c3a6869d0bda1ca277bc34f0d423bda780c89f1dff22443f34efd8e2a1f9444d834f0d4e1d2a77dc2af06993be619883a09def0d442fa87289deb1c54416882f0f021dec446889f0e4e17b43a34ef384560d82778c2bd072d216e21284a50a6d0d06448885a867f0d0403c833e9ddf1b4431887289ddb13d43758eeb8daa0cc43874ee98e2e053c1a84ee78fee3b9644e889a9dc71bcc3a54ee18a6a1b2c1b14edf8a6a3b7625584ad00653b6e2c2866103d617022f1c6ff0ed117862f0807d0bc5) (ReplayFast.packedGroup 6 0x1cba805d0b50a76402a85cc1110f561de285bc6dd0b3542d629d841910cd42ce3328fd6a16314ec80d50af844e188a856c541215718c439350a98da2429e318853f203a42967b88726a147198c7eb50a1907e3e8428950538a9619043a05047899a1422820c77d0aed40ce320854b0e75407624f853f2037106428850178dfa15ac759500b9f9220f42bc4fe3843a17927d5c0ed02313e9e20c85149ef713a427384a902313dbe10e85e89d67198c3b0447d8c2a11f270dce1b0b4e3aca792ce650e123b3a785c3ab07d11dde3bb87789df700d48294ef78e26411a771c71f202d3b8638c901c8e9f1c543a74edd842e0d0a769c7211e49023e027808e913b41fc80d45f18e3e3b722f7c5f10bdd22463898ef691171c747f1426b8ca609aa444c7211dc1220638c8f0a90ff160476948798e3a3dba43bc71d1f4d21d638c8efa90df014c8204869843640ca433c71720150bce09a82f290bf19147bd48538e3a3eaa426c7151dc50d4638c83508b1f15fc2c745a98b0216a20dbc039036d06e601c81b8836b00e40da43bf80760efa04ec0350139026601a8098813700d404d409f806a027a088c049022103fe01b80fe8163011c05841d9809607620edc04b03b5075e02581d6820300dc08043c180760f020eec04b03b903f601b80fc87ab01341ea43d9809a0f621ebc04d07ad1d2e38a874a8b5716042d5481591222052423c89110991e2e44e878a901f227442947d7913a1f5a3d8c89d0f61201e42f88068f7f217c3df479590be1e52402c85f101d200643c88048f8f21e43e347a390f21e8a3efc8010fbd1f5640087d48f6f20043db4827908e209a40dc84710351ed642387b48c0b21a4302484f90d2219a41dc88110fd1f4e44087d29073220442747f58fea20e2404c7f51011208e3fa882290231fd440847cf90761f3a3e4c83b0f911f0641d87c0802f222c00b48039116200a3bbc8890eed1f0e44487c28d5f21dc357478d90ea1aba3c5c86f0d5d01863c680608f0b1e2c03047838f0a01823bcc78300c1005e3bc8016a13f06cc2c9482f8ac2053c1a786ad0e2a0d4430186a70bfa1d1c44f8891105e14621a6c71906990d4e38c8352869f1c641a747278e261c9a397c7130e5d1cb6389872c9ddf1c4c77745158e2e145228cc7170a31144638b85108a271c5c28945178e2e145a2c8c57f0b21164e2bf85929d5318e475450878b0e421a7bbc0511eed413e2c2904ea10b124c842507b8c6e41ea7e7c6451f9d3bce3908ef2a03f089c80f4fc38e3a3f0a7f0c71d1fc140662b490189faf1c747eb4f5d80a23d727c0c0531f0109de10782769ecf08347b34f6b80a63daa7d2c5831f493da601f8f689f2f08ac7cb450580a214127afc7211ebd3d061098f409e63087c79841ed80a607b20f7c05303dd07c602981f083eb014c0fa43e980aa0fa23b2c71d0ec91d8e38e87628ecf1c743b347618e3a1d823b4c71d0ed1178e38e85e283e7014c0f945338e3e14ca298c71f0a610d9639083648a6f1c7c29b452f8e3e14ba29ac71f0a691cfe38d873e836316240d843b78b0e0eda2e0c5850b81046e028811a823b014408e412180a2048208fc051023d02de02780b6821300fc084411980a204622cec5830b3916862c185a08b7f16142df45bd8b0a16f22ddc5850b7516e62c285b8839b01040e643c980860f221e3c043078d0f3602183cc8797010c1e543cf80860f3a1aec72106b90d7e390835e86c31c841b043638e420d8a2cfc5830b3d168e2c185a28e871c6c3a147418e361d0239ec71b0e791cee38d873aa1030104840505b8c72416a800c71f20013e8e0298fa2a13b13d438547778eee005a84dcf3b1b15023e05b808d011e188a07dc06101f61e843c250998b920cb473350979c8238dc3848e1ea12b281c14b8b5ca1270fa42c383b30d99424636680f72115423e30d8237046a1b34846c4a7095200ca845c61b0c3202547c94ed38c9e16aa756c04f00a60a22754c2a720f13a6e64f82611c2537e67698df90b1a3aa26ddce9b1d5935966dd858d1ac94226115837902c6095a843c40508160eda842c6592107106c240508180ce008c0e6507f80a2014c192507d9a5e33c40c98c7ea0f719642498696a0f3196424c8696a0ef160432886f720f140161129076911f4014447507983aa16aa83bc6530e931c4c3a450758dae18b4394c7130e511f6e44087db05f541ce6f88cd7059a3922838d03b112541be01f804116f62f041668bdca0db08ac12c4ee79dce0e82835cf4d071d41a61128f788e571c4c3954efb844a3bea828c6550d253dbe1c490508e931ca47b78748a0cf15743a3506591321dfc1cf4fb38e263ecc394506389921b3274dce150b4e3a6a830c2af05a1417e3ee9058a09700f4020904aa0bb0adc1ba82f0a0b700f402082a3044e095282cc2ad06520be282bc6170d2d41561fd903e8f9722743e5503fa07e0182829c061207e027a825c22b2095414632b8762a09f19542dd504d9e361fda825c37904b121464348850a0931c74390827907291e1e43c878700c120864108060a05b018481681b4a08f1b5c316857f05de0bb40d983670b221ca4822c84f1102224a821c13500fd410613981ee8f5722243d55033827e40ca438c89110e21aba3c4c78900c11e8644587a0a07f1e443c2503d95ee14ec566503b9102)) (q (ReplayFast.packedGroup 6 0x15ea65bccb71621478e11591db2351478639082bd1e1947761158360a3b71ae41b149eda34627b28eac2bd23a927b67ea89eca39b04cc08f51758cbe07a42e0517181fe1e843d651498cbe188a65bccb70a922112887c19318f121164228af2996f15a44228b3b0ad6443c3ac8cb7163a29dc0878ef302ce1414675510f963a45d453b810f221e08ac1bc8363056e0b14521812106de341a887c1670a0a33da65bc2bd238930d61c582311f521afc1b24ab98da21caa55bc6632379273615e838906bd211629c88452292152c4e69171239927368a49171106a22948a48539186a27348d38b10939b14342b68ab9221e2134801874d08e229dc55b8653139930d641b88570f6e21148a491dd23b61d6454e91d9033a066c61a8d2b02e2462c8f08c3c986b05e40b3817d196e30d48f0c0dd024a02ec04080ff0132477e3ca87a4a3bb0e1442251db906e215c54e86430e7a1b7c51991d9855e0da41a751d780e60aa28eac38723a708c41b251d1876612ba8a4d149108a14e42a5837d23a2474c3b991b6a3a747340a386b9225d47368e68514a3a320d44528b11109a1d3453b8653234227828e7c6e70e95443e3a586a5221d472e08786f9238d222e1c5888aa293211429c91cb0a9615ac8a48511239b106456451cb8a723f2441e856b0af2472657384f5161946e619f8d8ea353190c1bd873ca3430af41c39180a31f1bc43a55143829e450a134c1cf04d1207e40f809aa29b18c43964ffb81da046a4dcc2bd07124712422cb0f234214e442291a9108a468429c9171229921168d08845057a26e47fd8147225d460e35285fb0a2145f66dc817f06bd3fee29c8ffb162126e642282bd071226e40a383650c2e3e063ba91bc9373468429c914c908b143429c8a77231e45f43798771109a211445381470efe460c30b84790cce197c1cb836106ca0d9c15b8f8107463a6c78989b8a30714348c1854ca343143429c883523421dd48dc51c786520ab417d51818462460486051c584560de41ae51a1914a1d142b691c3200621343a68b5314ee194c8d051c3914a225c3a6874b0bda1a7439351c1829e22428dfc10f05f5450e1b59142a37b1bfc1c48762a3732c448dc9171106a225c41b8857161e2a74448c36b112146ee1128ee8a37314348ba918ea36f190c39e51b5857a1b328d9c6e722f5469e41b883510ae22948d349cd9db627323a7c6530e9d46c60d98590a35f197c38083e70b7146b620985eaa357180c1a951a9962245c47fd4881913e3bfc44051a78e9a1d2c2fe86a706a546961b68874a347194c3a651a187ce3b6c502519f8dbe1cf243bc6ff0cca21da8cec6e910e5466e15f81eea3330894440472f8bea1cba8cbc22704ad0a2e113828aa32b1b84366514da29a144a8bac389057a1bfc8ba8762a32719941c58768a323072c178518fa2fa2c4256ac631144a0dd415b86250c6218b456a81cb1da546361ba8f5ea31705b40b38cc0a3130dd48b25185856e423c7af517da30a45f2789c36f1e25461e856872b06de28928c2c1470a9a198c8c1c41b06f208ac3228f4d0d920d8a8c0c17306c945f68be8a76a2ff0cb4387517d8a7215ac8a48513106e1edc7838ae69e2b3c5428a50bd8dc242f28bdc7271efa1d2a8bcd08f06c5442632f9108a2ef17fc28851758c2e0d940b9835ca2e71b645195171829e2a7285dc63121753bd677a8ffaa2df04c408c516d839616728b5c7010b7545a637b916783aa41dc3eec7dd05f1459615b835e908b21143a551638c0614528b0c2b122bf053c1a986032011457636c872aa2b720ec3875159821e13d468551578da22c328aac07d00f2142a8a9c1d51c25454636890aca29f043c7f4514d8ad645228a5c62104ad452624f8ae6a28f043c37c8fe8a28b0ac41a751438fda0d3a8a0c137023d1f563ea86aea27f08440f9488b8cca08c44454f9b8eae1d547cd8f4ca27b0504285913b80ee067a89cc6030a3144de7b88514a26b04fc1a24eb589763ad2899c073093544c615b82eca25f0de4865512d82660462895c1cb0c7e168a894c5f30e4d449e1bb8742a24b05647f65123883e440a890c643070a1d0a787c1591e1d447e3a58f090af14476115835ca237107c2a38534a2330adc36650efa1de1caa88bc36304620e5a7f8c6451fe12086410848ea22b227c3bd8726a22718b436b8726a223152c3a1510f8a2620dc41a8fc90f6e229441e819d20061d342bd80ad160a191c24383e708fd3c3e1be8f0ea21b08ac7af510b837e094a884c3e708f5441e1d783c6a20b1bec32e8760a2071914055845aa2033bd428885f30bf61c9c7be8746a1ff20d4452874aa1fb13d42bc50f5906a144a2dfc5b90b7e181c3308fa521ea07b287dc5c309e61c2a87ccf7d0e5143de33085b8a1eb06942ce5041a082225a879c72921e3403c1a750ef912e1df42bc50ed8cba1bec2e085b921d7084c2f550e9842607b2873cfa10a2143961df880900c1438e31d86dd0e7543861be8392a1bf023c23f50dd901e21ea86dcdd51b8612ec67b50d990e2227a86bc32705d51e3641a878ca16f18ec85b50d5811602da869c77b10f9434609a8118a19f050c28550cd8da6171c38650cb84560d8a864c21f0bd1431e1ba8362a18b086c19e50c38f0a1f240eb50c184620d7285fd0bb0a2942f60e582ea9e4b3c9476c50bb9ee2) (ReplayFast.packedGroup 6 0x274c33481db085a12247648e1b00ee01f41548d8a9d93274c8518877243201ec08f8d8b1d923b6676c8c84a433076c244842d13a619a470dcd8b1b9a110e06c849a83b7274c85186690886076a246ce1b1da1113e227849a8887362c06884431b9a15cc6ea848d0552475e03e8d4d80f2140a246c8771d9232148eb8509026e3b62221c0d117721c742468c851a9a21dc332876704de110c24d91d780f6047c76cc19919ed3536068871d055208f403e86630886126a246c71d049608f476c41db93a6428c882866903b602e42468d8b1886373405d8c851d920aa403e8079043a083c10d84690a1237846bc8d9d1b8648a46ea41db93a6428c3348d4d03b632140cb81991a6a33dc28280ed10ee046c89dc07923ad076e4e981db18853b6623287c78cc6188a0edc0cb0cd23b24154821b041e085410e81f713a6027c3c98de11ad235e46ce87bd0f8e068c0ed4ec98cca09e43b34d4d93a6362a68bd22501f927ae0a0819e93a727ac88289d31db2489c764887702fe059c89d819f0266345c2b98d51032a347268bcd4d032a345a89dc66900ee01d406a85e9226a44ea764ced913a627ac85191050cd2488c03b807501aa17a490c8ec9052e19ac75f922b1cb244d4916c6ff1d6548ae384855913dd488e76c89d313d644147c69222a45312dc38485a71655488e9138669033e3cbc0bf80790bd20aa489dcec9243219ac73b839b1cb13b66851850093a7428c4e98a27828244ec91149d3a45627ac8518ed91d8e3b3c2ba8ed5091219a45139219052e275c27a89d29db33b1c76785751daa122412e817d2451289e06a82a902fe05e410d821d042a3a041748cdf1cca3b641658709144d48ae32289eb21464414055922aa44f489c2b985711d9948ae331841b08f63c2c22c52299d8e3b3c62e848d0aea027c76a87930f1e05fc0bc81670f461e6c7408cdf1aae02c409680df195a03fc06482cb1e5e3992891c5472245420e3319082a44f3afc2b78ec49d933b242b98ed0a43338fc71b85731c6527ae85191050e3a19a406b86631d661d9c35d86ff13d6067c03d90978936106c720c645215d27ae06b86691c820a5c4f592190822425a90cc0d72432488c767819f027e15644e1521981ae3e3603d819e93d7035c3348f8d093601ec03e8411068a27aa7c6c0d70cd212447c69097a43217a27c6c0d7243244d44f5c9c309ea278a4e1c9c313d642644f74e4181ae39047c6849a9c8301ec03e84110806103c1a281f3055239047168e37212e381471f85a7096e2caa7c6c41b1f1a0e3a912c8090f51488e0a08508a4431714595521f9e3648763fb83a0a4370354154921980f2067a90bc18104b1076e0db81b50b8a0ca40ed521587e61e1a909c07d05513f067898fc1242318a436c836f0e514836381866103d616ea905c60d0c42094a904c64308a31b7c3a14443888611443114323840600e402481271ec90c6e19186bf0635481e09680dd097604427f7c41b08b53d56322845c9e9f03cc3664dad81ba03f26d5c1a90399357e2cb81cc901703fc00580988f3b0c3418086cc8f2f0c44366405b8f821e5a00ac05b1b62005424ac3eb0a15112e8ef80fc835f16641e5405d81be03f202dc3f11b5a01541fb8dab07f636bc1ff8db7002a016c2348c7900ba10b42258495187a3fbc0408213043a35bc6bf826101620f6404d405d87e236b41fb8dab07d606ba00ac3eb002a36c41f883f71b5a36ac1d583cb002a36c41fd8daf07e236b423384691b6a31e490580151b620fc46d683ff1b6e1e742da8d6f07ee36ac2cc8d5f0346162c09a81311b1e3304166805c8f3b00546d883f71b560fc46d683ab07f636bc1ff8db700f20fac785920f078d017e3d080fc80bb017402f81b9020213263e087a6802b005428043d98f221e7200ac073002a48320d7c3ab078d005609b8ceb027a330406e81431b1e01e49088dab035e36bc00a8f55099a11a49098db4802b124c258805d00be0fac90785e90bd636b42d2858b0b32357c16680ff0f3e1e9440587bf07b200540dc41af883648446d5813719d60194036807907d62e9c5d483ef07fa36b46db84c909a613341d583e71b6a481c7a785e90d9a19648428623011a06bc01980f32411484e0cc8c78a42301e41f583f907da0fd46db8dad1b5e483e1f384930bd148361f59211241e48346d7520f87d60fbc1fa920f1b5948461f58db71eaa0fe4907c3e1078e36aa906c49b0d1236e2058c0810161482e0cc8ceaa413065469552078b2a0f2a902c6c90d760c82355c6a30d56480e7c28f019e020d32900c215039947fe7db9148a3fb0ab419482d0a3f703547974fef80863fba009cf6500c21ebc408811100260f528fcc4a509d547de41d870c904f209c44246db8db61b4c51a51f5893e2bda43dc6eb09ea154425f478b8f1621ea8f9c6a70699333601b803b007233320eec1fb03b947c609d82f0a3df032c13c9049011d47b6182811ea3d701d40398346a3d3127c57c51e7860a04d41a251a1962a1b5451c5187a11a13aa8b9c6bf0d9613aa8abc085016d445603d83449e1710047854cb79076228256acf4d072127b60d181b4908b21142a385490a3e32dc8f38ad5161e14e48b99187111a3b9442689ed234229da56ac2c7056e0dd41b18231161e14e456a9157222a27b28f3c565108947963a68f099e12))) (q (q (ReplayFast.packedGroup 6 0x3d9456c89d70fc6075419b4a4f974a2e8c36485830d6a2e7417582c9149d47c619f91f106894ae601d803917854ade1fe83f917fd4ad60d1902c996f32dc7d852b38f0e1e0c3c9880b8f42202a958c45307994abe01b803b16f94ab6065827905514aae01b80faa5530b744c64c1d8cd63072953c07b00fa0d1a90cc62724314a962c18585161a4a8e57f85c5160d4a865658ac70b8e2b12529ca4d0b8e294a527c58d149d4a7e2c18585043e179c03d8346931b160c2c4898ca53b04d435d86c709da119c275529b8826179a8b6c7590ee52dc65d98b711761417e30185169fcf160c2c4821903993d062a8849f0a2532962c1858707953076130829c981f1bdc83b81d520bd2e3e20483c896e70a9410f869296e315d45d7444f81a6113a4e3cf63050d263610b81cc92bf303c60e84bb171d252e1518692869f20dc42b834e91c31dac7f048a9870a201e36e87428fff055c0a980328b6f192c3738f8486231b848b640f3812603cc0af42e7880e3d0202bc04900ae31aa02cc63f0b35015e0258c89009a328c18880570612324c1738b71194e16dc20380588b6f1b840258c89009a328c7a0805885cf013465182e716e2329a173cf6918c6012c64480570612324c188804b191223841668c871ec6165c02ccb73195d015e188804d194616dc26a8ca71296015c65089590dc216544e38cae80af0b9c631894b009a328c2db84d5194e1384656831100963224454805711c201442b98c85194a04cc06b807f1e92083464982cd190d015e004800700ae016416386df01fe257c3d28807077e10b42a08cab190a15340b387fe85cf252c0268ca30b6e13546538311009632247b482e705c21b846438c9312b232844c68caf1e83084c7f3498d8e1216344c6495987560f2a4a5c04d194616dc26a8ca709c232b42018573194916de0258c89009a328c7a08caf0b6e329c4a5807b00fa256438483451925252e2db8ca7009a328c0258c891e8232bc0908311005e271c37083cb194225644a587090b1a324c16f8c86938f012c64489c719262dce38489588b6f013465181370b6d2dc609b84d50b6f10142834319884a1202188cc850266012c644804d19462dcc5b88311063216dc94ccf3b02310c660258c89009a328c5b98b71225a00bc01680ef03e2139403e83e886233214099804b191201346518b7316e20c4c18c8311061216bc08d84e589ba13943665297842207c23cbcf5d0f2e04627b4c1311ed121ee24f887aa52b07347b182190b754a4e161823506b943a62e090e90b714a462d182190b354a3e31e83c50b454a363228258a4631b4c91840d181a2036422c4fed82b2151c7f6528b81924352944c6870cfa188a7cec6cb1f394a1e3108235046e17c2942c147093e14628adc84d065a456c45052838712178a940c41b0926442293fc41f0a5d49f601681cca20318d485dc377233d1a6e378849f0d35407680e853f21751a6e29e91008d331a6c3038698a4f704cc08d52798d96146c2948edf06c949de7b88516a4eb1bac29e84f50e4e434c385527387ce46bc93484f10b823ddc109802d03d949c62b38768a4df04d408f526d901e22327cec53708563e72935c4a509cd49a61f3870109cd419e3789066a4cf14a47f652658c7e095a931c5d10e153d2e2c28f4aa36b1c848da52618ed61cf292fd22f0e15497615d80e905e1496e2aa8578a4b33e142fe834ca4af1c3492ac83b10c941861989060a4a70af41ae52518bae1954348524f996e3e123ead1fd055a1f52926d107078e0eac273524b881a0f3a924c835112e1cb2923cf710a2549160a791d8a48741341cf52418e3a1bfc91fc2b50d99206e40d886aa47b192c31584890cd948ee38186cca47306940f652198c961b9c2e892191f09435e45188a110a220ec2c8870d0366435a91bc6bf05d5489691288a2a46b072c31f8252908f211c43151f7a3ee2282919c5d10b2248bc38652318ba2163a917c84710f946c642891b0a45b0504915c0d7033d48a615d810505d9489e12d8257037e08b40195225909e19ba911c6d906da1ca284fc3b9213d45b631f916ca30b1c848c252199f1e19b2851c49b019a121284bc2cd036941ae08e8f3b81e203bc3664f298836199c7204ed98cc20a1a4e2c9c50ef1117e303861508b1115e22f860d08ad3b26161823506c535361f683a901fa48941df49d3800a026a4e3c13504220c241a149c58f86075c12e80b68ceb104424d86810cea188a4e1c2dd0211202631985e689071b842d1447d88fa120a3e7c65d0ed10a763c287cf0539076e4e981db1bbd11361df829990121e620edc9d32146441433481db053211346e68f3b0ae637546a685e8889b428c91689d317720a6438e8669089a199484b8073019a047c76c444da146076c14b922d0532274c88286690cc61d9c226850900f2050c09b81f30bd2367467b8d791bc20bdc4e385c91389113614b86691386126c20d8bb91baa15bc6ed844d20d5270e03a8073138617a42848de1245637524e1c07500e60d146ce429983b6274c14c8dcd1e7615cc2098dd485330fac03e807b03b60a6c14c89d3081e100c20489c310ee0d146ce8dd51b8636fc764812f009a0ea401d8f289387100c208840f03b60a5c4e990a313863b266ea84b71b85386e03e911493874414759807d00f61bfc1a289c283b7) (ReplayFast.packedGroup 6 0x16f29b6c4110d1a4dae10e85eaa6d321c43ec82f8a6330c0c7b04299881a4c62009c0c3086a0f0414c809e800712ec07081108003013425d8013000600043d78110a6cf01240948786a6cb01f403b866726c7196415453618c1a12029afc66708fd4d7610d913b06894d6e2cc81cca6b3037c09680fc900304bc3c343bf8c721a52004c03b10021e1c00483bea6af032c86a53558c2e188424253538502188a9a8c6070c2e094a790c21d1e414d3e04980910c454d3606b849aa6970ae401950318cb2106c31b862282b7056c019502b826640c217ec2b105fa40ac1a651198e4244629a4c2b905763eda9a3c54b08a14d168978f4d268705540a88f92a68318dc20d9085013b027499fc0cb011d4cf67c88670851b0a5c3374285851a185c14242678c9a099a403c63b100d4cee8e286430d721d0a99cc1c10361164e44a88510b254cde15e90c0a66b12942b3852ea66708b404a4f19844a3c62998c6550b7136b60928daca65f138408d532d826a0c1408c532b878e4c341d6847aa65318cc2ce4f4f81ea3d3a993c43726470204991532580f201d40cf53238176026a990c03b07ea3d9298fc40500fd4c76216809aa08f10140a09046a07f020c061903f25c54c6e34085ea84b70504285425184a2183c12d52df847e188a91dc14125bd20ae01681ed03de0b0491d44ff89fe017c41553198b32179a7b5c1f11ed616e22dac5b503e14c5e0a18344a62b0ea41ea5313881a0f2a988c40707d1016602c81cca61f050c2098506a32b0ad48ca530d875610041e345038816140a971c0c325c54c2e06184372613020c04d53078dfa15ac96c5305843e01fa981c1410192067a980cf3b02354bfe18783170d994bf6072811aa5f70c1c17f86cca5f3198c3b352f7843e0d1a90ac04d24294bd600d802100fd4bce00c801f00fd0b4e16f82d30d99202e3c8880aa5e310e404d52ef80e601dc28552ed875a0f22975c2d303990b8610f85e685ab042416a82e10d994ba632f85baa5c3134497052e7881e04dc2688502835f10340d74789806e1e22972c037025a0fec3c452e3886a026a970c1371ff54b7e01e80cf00fd207e1fa80bf086a020440f848ea5bb11942378622a5b7103c24d480387da0ea41ea83bf1006203296cc6630ed14b5e1b48874a4131b4439451938ad6464a81ec381241109f61d783cc84e309c481e8541158509c629e903c813b09c413e862280b7027402d89eca5ab037c16680fe8b2f165c7b152d3826e134408d52d180620732967c4db01e2046a962c0ed1eed06e60fc81a30371201610f82170b39000e4028f6500060f52071c0e101c61e3428b52ab85c20d1a790c0d91e412efe36f86dd03992e4625d8b90976b022c7c94b2f8c362cba5bcc05100a64812527ca4f177e2f741678b78965f09645bd8256931f19ac5d7498996ea04b45d849878c861ad41c2873d0e861aec363861b0b0616142c3854b079a261c4c48bab131e05b40c08b9504b2095c5b192bd16f6020c9558bb705ba02645d78ba301761a3c2218b6d081e100c2368bb1175a2ed42738709096e2cba4c7c38513122e944c386430d6a1d0c2a5873d16ea4b144c782c7059e0b2c5ce898d17454b162c18587079a2eac30d858502e2095c5b192bd176e4aac5d7868f254b4b149528afd2577172457d52ab886a030c04f498f93122dd42c186430d6a0e143a1854b0b0e0f345d5873d0c3616145ca818701be02844c78bb70bc21a2495e8baf04a62e841fa92bb043203145cf85e7009607ec2098bb1025a4aaa4c7c989070a061c05085830c861ad43a1854b0b0e0f3430d8dd3131d275e03480650a15263e5d58ba50d8e1b242c186b5174e263c7c980f713ae2e7417892cd8b1a28ba4ebc24317420e6c5d1821723cd263e2c1858512b625342e389509313190c35a83850e86186c364817d02f2096412b8b7b01aa3cbc17649878c861ad41c287430c361e4c3d1898913ae096412b821516f6263c0b38986931f0b1c36486b5172a05b45ba82ed131e04024ebc17102fa2e524c4c7930f46190c35a83850e8626240be80a103022e945ba80df13ae2e8c961c2cb025603fa4ebc1470c36374c4eb898d2586094a4ebcb7501be1e4c3d186c90d6a0b1c17881c501fe263e0928ba723ce2e024c4c989028e190c1c2861b04ae2d8c4c3d1fb130d26260a38643070a186c04b825904ae2dec4c382dd23f6061a4c3c6430c360e1412b825916f616142c186b50e7a4af410a86c9225e1d0c2a58587079a374c176922902f2041c5db8ba7130e262484580cb05521dac1ca49898c36095c12c821500d2018c28589d70551261e2c18585054609e4962908b130e263c2e48988a597050c964c40f0a154b162c292c525494b1e2e28ad8a58b17442e38b04a5871b1c364821b068e019409a92b781ee3e4a60bd2b7180e0fd460b52c181fe00440da52bf859e27b295ec68b0bc14aee30d8dd30d8e1b242c185850b121ad40298f5103e23d8c7c982ed061203da910c30903e1031e06391569ba7010401e82589783020c04c4b7b8b0616249004b77827a142a597c5830b0a2cbc9108b2493af1a2c152868f0546275a527ca4f16f60b245bb4a4f85960b345e049d78b1216140f786190b062e8c5d88bab176e2ebc6e98b9f025e00ec10587090096293c12181cd16c6116416380c3086a)) (q (ReplayFast.packedGroup 6 0x167aa2ec5fb087909a632e86fb04d216eaa2dc5c90dd21c32a2cc63d0b3d515e1bc8fd0a8ab1fbc8ec5453844a0d429dac38507264ed2a28c4a50d99513e1bf86e122560c440e59191217a20142068251014e3d62a26c2c100653ffe3338ffe9c830da4720544b8796115aa24c1eb0639511e38181eb064151163209346a88701eca20c0790bd5211e91888470cd917fe3f485170bfe21ca9f2c5bb27ca1702a1fc36927694fc608584f0a01b19242e88627219a4fc444181cf109e4032a1ec225052e490c1a6543b8b860c429e2c2b9278950e632e86fb0b7534060878d00a86f1c64418883710e6215c3008352a86b046c190543388160f1a770c14f1dc150c694783ac99073774641819919e94f1611493c4a85f18343108258a85b0ebca124445844e0eb432282270b0644ac0e58444875b160c31f912b075a5092a15d21f22894fbe9f7815ea853010401e8250a84f19941c685e2814702a405180b68a67109429954238cba16ea241c483284616728cad12b062246541d79422a84b44ac1889423881a0f1aa10c02f02bd46463709190a83f0de499b52f7826a4bdaa0ec701209d3bc67798ef1225d506e0b48258a833361c693819519c9505e0df8258a82b33bc0cc8c7c99d331dc67481991b4d504e076932ca82331fc67881991bad503e6cc8ce7033231d2694cd291b3206546734c5f996233240cc8c5ea21b0dcc886540d865a07549f8540b80ea01cc1a253eda7da296c1948a8aa7db0cb49f64b5d871608c41b04b53a50e3e741b14b4996ba2d242e38b52a81317445ab54078d7a14da8e9c38b23a548ce313923287b30f640585405a65a046408382ec875b0eb43115403875a0f32a00c21b06894ffe326866e8387070c0195337870e4cda88bc3ad078d2a3688b835e942f285c52e832915194ff609e8108a7f701541f28032901f203c43050df8c2e186c31090de9db307ac76c53f98b922d1a50bc331065a285a948d30d0b36101c94853f7876a12ba9fac077016d4fce7bb84f0a5234a442f4859aa7e31ba432485c90b56437438653ef805612ba9f6c33114294fae1a282eea7d34a1c7ce8364a7cf1b9c3788ae8a44b158c7ea50e78ac21d2a2aed067093e1574873889ea36317443698627244a16dc14888a32362094a9f2c4070bd54f8e31c8696a46f1ac491b510b8452442a9f0c13502354f7e0f58703241a0c742e183270e194f7614b9224a4ab1b5c9ee92551f3d4f762e8828ca7b7196c15186390d26094c2e181b327a54f663798ee51e363e142fe8f78a7af08bc0f281b0a1e741d44468f1b1dca1b5c31690f306a21a9c2fe8f84a7ab1b9c3798a78a7a718b436b85909f3f174483045318d960aec7cf8536851b193414644ada79a1ffc2988533095a4f462158032a79f07a40d853cd895610a429753cb883e02ac7aa50618dda41829e4c04100de00fc036834505d144de20c853f226e444a9e3d1f105d54e4e01883b327254f160df81b0a7870adc89753c1a44a1b9c1cd93baa77f18e49dec22b04a54eee2e891f7a3ee16da9dcc63510a61ac439e53b7843e17aa912c64b0c4e16dc2e89224a37b46f430b938ca76b0ca472153b386d6089483a900f1ef11f760ea87dd2763171c83b53af86d61ca44468f1b0de63de42fe90f8a75b196c11382a30c720a1c7b18252a75743e49bdc88d0bfa4dea9d4c22b24a54e9e11386390c453fe614b8ff8a74b19442e2828ca51b1ca47be884c9f7b18e42128fbca4031914946920104ad42fe20c853f217d4e8e31786271591495e92b866ea74328b420c8a20a1f343e47c251a5a446403c8d2539f8b8a41da95dc5d125754e7619586ed0e1947fe15e912e81c7128c07151798b0a47fa30ec72122f1024e30e809280030fc400044ff825a13fa02dc1f900b50b5609d82d4a2b71b9c8ad520f880e483a847c721211d424e02a9092a70b0da49c2538b8dc24e2a947c37f251d004e1fa8012851b18a4146482b9f4620aa933c51b24cd1aae2fb86aaa72719749c9539b8c963eea9c0c6352701000e0948002a0570144815533b870a4cea96ac12b25a94e66060809aa32b160c8ca52bf83f24afa955c13b25552dce31c8b72a12f080c84b48458a9e21129cbc55b1099433637490cca71318f49c4429984320a629adc21926b54d1e1c193469abf08646af52eb842e4baa97ec13125f916d610985b4a3271bf48c949ed83f227b2918c627246122a631d88a8965f182459749c38276270a928c63324a1478e1bd91e2a2eb1c0c8ba40b1817602c28f6c13523d921fe377887e90df083c43748538cae214a43cc6ff10f148e6106923880af011c02b4959880225629cac40b19491f3e37d87cea2571b848954f67834a3d9a9c9c6fb21d1024e7a7809302bd4e461b4829727094e3e1b7829720ca48429c6c38924a54d2e15d934aa0271084809815106c54e2e0e5912b08a64a32830c32d0e19390636a9060888b39042228254a713152c45453878ed63c8a80ac0ab0b06107c771845d0c46054c0ab83c520294e1692192d6a7070a8c8cb5381870a1dac3a0537f870a1d029bec85711321caa9bdcf1b06994a3e37081cb10be4a3c116822900660aec08282f0a6f30e142a48806a33f0e048cf5377a61a16e29bac5ed0bea480a9b9c7030b814dc6209850a9feb3b6c0f58ff4a043086c810536f8cc2) (q (ReplayFast.packedGroup 6 0x155c87e4fbf8cb23efaae0c5530a7a45ea90cc5b7114220ec90c857524c514668d58518ab7715fc31795baab37170cacd55bf96124ec44f255bd8c2a1172addc7190ca60894302473f8dbe1cfaadcd04f15e14e7636a939ca4c71b4c931552b8e3654aaadbc6d30c5e1642adac643233d56ce1138252ab630dfc4dd55af8cce0a2a0dbc1a3036d56b627a8576ab570cb417d55a9844e196c15182868f93188414447c18aa642c20ecd5a9136506de3e487c103b243340db55a99462566c51555a789124862ad2c3672b474f64ad0c32d2439567e1f384f0ab3b089c144559b8e0219842dd55998472091431145bd8caa16f21efc5d90e0219541ef85b89e33194c78c52658456499208ec1310239497e1dc925e838718cc37081c2ab1f4dd487c552b8cce42baa1bc7012a55417e010958e8bff0ac438b814f286e17fc82f54078ad21094a0394f4ab2f18e43494f1d8e3e10942b28f031ffe0a041178f1d07c21ffaacac1cb292d508e2e181cf2845564e114935aab2318a4393558f80ca0422888c641222156361f083b6ab1714e429a5589808600f422e45bf8a1613b22cdc59b261a16faac3c21726a22dcaac2c1d50fd240ec17c5583826e4dc2ac0c6350dba4ddaabfcf3b02411cbe77f877b0e5e0d32abec1350239446e0a3911aaaf712942b295771e0555e61139234a4d7159c935505fa0be0d4a92fc5d124be48c2abbc70107ce49a496284f0a86f0ac40a79436a2ef1c5c3a388a122ee227a86ed0dd219955d62c285e1184d52063819480aae746bc0f755718ed621e2901c653044a480a228c38308a155be2a7874aaadb21cc4188510aad71ac419055698dfe559e3318762aacb18fc7b155639e0a059c78155618c2e095a93fc54724fd557e365944d085214da9e8d3cd27a214ba92ccee51e364962aaec157085614da43fc5c710fd43ee8d790fb24d1556e31c8256a7570abc9ba93ab2445556620f9334a797151c9e5537d86da4df27dec159225e1b247de54618c725182aabc549270155567b18288a89b0afca265553930e190c38f9460a7b7089c9ed5551a66a18547eb554f819a4352aa6d24b079e102434a554b8a9240f2aa4c6fd0d99551e31a876b0e75070ea5181c2aa8b1094a99c52f02e614da3b2c7652a661da2aa1cf0302e63c12aa0c4a50ace14daa9fc6210a6954f63739510aa77010401f82f0aa731b7c91f55378a923c12a9ac56925b149c637e9270aa67195c3ba5531884a14daa97c10b09d554b61f387010cbe43a2a95c3e721d154a632990f8aa4f1afc3b45525912e42aa9bbc65526ed548e3218f970d161672a90c7010c393fae39f8feb0e85391e19f8e46aa3f0e24983551d8bae46ba9bbc5d726ee166aa8dc14f0ac2469c2895519a4960f3c2048690aa2f086c89a55158a0239728bbc8731f4245daa89c65909261a52300c7150c0154463298f84aa1f223477285b6aa1b1c0c827550b82b244baa84c20d03dd541e0a785610d5d54162a38f049e871c7c32d8f428d5f0dac3f346ab8fd21aaa300c6010d5e21cc42b86ab91424962300c6010d55540e1ba9336a6fb4df443a4fd38cb63f4a9d3c65b274d5406205850aa9ff065c64b54fd8c6e010c01e94e2a9f71c743328fd2a9f31dd4a7a54f782b24622909c077242553d62b48eb2a9e31904a7851bd86ea46f29bfc6410a964dfaa79c54b29b153c62a5837d0e813b7e0ac8ede9faf159c7eb54ef9d02325c0cc8d068147124c05152798dfe0af4941838920fe49e2a76c54729b153ae1bf94dca9d315a4a1354e78c6e124c7f754e5856e0dd486054e38926538620d8458a9bf14e4a6c54dd8546536e1138fcca99f042ca6754d98926535e20d9102a9ab0dfc15b822b268a217c0df9012a9a710241e754d186f64ea2a67c3271eb51f5e3eb87f6a99b0dec88e54cb9e9e4d3c0af54c9a6e246baa63c37d266d53161be94c384564e32a60c29103660942a5fd233036652f6113885ea9770a5c1d25441a6e2104ca2050c1871643023c5c71905621bb43c5917ea9730ad4083833b05d952de32e85b8a15f190c4c390aea7ff0a5c9ff54b588160f3aa59c369074152c61b48331295f487c96b54ad909e210aa55c77f28e5529614b94a4a9530cc49c854a78ad6509aa52c64d0ce1528e02180410b452216442877d24b5070e0e18482a9431bf42734e438716390a443c887293f1dfc1d0549d9f9220f492d549b8192023aa4cc5c3235d525e128949583020ba28bfc6ed22fd433e95390cea927059c6c747c781263d3c0af80910f8d13be14b864d09dd5246a0787591b1d4f5e0e093d6937b0dfc4de548f82b208c4863548d822e12a407b519d8b024672a45c65b072d028e20d86590c6e11ec842895901461162a44c705211d521e1cb91c4a90b04d47fb4f1f86221a2ca2747139ee2444a2f7c36b0e260ac437c85ef1e3e1ca2298c531290718643664531857214c2a40c65f0b7151fe9a586cca3fb191405591fd073e06cc1488254a8fb00f401f8188a18f0adc86351bf8df246fa654c193195151ee3c98bc0a8f306cc148822304a551de02980550b8151d63108254a8e70a5c1d15471865a0e82a37c419087951b60ac93c2a8d7051c9e15469867e0dbc1bc8e42a8cf06941905465834a07ba134c269015a0c62935c6fd24d5518e1c4910ca8c3089c7ff545f8c7e) (ReplayFast.packedGroup 6 0x48e40e293e4a8931ae43589448abcf1ae4a8555e5873619baa7bd4f70eb2577e35c86b706ea05641b186210a6d447e2ad911eabab134428055cf818a0a729f8c1470c72195c35b86b50d661ac4a1e84250a72188c2bc822902ce20f43ff8dd10f6214040cd83e127e1561e37086df1601533e36786b1104a20ec26094cf0e1d4aee4ac847ea5474aec951552d961e2c4c2e88b00aa4b2784a728a9c969b17242e28b4ca9830e3c983545d8cc611eaa1ec4250ad214baa1bc6290ba24f4ca608672a14b18c429d86a50d3a4294858541d8a763e248e1874b106a1a943e05369907e20f47d08ee50f821a943a5502f8c7240ba6d6d1df1b593e467c894a4a6c7022c0af530588224c1295ac3310daa1c3291ac53d2225428e20490a287bb0f7423e50ffa1fe14528f4c6950d3218d43b7426d841e06ac13681eca2cf0f9c948504583f24ad27f2c0cb26c64cfa76fc40b0086013c06590209c8b1dbc3494bef8836124c22a478d8e2e42d424f878c97cb22242a48ede964f157c8534967892619647f24963a8ba19b2439c8352a491f769e990452225022604487db8da20cb43eac36b0f0a1fe41d0439f81ba1e22044c39f0da60cb404481d905621bb48d089e716061f54af2439f865a02240ec82b10dda279c1cf943d20d2561458887e9161640ec41d82f922fe41840e785c3283a13d4576439f811207644f38b170e360cb415886ed05ea0da451c89872a96579436f87d516061f741cf8b0b093a47a457687010d9a0ae4a9647d58622170c2eb916716150e7e0ec89e7065a0ac438c86ed05ea15fc3ee878b26d22c2c27a81cf0caa2bb49e2943681130224368839f05620d2437682f5065a1e143ec82f9039e57523c2c36b2bbd13de11382a306fe48d2044c1d909ee468404444f988321812044c08905ea13dc19f832d03b22c5c51c8aed06d2140427a83851c8913de1cf81d909f21e141cf81d9162e2bb436f83830c6a1d0c2a484f523d21e2c2bf84f68f0b0e7c0ec808909f31b4c27bcb1716061c6c222439f84ba561cae784f70e461db4196836b05ea0cfc5f295e303b20ac4376896312ce2c4451c8aed24220e7c44984b50fb513deae787230eda561c1b595e3065a1b440ec82b10e321bb41bf8bef09ee2c443148729112640ec41d887305f61c3425a85c306222c9a27bc36b2bc60cb436881d905621c643769075112640ec41d887305f63e7c25a8b30873f1b541b482b10e321bb4438878b0faa4da43fc887d09ee13e40fc81b7073e0a6c3c255cf83b22c5c3b995ceabcb076458b959b8ee656d2ac3d59b2b0d578e368917f10fa577e77f877b1ef217d4394559fa1a641d2acdc6d103b20ac43768b11065a0dac3148729112640ec41d82f928b641840e7959b1615561e0ec80890ee62c5c0ec95b5234155d61529586aa73160caba4fd38e423f4aa71c71b2a713ffe38f8ffe8d37154c34d53cf8c6e538a857c71b215d4ee615f93cea5d71dac9dc41a983524baa444c54906fa05641b186b92b3e22224e2c04b13893e6e3908f9aa1af1b4c86b408983b2577c58b80892b9f076417a832d070a56d419f95cf1471578603a85eaa76b106429d843c81131dcc0ec808914720da417a833f06924ed2044c32d03b20e0c36f863512d2259438d8987044e0a8c9d3844504a6095c8858089160606cc8468a3116161c049a486cc9463171c51890ccabbf076456781d9162e57840ec832d0dda577a287c2b10e323bfc438850f228957861c294dcabbf0e149c494bd03662c449198b02ab9b0da451c55858562561483444458cb60a8c22255bb8d622382a5bc6fb296d5696249847aab4715640878d1a949b17242e38a4ca94718eca51559f8c1a1d0aacac6490cd949b6889926d27614a660558250899f1c7437e86cd09e2133c09b9298a9670ee42e190b6a74308941a6472f8e5e1fe4a385347870a3922878c36b21e21caa78bc3850c861d020ecc1d90ab63c5a917c7012b3d290eada8a42946348bcadb471185460efa0ecd5cd0c86227c7d088a120761d1437682b103b2552c8cf93470ee628c434f86d3065a0bec0858711158a1f045774711913e3e84450883b062244aca1285c30d164c3401283af0e22513c27986bf09da458427a87c11581458627a8ae09463228441d95cd03b2552c81e87450c86467c3b986ed2b4a28c429c832d22fe41842e1903b05620be40e793a122c2227a9d0caef219a13d4578941d15c128c618885c30d161c34193959483b35734321889f1f4256940ec86cf0d3e1b548888743144215243e08a2c83b3577c450883b20c240ec15886ed065a0be40e7917f0b86568c28695cd114e1dfc4518a310a9652cc51793a11442433427a95bb03b128c6450903b05621bb419682f9039e5734321883b2b4a28c2aefd5a32b9a227cad288070a72458677f8fa122c1568ead1832d114e1dfca598a2cabbb0da416855a3914240ec15886ed065a0be40e7883b2b9a190cad28549100e28c63a087430d6241842e187450ee6413c19695dd219a568c51855dd945e568e1b495a2abb708a40f655d987560f2228cceff1f421462aebc2a30d2957561c995a8aba713d4575494b8c72196c4a555d1a9d62c3aae7c3691c9157363a2876f06920bd41c982f5065a394c6dc95cba8163cbaae4c65908fd571e35490b0ab8b12243158670ab87))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c367870d0e1613d4575928d039e1d3c87d8565073646ec57b528d8dbe09a427a8aeb0d620f9c2e0487f8e26228c450883b114a1ed436f8aa1140a097453d87e504d21d1416d86b90d6221fc86681cf064e40da502c6df14f61f9413486e705b61b3c35c86b1140a2c242e3887f219a1c2c0e7832709ea0c84575810b0336051c0a78f0315ed281636f89e514f609a437386cf241a170c38584f51f8e2baa501ca051406196c5824a058caa19845024713a39e09a22d6c36b20e909a62d6871305b609a483a888d1dca4a3437885570e954a3694693f30b5a0b6c389826920ea2234772855b109a508ca7b8aa6a51b4fcc2d682db0e2609a431686cf27ce4a34a7b826928a64f9c36782db0b5a18b4389928d20ea2234772900327e62a6c7e38a66a9ef0dd499b8a78a8a71c4c2ad94238b5a0b6c389826920ea223478d8ee51fd14fce13493f2a7ff156c7f453f38b5a0b6c3899075111a3b9480789e2a7cf156c3894269a7ce579c2d6871304d21ad4359822b15ea154ca0e903115954f9e2d691f386d62a7a389c713162945d691783e7221245d408b8fb69fd31d343a585fd23e51c4e3898af50b5a0b6c7f4836b20ea223478d86b706d615a42128537028e514c8a289e329d229e27f4ca9f0e262bd40ac8fe8a7bf15a421281590a6d1c4e2d6853d05b64f7c0a787130aaa450e28986ad22854f7e9ef85ad04d20b6c3708a9f232615ac2aa80a3159651ac89b53df8aaa16b429e82690cae0b6c36786b515d2127c9ef8a9f1f5a429c56553df829e1c4c28953af8d6253dca7a526b87c20edca5a926aa74b01dc7c651718aca577a88dc3b9279d403e2ad91a2a00b0374092917095f71efc3f1469b8d6e1ac49f984e684d31a6c1348b0d15ea192c802900f27ce1bbc57d8b06a01f2a7c16d86df162618b44ab895b0d9e3e1487c889f06ce1dec88985392249401613482db0dbe2c4c31686cf200a4ebc53c500584d22c3432582db0dbe2c4c31686cf06d640147d990f913c62c1c7e393e69f232234772874c95f7197c21286e10d6e1ac42b2957b07ce44249348fc722ea103caf7469b961a09a42b082690b5a0b6c367869b0a7a2ba4889888d1dca217480193d5160e3f1c8d189e28fab192c3a6426985b616b41348b150dbe1ad435887751d66405ca7a854f15ea198c29e9113111a3f24574849f0a26053c7d68a9e8ebf1df42bd45ad8dbe2c4a134c6df16262c5416d86df0d9e1adc3588b0d159616b457a8425287a15a429b8539028e42ac4468f1b0ebe278c32690ab112a213c3e685690cc618b414b87d5274a4ffc2438b070b8609a23afc75f284e2a7cafa8a788fab3e44855475f8eea3ea22d6cb150d9e1ac4a818eb3202e153c8538ae885b71b8457f95870dc21b3c35882db13be16b453a86ed065a1f54581875f15320ac43c2836b2b0a1f6443e8afb05f2508c830475f8dc24f0c3af815915dd1d7e37093c3028e561c29e900f158a19143ea8b03221a0dcc11585ad14ea0cb44a6894910be535416f85550ebe1d5c732500f8dc216b453a832d2b0e1bb436786b70d6210648558893111a40ec41d8fc922fe145c28a84f30d5a127c2a782fb2a5e2b8a3eac6e105b616b453a86b90e8a0764a438a988b5b1b843ea8a990b5a518c58145ad8dc21b9c8078aef0b5a561c36795c0a01f1b843ea95e715311f562d686e105b6277cac386cf0faa2c0c7fac36b20091f563ea86e11fea053c5774ff58faa051c7f4c6b71e8715a4a9843538d5a0d4a3eac6e12b0e0b6c4ef85ad0c070daca29900f241116b6370958705b6277c36786b70b5a22343018a9906d61cac3ea8b030a7214f4a1e8aee8fab14e41b58631158a1b9ca88889f1dfe22440a3885b105e2bba301c6e12b0e18c4562862915fa1ad4359822b206116b677285ad1532518ca9e8b028b5b3c6c3188ac50bea0daca29911b1dd22bba16dd5870dc257c437087d51e862c0ca13838d0d62561c36786b90b5a0b6c7fa8a9915c60dac375920921a64f7a2d6c6e10faa3d0c58194270d62561c3678fe90e4e16b444685fb1f92180c2b48ae310ce2bba7f4c38d0a7a54d457745ad8dc23d0c58187d50d62561c1c6942715f61ba42a786cf0d721c9c44a8893111a1f94412883b1f9257dc0e785ad07a257e418f810b0c062b8c27a8fe90ad22bba301c54f2b0e1b8436786b90ace2bbcaf98602abf31b843ea86b115f61ba436786b7064e0c2438784f309ea13b457155f7912620ec3708f4316061f54358838d284e2bec37486cf0d720c74193870f09ea15ac57155038dbe1dd27a1c7d50dc2561c36786b52a062a641b595f715de3d0c9048fb3111a2bec7728edb244a0f9c5714f438c5218c457e8f43158957deac386e12a06541c54c5503aa061f563708a752bee2bbc3ea8b0303b2523c54c47d58dc229d419686e12b0e1b3c3ea94e5153157de370894d1292561cafb8b0303b2158454c884d04623e24562918d1f9e191413d94d4abef1b84ac386b92be6539454c95f51e361fdc196836b074157d61b591448c07144c28a86ad093e180c2f98ae30e4e22348c98f1b06a62a62af9c147029e474c54c55f18c5218c457e94eb158943ee36786b721f557be2e085b921d2078c2f542db870e4cdc16d9448abdb101c10c85eaabd7225c8e055e986d61caa877c36b21dd49ce32f9272a7cb) (ReplayFast.packedGroup 6 0x55c1ba82690dbe10bc3d885d515d51ec62aa86eb23ea13d487e8841107e20947d0914f0a2629ec0a389cc8bab055c36f85d52a3e29ea2eac15729ca1b7c13482db05ea0cb48be8b0921ba56fa2c7d113112e1df42aa90fc885f10bc0ab946302ae195c2aa837505b64f242c7815705b609a488988990efe225c3be889310761b3c19690610b86195c1d2857b0522121c34c86950eb2183c8c6442f82ae195c134855505b6444c44c877f112e1df4449883b0cd253943679283085e22ec45b89c124b60cb4830857b09f613f41d285d52b9d10be0ab86570aaa0dd494193c905b610bc2c7c8fd0c724f0ca6a8147226e29aa217c1570cae09a42aa86b125060b6c889888d0f62224c41d94e50d9e1adc936906122fe170c27984f5085e2b949e184eb028e4092217c2db02ae1b8436f86b1296e413c4ac92391bf2028c2a642e59b6609ae6ed87591bad055e0ab842f159e0b6c36f8b170c5a0b9436786b701560dfc135889510a2312c2c7911b162109ae88990750a720dac551826b0a7a2be2625c851109e4f4c14681b3297a279a4b1c88d20e910be21682db02ae1b7c58b862d05ca09a436786b7215a22544498851107656dc2c781b312c610d42178e2115da312c6268af89c431bac84e4c4b9e0a38846254c4da15a22347e485410aaa402489b946b1545312e2a685651e06439c0b68b0b05d20c9c866496384d20b9416d86cf02ae1b7c58b90ad112a2144adb81b31032150431686b712c64ed421e8af9082e388c7108e2f0aca3c0caef816d02e22a8c17490e706d631346258f31189d38be5768559208138863b78e209c473c14297854f208138860c2817f1885258e16d81570dbe2c5c17286cf215a225442882692b6e258c9258e2f1c760dfc7108e250d12388a71dc09703660d9c1284e2f885a1b7c4b18157162e1504172924b1c5e15343b786e11c764db40ab86df162e0b9435c92191d0605fc6f04e3b82ae1b7c58b86b91c7605fc6e64e3ba43239da717ce2f1c763b5c3468ec49c771a2c3478ec29c5f38bc71e86891c75492e04b826905ca0b6c36781570dbe2c5c856889510a256dc0d982912495258e16d81570dbe2c5c31682e504d21b3c58890ad0a82122444a88511032213cadb867312c606cc148809724970dfc12850e98caa43a28ddc6e9235719442d44df78c724e0a28bc51708a92c9e18f94470729145e0c2845885cb09a416d85d102ae2c4416d91bb0d9e09a40ab91ab05ca37dc28b85c3235e2c9c5764df78b8e2c2a172c2db04d2171c0ab8b0b02ae1b7c57c876f05c9130e08784c285cb09a48d581570dc21ac432a85c30b72256416d86b929322bb428084f51d4e16346fb82e51cf64866a85836b154546ee2e191bb2432259a8b8d1710af5486636f876ea37709a416d85d102ae2c42715ce2b0b1a379a820caed09ea410488951ab82ae1b7c58b451782ae0e64567435186d60d421ccd1bb07320b6c36f86b71522486428b82711586444c0a7888d1f923c6c28990090d5a46aa28bc56904d2492c56084f50d6e486428b524b8d6e159c87352198a9e15648738ac0a3771b7c5664517a1ce50f421285010a6e059c6e843998dbe2b3436f851704e21adc1cc45178a2e055c567517d8d6e1ac42b592728a2f145ca368ac2a2e3223c88945178cba09a416d86b70d6a45c41c5838913a229ac92a8ac92226223431c8f4d27863f2420b81470a2e145424f854f2aee2b028b8c7cf0a9e444c4468fc922e2051c8c451718a26127c9838ac0a2b3197c37086b70d620f8c1db924b0b71439e8d792692b0648ba65bccb720c13e9ea8793c120e9055e2ad81569673196423d4a05909e5792501c2e7064121fe0f595a88e9f1b9c8734713a9322ce225fc3e108f50e6629c826b82b254fc863415784d21b9c16d815704d60e6429e8541243214e4af38af329b22b0a1ccc6df04d609a416d86e724322c3c0ab896112ba14e41ba912506a75364138426b82ae09a4373874505b61b8436f86cf0d7209ac1cc825d0ede1d2c1a988a1114a229c1c3883b0efa1dfc53d857b065a41847cf8487219a0e942e1952d14060a448f4439982ae4f0c35c86df04d2055c13589e50e8a1dbc1a991a3114a1df487e8aeb05b64f74587889f1f421ad4359814706b640c48b88acd1f4e2bda1a9ce911b72059c8be426b84d21b9c16d86cf0c5a45ea0abc26902ae213444f877b11461f940ec82f50dce1d1416d86df0d9e1adc550862d22a2444cae08a910a722a5c42d815304d6272c1cc93b1153655ec2808a9502424562135c26902ae0764426889f0ef61b7c550915115220b6c37386cf0c5a570454b907506ce228c427885129d6448c0558a9d090e50da0abc713113e1dec16d826904d641d4889853d0a724544450883b11461b9c90c835302ae171c1b58a9a82af09a416d87131146228441d826b113e1dec8a89075222614e429e86e724320d4c2e1836b0d6e1ac448a891914c22a4454b8a9d10b61954827815702a616e40f483e300650d4e1b382db0c5a214413486e70d9e1adc38693d30b1e0c9c0d983b905d20dac5488a97153a18dc20f885b02d21172135c713114a1ed444f8eff114220ec41288a30dbe2a84502887f1612197c11282690dce1b7c358874f0b8616ec2dc81cf07a209ac8d78aeb09ea130c25f819306a51d3e11286df04d2)) (q (ReplayFast.packedGroup 6 0x2d62918c5830b0a4fe45a75219a68a0e52904c6bb0d9209e413a831c974b095c0ba8ba517460e6c5d0498f976e263c5d04b5586ea0baa5a5c583169616145aa8b0d0b8e261c3b69538976b03b45da51f58cbe0f9c9b94a5d88222732528ca5d14a2171c52b51db8c1e185c3495185829254ec8c25027881e409a8ddc60726c146ae206932aa333155428a4f0da89a3c328bec6fd094a439a6fcc4251bf145be331841b090945667d0877b21621a7c7174ff38cb20154027841b1fe5453e32e86fb28ed141e03280690a0d450e32c860d08c61a42502d11b0da218a432586e70b6e47dc50288a2a23718a4a879208a1f71bcc82c50e780a2015427849758e0a0afc3664973953a153c2ac81591e0625cc4ba837916a543762b98daea13b03948b7504180aa4c7a812c1190b7d3e56310860f2b113d4e32187429e631294abb4f018a02346a76bc7731e2d1d2632987489cdf0cfc7294e3b8c860dec11591db0e8538be29f90aa9c4708ac1b24df98cc6121268ec7d30d55313620183e885fb043c17e442b82921c7c30c842b28fd312e38f94830a6d14c60a4871f094a159c37e85312a812c1621285348e7f0e0c39f48598afe18b442c907495cb3fec0c549cd8b0a160c2f349c18c6214fca3747498e9227043508f0093833e1434e8748928318a439448bb8c6a467a45bc835114a20dc42b8fe8908f087c1a1480385d61dde10891f08ecf052417882ed042e44d238ccfc91dca3e5236fd4070cc615a41ab87668d671c7ca2846058e8a16b633487728b1f1ab4352869f06d610be9ba958f26f61ca21dec149008200fc17743bb829201bc020803f00da4faa1ccd5ed0b810d462e095ed0b750cd631f944e85bf043c67742db88365692134c657071e49c20abc04b2089052616f82db04d2052429e9113112e1df44468fc9112620ec44a87e5085e0cd42c7925b152a13cc217815704d20b6c36786b70ad64c1c93494a115360f4437485c7235641844e5838d14c10cd62aa853d029e450a159c37f25310a561b595e282971d6468e41498d62055c0a485ad04d20b7c36f839902960a5416d86cf06d641d4449889910761dfc1d08327065a29cc1c6930728922b843028af0852b1ad4359946082930e640ab86df0d6205240a5d4f915e5052613482df0b5a0b6c0ab86e10dbe0d444ee82250cc618b41b5860320ea223444b88991e361df43bf834d0292052c15983a107460ccc19a8291052a18e41bf83bb29b2028c29c854f0ad643f457043bb9282251456182710a9a553473783bd07761dda1a8c6b7084a055c2b48537287a054caae82df05b614e4889888d1e36051c33186b50c723d4c11183508b5b055c331839905be10bc13482db0dc21b3c35b86b51232245454e8a97287a15a421285390a6e444c449883b0b5a028caae81530c723d4c11487ff22b21c6454d8a950c0b171c71045ad885e0e6454e86b50d664e9a1ccc42f02ae1b7c3588669073216b4a7c8a968b5b0e6416f826905b61744334862d085e055c36f86cf10050e661cc82df04d20b6c2e886690c5a055c36f86cf0d6a1acc2d692750f1615540a791371e522b022d6c2df04d20b6c2e886cf0c0a388443e877b0b59181636f81570cd21e2c3028ae090631adca1e43998d9e1b7c16d8269085e0b7c30285d10cd218b40ab8399152e200e93a8a950f171dd480b43998d9e1b7c16d826905be18142e8862d02ae1e2c1389113112a224c44688510fca213c41d8fc924623884418866d091227441cc8ac7100646ea3c5c2db04d20b7c302878a906317ec326900913b91e2e2e8864506fe02ac3c59113112a2144427923127a650dc1dc81b3090e50bc22c478b8ba218b429c853d13ba106c326845b08ba121c1dc88468c0b19a40ab86df0d6253e2287d42714c10b7e36f842f1542055c13482db0d9e1ad435986b10f163acc30289e5284e29ec3ba832d0cd2574411393a7054618e41bf8253084a0b7c57b850f0a9a1ec62aa8e5e8c0b1b7c12e81570f161ac4759866312c2257413486e10d6e1ad435987750146181421285370c72188c11487ff0e322bac2ac84f527e11c66212926a8c0b0b6c36f878b04ba1b840ab86b11d661dd40518acd0c5e10bc55082250e3209a42bf8af70a9a09c42aa84191bae402489e8833106220dc76586051076215c27a865123322bac58486a721f51e2e0ab856b0f15143e57b82710a1e21f47cf95d08a1f0cb4376857f0a1e0d9ca5f95d08f171b7c3d88af704d2153c2178aa102ae0b6c2bf86cf0a022bac37591f509ea1e2c53d814f116e1d646ea8d5102ce058c766827129b2191420d8b0f24be117245bc1570cc609a436f84f50dd61ac4a6787631a8a36c4418877502ce058c85a94e715991ec62b481568bab0d6c943442f82ae4ebc37086df085e1754587952d0eea055ca7286df13ca193416d862704d21b3c8de8a7b0dda0a5c19692568bab1754217815729ca0d2413482db0dbe1b3c3ba91bd0f62549453b853d24da163c5828ae70ad644123d8d2350ba22254449884f10760a347cf89c08bab10bc0ab826905b61b7ca7289dd15e62bdc92a8775237a29ca217c15729ca09a416d86df0d9e195c2178af7128e250c4ee94630c725354539827124da444c5788893107645fc8be9160885f10bc29e86df085e09c431b81570cae25744b094d4885f) (q (ReplayFast.packedGroup 6 0x16141f58b8514be301a5c2c3eb25320fcc3f0d02117f9174e36486b504820bb45bd41b996fa04ac95781fd039e012c5e181a3059a075c3e287c30f761f840dc83370f72295c3bc85d3180d03ee06e80fa96a30b1c5bd8bc3059a2e1252bc5830b0a4af460447b983fa2d445e181a30f722eac3e18a5703ae2e1c1948bc901ca03b45be8b9925aa1e943df89ec97930bd417b912d170d1ee65d587b916a22f0c0d189ed212e2e161648b7d02ee2faa5a8cb5117ae03041cd8bab16ce2e0e0bd8bea96a30c9c36486b504822dec1768bab168f04e48084a5f843a1a2c2f24a5783fa0bdc0eb49bd8b8e17145864993809e014c147490f91321dfc1d148f7932629f44de8993121e287c47b8241222a1b2435a8be717a6285c17b82ef213a2e4a50fc5850b12083c0f849cf828240424dec9cf0edd243e4c9890f14ae287c4de839294af273c5a84a4f807e16242c3808b01ce00ca50fc6110c360a1c4ce8bf6921f243c4dec37911ed243e487899311ee44541c88bdf065226f24e7c8f7070644544e78bdf11ee264c87049cf9326285a4cec5850b12084c0f848f791ee2fa488a8bdd139e287c4ce906f251926764c99115133a2f744e788f5251926763648bdd0b0a1ad44ce4a1f93260e4a4e7c05100a62e0a47bd1150b06273c50f802100ca420447b8109149d287e4e78987143e26b452f8369251a2afa50fc36f143d273e4c985850d6a445436482eb1e5a243c308861b0b06273c034804f11b20a244c382a31fc626943b69230939f445436486b505da0ef4487861b0c12295c1b18b470e460dac92589cf1bee095c914908b04f21dc45fc4b47921e295c4c391150d920ef435a92291f26264c2c282eb1e5a0bb4487861b0c122824050908b04ae09e484e8bdf17960bdc5c24a579326161435a91150d920bac79682ed077a184430d860901ce3e4c0458b4714ae0d240b6874307260a3c5044a57a22a1b241de86b505da039c7c989930b0a0bac7968a56968f445436483bd0d6a0bb40738f93132616141758f2d06d6295e04589930c22186c9a189cf07260a3a4cec2eb05da3cb484e8b82921f264c2c2858904ba07d44878391179607549ba899d17d20dac4c38b5a933b16142c4899304ba07d448783911796075488a8bdf0652295c4ce838316b526762c289930b1209740fa890f07222f2c2c181d5168e4ecc9ba490f8d9244bc2c28589132609740fa931f04ba264c2c2890f03aa26749a14b8397060bdc5e45375953607544e7536180f601f419e5345975a2e7c2d38bb6a65710b41e6529fa53e309a98fc3971795164e31686d70b26444a94cc3f907fe30020dccbc303722f3294bc5850b124a5a88ad2992229287e47a836b143d4a662c1858525322c0a94fcbd30b4e304a94ec143068a01f42855115a22a309c4c3876e933f2a8c53e80891629243e487899f03aa23625e3cc27181216345e3528d8c361b2494651158b0a264c10f8583222a179a7fbc41326e201e44e64b6b843e29724c9c98713252d2e5b3843717fd2946198938493271dbc5288993184d29465b58a511696160c2c2929f1fee090c95e86c90d6a3ccc5dc4ff7843e297430886091fed492e01e80a1020a3e4a50fc6110c321b243048a1f11ee4d127fbc76f0d2d2dae528929d1fee492c16c8b4b1bee264c2c2931f05322daa98fc39517ed2dae94e858314a23fdc19c924b05b2182430d82570b0a297495e86190c12116460c8b6b263e3022925d29d1fee186c304837f04b13fde5288b4b0d76186c3648609131a09549258ff7054604d41ca8324a63f10d4567529d86f24a74528813f0c3618248088256a53b1b2430d836314a2264c3048bb704b2160c2c28041268601a4170526b85b2095a528ca510ede2ee28ffc61b0c1209525d2c21303dd2de620989cc94a32d2c2c28589174a294410782a303dd29465288b7916961aec30886190c361b24304831d23fe49ac1ca8dd3268949ae5a582a3174947fe0bd816523fe49aa5d2c60914a2186c5d28252a43301dc03a89cc974b294430d860902f60952528cb4b174a2dec7f38a50974b01045bc8b4b0d76184430c86c90c122e9410a82a31f46486418e4ba58d921ad41bf82ed0c3618245d250218b0a161c26a83e89c8b15045674bf18c22186436486092689264e4c98b51250e1dbc5f8813317712fc68088bb896a32d2c2e18a518c12184472249938b8618245a586111c8a2d443b789930b0a4c7c5a585c30c12184434880d90436186c2c1929d17e20dbc1b5902114a20c148c68a9b0b8e2af294ec241178e1634604902988123292810cb931696170c30486110d221aec36386c90b06161435a836706de294419d953b00fe103c2018c2109da304c25d8aec93272d2c2e186090c221dbc34885830b0a2d1c4c98c130b4e2f4c1818bf89327160c4c9899101b2086c35d86c90d82161435a84032052408494e9092a63f267c2e389aaa5332c2c2e38b14a0cb419483a528da6860d8a5a8c5830b0a2d445ad85c716bd4a1e35d86c90b0a162418f886f240949d629d8b40a4d7186c304825505460e52925c61b0c12095415182a51f452b4629e854115a12d662c4858724952d2e5a58b59130e1db2934c6e924ad0b46157836d05a1497e30486b502f605f43a14b59aa7216145ac524b8ffe4002918c585184e2d6691885d10b8a) (ReplayFast.packedGroup 6 0x2004958803707fa186c3048b6304ae030c40581b50bca2e7a42cc21f1eb1200630c85830b0e440c1e64263800e40a400380ad0c221864131847e8fc71e54991439f824a0e7a218c5830b0a10c23ddc3f1100110c63468fe2880b306c25d8b8c87a74e9465243378b06161c1e6429d8c5a1b5c7d942638b06256212fc95f04be12dc25c8b8884bf302c25e8b8a83bb04cc7fd40878d761b1c006c05100aa13b2003c00716fa0034043900102c22eaa043c00716fa003460186190c121ad45d5817502ee117404341b9881e2dda07cc0e525a502ce34485e0810f1d0c1384011809e293a006c00716fa05e45d54007800e02cc5f080f9040e080c5eb85d31785001e0dc8bff01662f840958007170e03740088b67010e03fc3d2800d0f7e03140ee8bd7179a4a1c50f408781662f8416682cb178609345f54011800e2e1c06e804903722ffc0598be1025603e401b8b610c22160c30480c3001a03fc16382cd05962f0c2e98f631fce2f5c5e69205180e305c34a898705ee19ac77d8a87053a2a24218826304be2162006c0dd00922ffc0598be1025600dc2c285870f3e1e943d58f6507d6305c1f78bfd07d212c408882f505ee26745e6400783722ffc0598be1025600dc19b84050f4a00340038b6f008e1e0c3dd801117860b34960401183722ffc0068037066e02cc5f0812b000e2dbc02387830f2210143d2805101f21b242c485870d6a010400882c705da03fc06d80df00662e640438b6707a64c8a008c0b301f2174c5eb804717c204ac01b85831ec63f9c5e68c1d180d001e0dc8bff001a10143d2833700a202cc5f0812b006e160c3f18bd7000e2f0c0208bb51732037c07f82c705963d8c7f38beb179a301c12681b516ce1e443d04007880a1e940dc8bff001a0cdc0598be1025600dc16680ff000e004481647e380a202cc5f0812b01f2174c5e182cd25aa03fc5cc80db176a01b49ab9209023100360598be1025602e406280bf01862f5c5b78b67175600340428bcd04ea02da202c1b917fe1efc20280c5017e07745eb8b6f179a1f8610785e584ea3e8a202c1b917fe0cdc0598be1025600dc30886091eca0134025804717fa2f345b785e500fa10142038fa31802301c13a870917ae1a543358b0c8bcb00dc0dc8bff066e02cc5f0812b1eca011c5b7804d17fa408423b8c010ae6301219bc3eb07f60fbc3f08c00837302cc07c86c90d6a06e41bf82ec83732eac0598be10256035c0dc800d179a287c94381d78266067a0dcc1d71732037c0598be1025606e407f87a50f2a2f5c19b87a116cd0cde5eb80b317c205ec1cd8bea8373075c5cc80b317c206e409580f9006e1aec36386c90d82160c35a82cd05962f0c5f580410ba63f9c8408f63049a2f5c6038bcd16ce03040258bc10f261e1c90a8b8517fa11a484841d7816603e436486b514ae075c17787e3165d075e5d58a57016603e430d86090ba6059412b41b98b0616140fb820b040e301c5eb868d08221792059cbab03722f5c19b81d701661e4430c86c70c121ad40b2816302ce2d9c22e8c030e86030404c808116de11b4297827094af058c5d547e382ca2eaa3e2c27921a90cde059879117320cdc5b387a103722f5a3d0c0c117810cde5cc8bab066e2e0c06f80b30f4203fc16382cf131a2f0a19bc13f03ae034c01e80b30f7604b40928c01170e103c7a4902b179a085c19b8bc283af075c5d547c3886e027a0ebc0b30f76075c5e681dd0f22186430487c316ce058c92f817d1806115480082708f87025c5e0809f17322d2c0b38c028f73020404c43d3969605cc601433782f64afc5f541dd97fe03140618bd716ce2eac0bd824317d64afc5e140b38166075e94b830317e902ce5e680b3170e049419b8037009607743c181d707a62d9c0608bd72a2e2eaa1e9c03d179a02cc5c38125066e00dc02581dd0f0603e436386c903722f5c05e8bab16de013c0428163256d07765c383eb03ba2dac5ee8c0683bb160c2c287b8816702cc1e98bd68167184430d829103ba0a240598bab026a067a0eec1dd0172030405e8b6722ae2dba0eecbcd03f62fd40eb8bcd009600dc2c185850f861e0c1f581dc8f87186c0968c01258a0e3c863833e8f730b8460b43d3826a50040ebc3d303ad1eb6061878287a70c145fa433783f607fc5eb8a57180d07765c282e1180d075e17a8bcd00961f143d680370d761b2436085850d6a2e1c09280dd022212c40dc8bd703f61ee40eb807701720cdc849878316de2ff413083d303b91ee609280dd022212c435d86c90d82161435a807b0286424c600920717f90cde35d86c90d82161435a8077017203348498bd30f05075e0cf8baa837347ec5d541b5809607fc3c1400d801a09740da82f517922fd400d802117e20e3a0dac1b514ae301c38489cf180106d60dc8bc3034607f45a8833715f606d20dcc00d04ba07f4025821504862dec5b382c7066e1f8c604803501aa0aa4345868f17fe305c0618f64801b00340919011175500363dc81b914be07f40258bcb04862d9c01a87830ef21e443e181d7001a02625e5c04b17864ae40d190c2837306e417a82f7213a2e1a52fc5830b0a0fac6048a5f17962e1c6038c1717bb0fcc5fe846708d230140cc8b6e97a72ffc1f78bfc83730c9c2e981b905ee2e1c5be8bc3059a04ac957804b0f7230248228bcb8b06)))) (q (q (ReplayFast.packedGroup 6 0x17ac5c18b0d13162d844cb87492a221bc48d789768e9323c40db806b00de099415480410e923e5c48f474984ca2e0c478889f1dfe4b5c3a488ee96c3189c3298ff91f1e3ec24a4c26512a523c62d0826513422e0c14b8b61170216844d3806d00de50a44a4892106e623c41a383311c3d2e0613281b700d601bc1544b6184ca1d143b64b5182923c42597c03f00820b241658cce8fd700fc0208def059e3352132cb830b422cbc5a8863504ca374c115891484cb2cbca14893d11be0a445c18b2f127a194c157938506d24b5c482833124061fac37886ef0f9a25dc4cb8265039e47d25a8c9a7285218e41488dd3127a08ac4788a5112412cbe2d08385134e18e41b38b830b4200f402086e712922484115837304aa23c4a8882910662408a4a4c6e706ce2e0c2d09203055e0dfc4784749836e01ac037838116c116863a486690b422cbc4a449c58082010ca2c49498b42106c3a485a11292192c5a88367128222544278629138a191401e804308b2121ca524b518c8a18a401e804100860944a17829108ba116429c8487267a56424e2c5a112921d2432581b7008622bc5a888c52256233c45586e713892d460db85a112921d247d388ce92931b3c36b8b5112912cbe0db806b007a0104037864504560aa412a492786d62dea2d0c7490c962e0431480410086228c44f884f0ef6249c24490ad165e19b436785a0970306dc80788b896c30aa4a14474992a600fc0208b85029241745c28043225618e45c08631036e2e1c3a488af1236194c36b90f90dce247a3a4cb810c620dfc021912b036e374c5b082230e9223125c3c36b12292e165c0863117062e147fa8639170e0d9c6e9822b06de23725c3cb851706194c5c0863121f21b9c5ba891e970b1b6446f4b83836e22e25c0c95329fa249a5bec37f12792dee112874896eb18e48254b6f83aa43ea5b6c85d1efa56425b3cf1b1dca4ffa5b0c03f008250a41748291064e41925a8c041008618f42d14b4b8c9619ba45bc553116e1f021cfc049073d2cbe36b90ac92bb18cc2cf41b792ae25740db80410086416c4a98a050b861744a2f894893db1b9c9dd45458c8200f4021841f0a8a11724aec9ed12b92bee02490b8913b475415e8fc703d61c0c44e4a898d4a2172543c6330b45297e3c090b4933b18a4396498f8c6242fa4a7c197032633ca4a1cc81032a319249ec99d27911cbe158836b0da21cba486cd5b059e3632482c90d11de0ca4482490d865a0cc446d490982be51f247fcd2b0eb234c247dcd2b221e33aa1a7c34f0a25222e6b28dd8836f259444581b70036006447d856902bd23ee4ab806d00360064a13815f023223fc3d388fb09ea24f247fc06d00e2142a47dd42711f601b400d81190f4e568c49e47a78dfa47e20dbc88b036e245403680710a16199403587a7127a3f5c4a1814f033e34d23d3c87711f6255c27a806d00de0d141968e5c836f222c0db43bd9236293c49041f991fe293c48441b792ae01b400d806f036e0e343ac88fb068a0464196806d00d6067c69441b7922a255c332825d00de01c40db88fb03f2263c3b58a4f12a625242f586d3241a253c113900c83f30c9c19888df056a0ef20dbc95700da00fc020806f05ea1bb419682b1068a37ac6698d3b121a25741b595e30da21e1409687d910fa017417c87a703f206da486c95700de01c43b58a4f12a625242f585d11ca116862e185a11291222e1bc8965121a222a4c7d05b0ee9243682d898f0ee90eee4d4890d0776022415b892294af1c140a482b50d65293e36e94a2943f0e0c4ce49ed870a263a4e2c2af06da563a4cec149056a54ea4c7c2270c86374a4c6c05300a21b2c35e8324851f014c02786210c2a0a3a1cec39d209a4762200c4012bb1132684b84c925a9257e05f932090170b0407b47e182821f82400cf0504e11f8605c819e8f8b04e40cf4431882210c21e9c209041608141e98bd48167160c2c280b28f7b160c2c481f7040207345e245e5a3be4c22202c3f31ec90f4e30d8609177a49ac4c640cb81961f1219bc04d00962f3a131c4051819021660f8b911821016e347877480231ce43ba400780220f4c003401184c6001c2c1858716da4c4c8148bb70bca2e7410280390b0a16245d783fd12be4e545d8805b1742200406280110f7a4d9c5c0808504224882042cb9f13da0b1c7b4401180222e543c9880b0b06161c95883cd16c610b4041939880b74e545d88baf0b06161c02d80c316c64ac42ba8bb280b717945ce87e1173e068c065895f272a2ec40088bb7175e0ff41028039009e010c2c4858700b62d8c042803301ca2e0409489c505ea0bdc5d1813b2801016e5cf804b172a2edc5d783fd173a081401c85830b0e020c02d87830f224c741e6405b972a020c5cf9395176204a45c08337085a3da4163805a92bf2edc5d783fd16ea257c5b180c3131e2674095812d17463b7c5d8499d8bca2e743f08b9f00962edc10280390b06161c3c18791133a2e549959308933b032c3e28ba6931f257c2f291fe92bf161c2c183cd175e114c405d395176615d45d8480197462edc38488008bcb2edc2f28ba3041640a45d783fd0b06161c9ca8bb1025e1c24400824316c60f344ac80c3085a2eb40268efa90031844304898f0d2a2c322f2cbb720522ebc2c18587042e263495482c705b22dd49ca8bb1025a) (ReplayFast.packedGroup 6 0x7606e80fe800b10d4004879301360014007801c91b74b3c3cb45978292165a46bc30921a117d63bd8eff055e488c2fa834c91a71bc421748cf864a0c7407893e08f1b013c02a847d0f1a15b4212847f0cb2255402a804f08fa1e342b69123009e01544b4847d0f1a15b4212847f0c8e233c469854f2006228c44f877b11ae213c0128069078e24ac244862b0cda170c2e28961216e253246bd0ad224624aa469c78d00aa013c23e856d084a11fc32f8950919f0154027847d0a9e25a4467869d10ba22943be88d3125612242a0857a91a71b3c8908960919f0154027847d0f1a448c2b6478d8f1a3c144a3478da9ae1e3429d892a8f1b535c4b4804f00aa11f42a788cf0f1a10644628918919f013c02a88b9119e16fc7c548cf80ca018c0cf88cb8ede376a463cd21032632aa462c14f234e40223c6c911029e546c8d391630f1923061be8806917b251c29e89608b7f019402a805100d21ac435b85be9173181c306847e91671ac435b84ec91570194031819e910315d46e4415b803208d40ad4455892618dc32c841b08aa0ee40038fac861f0c3c36641a38346132223cc47908ea188a177c14905dd21fe8f5819e90df0524182833e8fdf05247b447eb81923cba271c135259e1e7408c811f09c63cea3c6c6a50d5a22043a547798bb641423a4c01926091cde10b82dd24fa270a312c03501761de22f5c46125111686ab4856c8a8b0c6c8cd831e8777156c78487d4869f1b4457a42f38da21b6451a428d87ea0ff474c4233806e00d461641f98dd613d493141b7871a21fa052c489216a15447e4883d2b5902560a48b5480e3191411680a504a901be0b38165026603b408c81dd2516022c99b8f0502bd01b611980b5012901ae1bb8f108087190c1288257034e0732020c31f10de0c8201ec01900a2410a00ec03b086a0fd4872401996fa006200dc62108b100660fc801b0032268c00e89ad0c5206dc46b807124222254427828d294a170c0fc89a3003a06dc46b829700d601bc1548041008612243b889391c5627144c84019836e01b44678019052e00f2036c071007a006400e81b7052e0cc4469836f069e484201fc37904a100f600c8291003600f40208251007e01c400d801d13421b640db88cb007a01048d2937d0c4a18c429c82551f2a24ca01fc379123900660db801900d602dc00d806f055201c4036803f0082067c65d8d7f18e63cdc6ac8199059a33941798d7a80e307e447a8663077600640db806b016e006c47688ab052e01bc154806d00e2067c6c58f370eb215542ac88e711ca0c64a82849a877706dc455806b003623b414b806f055201b40cf8d7e8037237c00d81f912c9006e037806d068e0eec4ab836f0662006c1ded075069f527c44c401b8082010c1de895d06620dbc1a781b7118a01b4035801b003202dc0cf8d8f07421d643fc940f1dfe046496b838912350d3e80b806d00e214241a7896c877b0cc433481b700da01ac01e8019008602dc0cf8d911b3a30e463a8689103e364a1ddc01d134e0cc40db88d316ea24841b494ae869f13d472e401d877601bc00e893d00da0d1c1a7803f008241cc59787ea8777007449e88de869f00741dd81b700d600f4020806f0ed60aa4128401d87060df42a28737003a0ef42a4834e877b01c4527806f0bce01b41a38723077a247c46e8a9b066222e21a7c01d0a960df400d801902be1cdc1dd85eb0dfe0d9c80b8eb30b42153c1a7401d8e6e007403781b70a8a07bc2f5837d06ce24543a4878d202e0eea3c6c3bb0dfe01bc036834700361e3439d86b928691e361dd86ff0036006430386410ec216842a7815f069d1d2600e806f036e07bc1dd86ff00da0d1c00d955102360c8435c86430e751cde2a285eb0e6e1ce43a48f05077601bc0368347003a06dc0f7806b0ed60aa437f803d0036010408d831b06421d6436594750a5d1d26035873906fa01b400d8019033e24222a2c37d077606dc036806b0036006432e87490ed61ce405b819f12120eec03580710a8a15a4212849b09011d261dd9017077617ac37f837d06ce53d43a483bb220a153c00d801902be1e341a785a08f1b0eec527803d008601c432093cf083643b423384588e9301b4035819f00de0d1c48f874911b90d3e03680710a1201ac0cf806f00da0d1c3c688ef12ee25fc49a82af029e127c29d834e8f1b1e343f7892d029e13d46a847ef844a10643f786ad1dc11fbe9d087ef115f106429d90088b43293c0db88c5119e22ac45788bd118222cc2bf86d3055e16823c6c8e70e930cc46ce45eb86fa0eec52781b7003a01bc03881ed0e921beca1c85eb071e214a3a4c37d00de01b41a383670776293c39180710bce1d2431a876b0cae1a4c1488905118e1e341de891f11ba23e454d85c7181d1e36482878d270a236a463c071149e01bc2f381b7118a233c46388b98b8e399a3c6d24320d11d260db837d122a22e44ab88df2952254a2d0c6eb0f190eee0fc83bb036e235c47b806b007a01040378643070a50a4a178291055219ec7a6893d124626a452888f4877707e4036806f13520eec47a834706621fac9a343bb83f2287c1dd42658c6a195c34941f992921d240db806b00de099415488f11706168402093dd03f23e5c1de41f997061d249ee88f1149e16840ec94a903f2287c474474980de099403888f1149e)) (q (ReplayFast.packedGroup 6 0xbc2790c12d024a33ba202c04d08093c7e0668f109e2b0e6c6d04eab81a6126a1d5c3ab00652fbe31b8bee9d4f12ec4b845038282140a226c3f5207d0ea61fa83a9089938763ac876e9c17182430c84589c070c4c08c4dff9b32361c6d6c39b1b4d0c3e7b48149061d366e0a482d70d9931c6025804718e135de6bb8d9b041207ec7054d9b9aee37fc0ff8e1c9aef07f410582071c0535ae70681fb1c3d33860ff820b1ad5268e6bb81fd1b350c16182957c83a736640fe8d74836b13944d1401783a6005c0da4bb1857a2ec2636c4f512ed316e2a98f151839253e32f872106ba2df435f9476861f132c187494398b6253c4a14c5b98da33840cc8d3098af36b404c4c5382561e22219cc571d4e316c2198c529d4f10d421b8eaa9d43323469c819319f5315e7508c5708723b1262ccc59086a3a9a002c3f500093c76331856b097d3c46204849a9dd3053c7e48f1b22723ba2462c41911893c36315884f103210eca59866c9e0705242c28703247d1d2609f80d70e913bde11385830c7e188a38bc661215d0d0638b8489083219c44318fa12b8e0d02771c76b2b693b86096812f1979166601380b6881b00dc9594277834a09dc029840d0b32566421092ec9dbf40240a7945491a70abc1b486d911a53a6641d92b49ca30524893487586d221d20f8c1ad03e138ae304873a9bfb0144029831a8427014c109807e9647156c2ac855516450b3e16792cc9327183c30389929bf31bcc17c4df3850211943114725883214ec28a45f38be61a7c39285108f83301441a87c09bdf1b9c95a4deb8ab61f526f1c5051a21376636895e89ba7487c8ec4d919a4647b4732488f8806424a1a6c2af06d20d32215c429085521c62bd888f0e5916a60b38d8a855b0ab438b849f021e21c43ec91c689671bac42a883b233a16a4259870a9af70f8c1db4d698da620e441d85910e1a06cc19382ea934b24ec24489a48ce718ac24486729acb01ec8994d5f91721a5a6adc62b091256526acc631249242d2694c55521492c862ab85531641334e36d8afe999f08a499c4cbb875e0f2a655c2272bb5329610d821704a131d631a86570ed61a42632cc0905d60ae40f64c5581ba4b0a5e0c0bb178130e601a80c11ec930b60619308983f3b9c4264c1d8dce154c3a34c1786c63b2436482c5179917d61b685f498231524890497f894a3c0c2b2801912fd17de2fd85f72ad91136971843508992f5e0ac8bd6981f30142a990f48e9b154c602874b0e9a20d48c14c09856a0baa603c21505d530166028553114a473c8018ae9160e1d2c3a693d50ca63f1c4f14c058aa622948c74c0386fa1532545cb33140e3f1c5454c01a10a031ca734bff883238bc29f927697f34e84350894097a70dac5fc45db841a51920f1c1e30bb6543243ac3a3209a21d233ac4110935139e381865f28ee47d41f391af03d2084c00c86c316c2109c884848508220334046808f0cea18f498d4019a35e47d410981e907ce1c0c32f947717a6139c9178117026e293c00c848497fb0dcc9e1822b056e464431f81cb283516ce2d98f2c97f318a43968bf7a956226227cc71709f12fd6055942f22052fc66fe8df30b4e378a5f5c64f20cd2fa66198c59097631525f3d12f1e9a0b1452747c98f924d7a5f2c0e927f92f862cc8d688f7f4afc16787bf0f4a007200cc019204d2d6600c8b588a630064298442b803210aa5efc01920812f7600c8f0c97af00649f44bd5803244922eac0190ba92f4e00c9174979f00645f24bcd80323efa5e5c0191e392d4e00c8b5297930064a264bc380324f425dec0192a412ed600c955e97630064a444baf803249e25d6c01929a92eae00c93fa97470064a1844ad803212b25cfc01920552e7600c9012973300649a44b9580324a3a5c8c01926952e2e00c9014971300647f647ff80321ffa5c3c0191e412e1600c9226970700647ce4b818032499a5bec01922f1187600c861c96eb00648c34b61803242325aac0191f352cbe00c908e953700647cc4869803221a2528c0191dc5293e00c8fb6884300642104a1f80323e4a2f8c0190be127b600c8f48938b006479e4033803200ca03fc01900fd26b600c8639244d26a632b948a934f1c74aa446c580321b1416282c304563efa4d1c6c70d7a1b0c35b957e93433e444a049978cca19740f7487f827e21fa3ddc04d0f75055e15b9184807300e40ab49918aa64da24c5c5532839245637695aa9223187c48a415b8c4e2442048c09102b5029629d80a492bf011c4af42d18db20b424bac58912e925fe2b28f3092ef157c8a348e98dba23a24b6c6d313d90076092801c92cb037c961495d87da4c524abc2b7012901b6213806c80d70524035489d870e22723d3c5670f4d09963b5826492a7129cac649498ad237e2160c2c1291924f60a494b892730524898493582924462499c149245124b60a4924085d7052417542f182920bc2176c14905d91b8e0a486e29247159c8be49218292357a48fc14921ad24760a49404923718cc78f49158c1e437a488c6491ff1242632c934081c71c5c07149058e0249ca47cc1491ded23d60a48f3291e30abcaee48ef8db24df2476c63326ed23a6a9191a88dc31b4c91944838dc2120a473c6d32781239637391f691bf1b4c7cf400182520002049c619012523760a4925c81370064209821d2069) (q (ReplayFast.packedGroup 6 0x1d32079c53d15e50046079898701e618643048011000e0ee428b86690f16160c2c286690ee230645699538802303cc4c38367002203cc12090150cd2103c22195050862121c00383b90b06161435a8291202e40cc47b864b184e2f1c5a2907318f21b4429e8b3681e70e140794233883a116a079c0f3260e19a43b88011139e36e2079c011139e352433480f3099a15ac2b28771046609e481f81898a9a412a079cd49002219a481187710eae03cc12491ee81e719a46a490230ee21bf438e87570e6600444e78f8f21060c642408f87048e2f942a6835501e60622811c011139e405c119827908fa13548474f8f82921dc43ab871d1f1d2b4e2448ad2883b1074a254fcb894a54ca7a5cddb1b9a15c46ef4e2b8c523f2a6a4c6690022103c221841b1a9238ac285426f84de09ec3114e2baa5644ea6a4c6690022103c22190152592050489d8bbb1e5131e6314933d133908ce1bc839482df065c63c401182de00441194c2d8a2e1532119c23302de2dde0bf8bb8846705bc0bf823284b7327c68881931a9108ce0b7817320ba05bc0c2825b08262ddc33493712882050c09b8c2d1b9a12241194c2d8cd2096c209937100f217a4380813728824bbc96d920f1f5e197c31e8c2d08da13c436190231e9530b612d902926e12f861bf8f62846733841198dcd1b16332c6ce8c431a6a33dc616820700921e4c22687a31b7e4b545f0425ba13641740b7840f0a1604dc12d81731c55426e82e816f02fe426a82ec16f002319a40084e2ba17e11b47c84d2788365172400ce2b134230921abc0c705063eba0b7d13d070a05bc69388011bb505be89e866906ae05bca2080ab205b18f47f7435782de349c84d416f8cd2103c916816f1aca142a0b7c40f16ee40b4693816f202e2eec6dc835720ba0e52696cbc9063d349e33483850ee933b66938d2d0cd633b24d0cb5904e11b1636486c4800b030c00249058c962682467c6cb119d006600c89048f87030c3e150d1a27e434279bd0b31e6d3b0e1078ec2a1c3030404f50df86d643ca088c12502213c762118f1c85b7196416d4b5582664042298c9230a61265e106899692a7108c4a9435986b22d5285cc1cb27c92e2e31f8b8a873b0da41ce4bad8c8a2eb25cec62117393e3e23e8f87090201545cc4e2b8d6a38aa7c3c47d20c633fe30c861109011cce3998774992333fc64881991cbd179606185e49b5b2c845a04cad9a46355c0c98cac9acf36b46cc4ad395a642e20d1cd311b3233246b381a31ae934ce7c38f8f169534b66ee8d870cd63722693cd271a6619ac696429f85420a7c03f50d782b215b2868d23903ea0ae417541ad80aa4ba41f181aca18734bc67881951bad42fe69a8cf7032a377a85cd2c715ad425e06789ea9ccf0e6c73350918382168a847ccf71bbe0664642508d9be6023a845c0c1018638ca839c629267a2502837c2cb0819419e5c882f088031004976847ea0cb1d747cd505d9e524e547aa505b8a8214ec4fa50518a524fba826d393095d412e1388dda867b01d419e5045875e12ba821c4570c82438c22d841d07954106092812b1a0540fe20d935ea06b191412b502d81560622815c645045209526a1c6072b7932ae655923904a9342617b8e529933350c64c81931a11355649b853b1305231e4638d549e933d246c55029826e3e42813c29704cd408e13f808ea0430c640498480a02b19a43ba4d598a7a356200dc60f0035404e28f854c83e33cb40f882eea01f182430c845c81ef1b2436380f6a01b08a42f8500997220bb267accf51bba0654699411d81ca04727fcc36b14353fd654f8a35287e29e250cc48914313fb66c28da50736365a761c27305510fce1f98ec29fc7031c47d4997834a265a7aac41b1ea90b8e17182549f7f083c0f84fb78c12186c12c4fb39ec60c82125c23d0496188a7d3c6090c36095a7d1c60d22953a5e303956095a717442e48ad29ae34bd4979815e997f19941444cbd949e11fa4dfc489137d32e612792de949b1834a3a4a4b8cd229342e88a4a87e70fe41f98e96969b52b4338490d921a32e465e82c9197d2d165a694091689330e6b88cc29e331b644a04ded80523c62617c037007600d4617405980b236ac6f64ce199c232c40938cbc9f3f09e499f9287071d002621c80089f3b00aca104f9b86b21b32676c19519d9022e0af8093011612026fdc41b08fd0a361f7828c840b0814101820b1bf53c66016815e943f3c6463d40f781ee287a7ccd427018d3e56127823f0376293c3114c678092319a6b8cd711b2634b40d18d60835b06b40194f159b023c546c949d38cc6120423e842307d10bfe17f833e801f029c03f40098012274c01d87870f2610e4978800f21c9274e3c989d29cc34d3c0194ded8b121b326aec15500651896312879b0161319e025804718cd08166f682051cc1243648682cb059a3572673c0c903ad3386095812519cd268e67089a298af3214621808118ad3e4e05c8c29009e01fa7a3cf4726a60e3a61fc21504360ba2614cc3f018602fc6144c3f987e02ec63d4f919a6a3e2e642819319ed3c6667681991b9133966398ce50332361a485c8d512163c644d74c579886332c62b8cf69ecb340c69f819319253d266d4839b1b393cf62f4914f00fd3cc60298f309e6f21dc8a0411181ba0442799c08118ad3cc65c88033034a) (ReplayFast.packedGroup 6 0xa121d5cee11d4901c6526864500e240ac1d5845889cb11f467f84e49d4b36540958cc487fb0fd41fe8ea49d3f0fdc1ff8e9e89cf16142735209878a117a8fbc98723ed481e1148b6093ef17242e889f6a40b15cc6d051f9865a283a8fbc22b0c863a5c7d1862294a7294c58651f586520cc453c51ef867e397a8efc6e706620abc92c921ca3ab019c03283471bf9297e2a8848914bd46961bd91a4969b12245a6857aa38f0ca4a1545a38c761b7498685a2a367013c02a83f2a3532c341988a1293db0c9418f92a713d94696a959293149d45a62e4832d281a1a848b44d679ad2224a522cd6714220cb45224d678662359a761caf503b229ca6b3ca4506522a1220ec58108390876761821d287108be1178d66a33b44ec5c3519b856a0bba5a4cb451691409e1129026a0d71b443854d13826a41aa3ecc6d1153d12d636884b48f0b2c4c0ec8a7a8bdf070499444b5856212d414a44b98dae2a6225ac5ef0f0a12d43ec8914896f12e425b8d12a3230ca49c7518f9cf6341c25c8e80877f195438185d9077e100c99851878cb60a8c9f1518586f647728c1c37b1ea518969ec83292439011e0238624a2fb450cae450e9a1d234aa8bccdfd1a5936166c2856f1b0d45d632191eea2c73c84662515783fa081c702514b817632120d3c1a71241451e0a48e452afd382e00383b91c1544fe6b2922aa0a303d482851399f4e366c1285133aba62c4a19ed3611aca0cf424d5107a1c62b02879ca9f09ea2a52079c0f3161d28ae51584f51469351649c8f9d2011326e6a28d0b0326326a77bcca504a20b741a34d57a1e637524e3cef7044e271a66fc5df0bba01fa62ec409222d1e863d08d568d0f1194343867d01391e8671f8c5d19be3a04732896523be1e82816c3cb205a441a898c60d0c2a1a526a3c0d71e5d327664e8d470326343a88ad11512c1449e31a8740a24b3a2c2ba8e90a2330ad417651158a8224aa887c26f072925664ac87709d630fe41f68eb0a1f303643468674a1eb183c30b8694a1e7377c2b98dcca1d3065467550e584862432871c4f5159537166e28d9ea01b1c7c212900d1f7143662e8891ea12318fc84850c5879e0f3403e92d0a137201c81e80429d6f3b3469084bb1d6d3d6624b84991eb1412e6c28d810aea360a819c0772bc1408e36c8a389c8b052491f49e39c8a2c5a4edc9e309ea276a7efc40908060eda6b3c1e70511296e10895da91971b448d948818c1e0a22437c6d30e190f6e6a4827083f307e435a86090e8621bc00383b917de07e435a86090e860f6c13888ca90df1dc45dc43db96b207e67ef8a5b03f20f6c7ef86350e823fac728871b0d6e1ac4591856d0ae2374433c868f0d12361c6ee8db51ace08241ff886f067e47ac6799337011e250c6408151017a0b541cf8cc88ae315c44404fdf97aa0f6a6ebd0331b49296e2b6877314b50f6e0fc83db0c862562582c39b1b0525663b9874087b707e4403871b0c6a3fac3a0814907b615b45918dd71b6a15c41ca868f0cf24e9c1138df32aaa482a1f1cfdf15d90f6e1f18aed07c607e47f586b7160a18d4403871b0ab23f7c6e883db0a56196424994e717de40c4054895908fe24441408db09fbf13d458a43e383f2201c38d83e3083e196424994e717de40c4054895908fe24441408ae59b6636c42ba8dae87c707e42ad83e31b6a554c1ca43e383f21c6c40386351fd61adc582855b07b61d0429586590c461964582852b209608a46d987ff0aea36bc3478fde87b7368c6e88db10a560e5432c826f1ffe08bcaa68d830ffe0e6c1db8d9508ce0f8c1ed82e10d2907e60fc8bd520461dc40fc871f15ca376c6d4836b0a82426c5484ae58ee21c7c572909b9e52373e1ca8db895cb1dc46e08a5b08ce359457290db15d52b9697e8ae49b8337046ed4a5b94b6376a6e3c76f1f2122066e78dd70ae6371a2b8c571110141761b58a90a0b70e547f1502383f22f54811504b872a089c5905029845200ca811c1f90e3e10949d383950ede36e27efd54d08ce0eda6e2cd8f073635fa6e0cdd50aea3732440c8811ba12c8638f8fde94b7296c6ef45718ade15c46e24455a27643121a9cb23204507e60fc856d1646375a0fcc1f91b520d4c3b841f983f2115452d8ddf04e2435c055818c88ab09c422a836f0ee214f40fc8b21145936b62308dc096433f3c33d8bac88ab11543f387710ada377a22ac1f908aa09c20fcc1f911951f9e5908dad166907e63f38aa103f240a2819cda30aea36826d6c5511b5907e63f38aeb0ede07e452dc56f1ba907e63b78b170de21d2c450883b14b60d4c5898271161e07e45ca8b0094b70da452d84f50ada3b3a814c76f1b511f9e465853d152e14f457c853d15c20dac2ab87e7028e06340558270a04715b476a4d258cf234927dcc6391f713e3e30686150d2d307e1968c1e9dcf3b9ca884f878e0243a2730caf50a762b2a6a4c007077202ac8074ca99a3e32a46a94d258d0a188a68acd151a4a169c67c4d2f9bda3e740768e60984f09ac697819718fd275682d89d50a7a2762207c413081e1a521f9c65909090a3614683f298331b5451b4be58a922d625e3c04f00aa11f259bca4f090123de6b88f908e670a94153807e8be729cc578889d13b9145e39685f30e55107638a86ef21b2400a1aac4410d2d0b6e31b951284930f8416d4247913e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe522c2d0e91b6905be6da816f1a55160e6fe8d2c88bb0da48ef444d8a76297a10ec075043910fe1b491c684db45f423e403b8e3e00ea0d5c26d035510c61bd915687b71a348ce43d38c9a3dca1a0c6390d890cde35e88ce845f198411742d987ee3ac2167c6d118310ab621f8c5c84c714fc7c4885d0d3a106435288730a21097e8248f9e840318ac1a0405980b245da0d6d293129d03de01b844c810f1be415640858e42305a02cc5f90bed00ee2a38b8a800f1afc0d64005800a01a4032850b000a098c01d80070772186430486b5010e01643a1925f02ca117480080850a76251a02cc005010e00ec1318007077223d445e900f02c64002002c987000a00ec5ac83da800b001402c826302821844304850b2022103a02ccff704bd00162c48263000a05dc0ba8b47007647fc95486c0800b00ec0028c23000e306c1fb8b7f05b20cdc07b8b69086a305402c868f17b20f4c060839f171a02cc13140f780760b6461182630c2218240b182cf0d2a028407b80b3826648aa002c03b1836098c00385830b0a1784334800502ee05840ba8b9b16d2020c0598c15086a030c97187991046169a059c03b08622dac36040058b8600ec60d80070b0618242c28b7f025a174c5b4805901664af460a8bd9086a001456287bd040211443ee8acc8ba7098c0bd80590b0a160c95e803b0d82486479782628b4f001c1fb848e8b1300ec00383b917de0b62167c263007605ec1678bec84c700ec2c2826300a601544e68bb3268a261c4cd85411a9224c22c3c4b10a0d098e01d8d490b0e098c01d85830b0a162419b853b0b4e2d64349426384c645545bc8bb684c7001c1dc803b0ba6098c5f78ba08ba716142c182630b0e162419b853b0b4e174c349caef0c37171c57845d38b0e2f942c445a797ca39822c4c03b1341161e01d8bb284c7098c01d8c2316b2261c1ed42638076001c1dc85830b0a17845f7803b04c602cc400426380762dc2043c087139a01540298051007616146118bd1181a098c2d3408580aa01444e68087127e021419bc5830b0a4a8214ecac5053a2b1a16cc5850b06178412fc03b1742308a02ccc2500770164455803a80b3261c01d806500d2142c01d825f05b2016212fc03b010e273402a805300a216146108b93253e3a9c6094059939a015402980510d761b1c2c290e70a0e097c9a289708077261c19b81790b0e016419b81810d921ad4363803b0d760cdc0b68c4b0b11161e2c3861b0c120cdc0c182568b0f060419bc5d30b0e1a4c0bf83368ba7174c30d860904ae1a4e0be85868ba705fc2c3c9870d261e0c2e98bb900b6382c2c345d38d261f242e98bb88f93261c30c803b0d8e54cc00383b90c1230b23c1c6c90d6a1b1c01d86bb02e2312c3498243030a186c4c3885f0a991a4e30d86090d26095c3c186938c3200ec36395330d262ee439c877505b61532349c6931f4e1a4c3c1c03b0d761b1c30d86c90d6a05c46258987244d1a4e5dc80b30076186436395330f91174e4c3805a80b3016c5dc403b80b205fc0be817900760cde8fd85d31f6d01664c382d9177100ee01d861b0c1201640c0825685b338745d34059830600ee02c803b1f4e02840b895d501ed016616c803b030a47fc8aa805885b33fdc01dc98705b200ec35d861b1c3a1dbc7e695350a990b6630886090d26182430885830b0a178434b8a5d00ea01e40cf8bb880772ddc5f18b9708ce302c0c2817f16c626240b98739000e00ec2c18e1d178a153421682d923fe2f846bb83370f061e445b24b978e72184430486950ee92d965b29309172d2f8e5bb873901661f245e2c6bb1c3a54d43b746938d2654e45d0c5830b0a4a9216cc2d923fd24be6aa853d0a8224ba47ac08700aa014449f911504c51b065f68be307362f62167c0070d92160c121817511ea2f141678b7e8b13382c2a645878b12161c2a687ff030d016600383b90d761b1c36085830d6a0dfc02c42d9800e0ee435d86c70d82160c35a821705b201625b1cba101822d8a3e4c0070772186430487c8a453138408f52279f9a1532605cc0b000d1f2639c8c2c8ccf199c3e4522380d2018c24d52218a0207e290fc63524c148767ad8c0906361c0ca8445a78b4e25c24e6c06900ce273290ad251101116c6ae485b1262243d281ccf8f2b913f7623a865908da027434b4785a0723f721aac63706aa188a0fac785154106ae30781ab03e93d1638f8f44a2af47743ac91e29ad7455c6b5520f88ee13b2902ce9704a23e8c7bf81cc9fbb3f742b651f98cb2188c2318696a3eb118c6924e138052007c013822d179934267098d091a21458e73e8e7b0aea39da404c69910121a5a605c3ed07ee302a892d1251d1d16c687a85b12b9145262c2871f084a45228a5c7050641418e23885c0a0af0944ac9825688ff3a5c7d1847ea0570a0423c4fe78dce493c387466b8cd63afa7b3cf23008534b63828d2c9da3452c621466b8cd63b4274dce9b1c5107d60fa81ec9e43183c82b47798cb246ec34b41f58ef207d2770c4eb1d3a1b2c30e4ad5a15e2b5275ec6cb09d93a9638285449ce30ffc1fb8e709b4f368c9028da69d3f3f9c65c4b7589d201545ba4e9d8d621adc2754cffa3ea47e451a44d389a6418a658c5731b0504a67909163025232c21fec3fd1d3e3af41fc8e9c95f7037457d43fd87f60ff2142c28b1ece) (ReplayFast.packedGroup 6 0x32340678c47061e1e4c5e0430f80963344714932523ce387c09587a300b902e61288e971f46271a025cefb1c3e2f6c07281331c5249ec84e8f5d02ea0c3c0bc8313188e38dc71e8e051ad604bc02580b89e3f02ec01a8f1e817300d409981d7245602e40648e33191a3c7e82a93269df703949968e28949328ec2b18a489de70584668444b88964c9a70cc163188d38560ca81611a7135761f78cdb88ee38b262bc0c708ca261a622c63917c1207e72c8c491caa207c6494b9d988a322470c881f1c2919f66148c5688bf15d476743f59cb60b2c66d41d39b9236f40e98d99199231041fa812b1df509be598837904de3f3c949822b10be070401880ab0cfa117c9b283ca935309ec32b82a88cfb3f3c13d83790456217c10a80d90cfa0aa2137c26f078b0b140a8912e84df02ac1bc822b24022e747bf885f1f9e085432287211aba3bcc897826f057a26a41e24d5d81560de41159201173a3dfc42f8fcf042a191439089a102a205541e280330cfa48221e2cb9d22760aa408480d501a2061c1e28d5c9e2356ec90f4ed98c6a297a761c65f1f5e188c7d295da9d631dac8cf4ea7945a34bc5394ea3a0fa36cc1ad8d708cef19dc1254e4599120bdc6354e1390e63dda4fcc20f13f1382e20194b69bc71b442ac84f50a8243ba5fbc36b17ee25022cec0e9138616726a7c8730241353632b9282887710b41dc930d0876105c64dc4851e3e11ea61ac37b0c8608ac0a482b7231a4f0cada903d06b206fc7694885a78a069490b8f3087070e0c90f42ef871a3b620c1c18305dd022e496808a90f7378c61a462586d21892260cac121c6140433485490a72155c5678acb15861bac2a8888512ee37440b38d4f0cc6154424f86eb0a7205e487e8cdb108220fc06f88251f4221ec260851107a2049420b84851a9a51740648f111d4525de2a8849f15961bac87187590ea6496c420883f104a20ec7d084c112ee366c289810b14d63d6c0a38c9b0fd636c2442c549158614e44428ac51e4605fc6ea4885910a498a444c37d0c0b1dcc79145579582155c6f986690c0a0df43a2877321c61404767856d1112152430787409be7181456086f11592382c29c8df29c1718d43788e510aae1d2c4508dfd9076366e5108eed1595181654886051b3537ce871911e9b3735546cd854908a218d45644d9b9aaa0e0c0a48ac10e8a3fac29c8ac3093e546a302ca911aaa1814ada4d55944211745654d2f8de61b641b78d490e5217b47c28d2f114d352644c8d2f8efe3c4a696c12101de32e21b6c55b06da2d9c2fa888d113e3bf25fcceff0ef62fe2632c36b044a3de478d95a08deb06340c580c7213a41f217ec2250dea075417e4c21a426110a500d03d23dd27fe15a90bc93f70ae461049f9a472319233dc67b0c45003e399863904560de49df82570432003a4fbc3311fcd26f64fb89bd13fe174450049f793f627dc4fc4d2b845a40a2692c7d91526429c5534bed97da42fa35dc6bb0ac2158c58e4afd8dae2bf2689c22b06f244bc0b8955a99eb0dbc7fc4ced82924f1a65cd09d24de0bb262ec6390f05312e1b78a0c931f40744c7814f152912fe52784bf006530b61b78a22984b261c232901e98470d04a434c21837e0baa60dc3e722123dec23e860d00e6023a60cca21182f2ff45624c1586ea24e2389c5b7114220ec196906128b61c4a462c56111892dd60198b7501ca0b02609c0a100d930367618a9698172a44565808914d52fbe36e870311d9206e40d843c967727d414b8b3a97db43548474be78456233a109c321028a084a002c0051e892f96002902a97c700147ee4be1800a384a5eec00523e90d5600283548f0b00143c24bd9800a526a5e8c00523f12b560028ad489a700142694bcd800a344a5e5c00522e92f16002900c9773001497f4bb7800a443a343c0050d0d2ece0028d9a974f00148a3424b800a092a5d0c0051a492c860028b20973700147dc4b97800a39125c9c0051a5d09be002826e971b00149804b8b800a42325bfc00519712de60028f948f8f00143e3430f800a0c3a0dac00503692dde0028f4696e300146f94277800a09da5b5c00517cd236e00288da89c7001427145eb800a17aa23cc00508f12da600295988f3b00143ce49a7800a269a52bc00514ad0276002809c96cb00145ee46b3800a1aca5b1c0051fc92d6600294ca899f00142674b47800a2f3259bc00517952cc60028fac94bf00147e94a5d800a538a503c005269d273600294fa934300147944989800a3ffa4c3c005274d253e0029030921300144844935800a24d2496c0051e9d23d600292dc85a7001416948dd800a4bea16ac00505a9233e002928890e7001479d4797800a1e5a42ec0052369200600288dc8fbb001449647c9800a47821acc00506b1023e002808e81d3001407445af800a16ba3dec0051e7d131e00284c68f0700147a64623800a188a366c0050d991c4608b8b748e13183c30b86908df3198c59b46c9800a1c743aa8f9a8d8f196c38846c58c562d2a360c02b006210a42f846bb967a157c59846b5800a1c74832469d9572453456545cf8dd20ccc2e7870c8d2718e4115808485c718e411382a305c637da330d1cf140d186670d90c88c233cc49e24609a78611522fcd40f19061c242fbd4151ba1174e1968b0c8b4f33d44a192ad19da50622c4c3132b3a)) (q (ReplayFast.packedGroup 6 0x19c0328345009e01444838c8f29210b5e2a6878c83072f1c4ad81830ede019403180690eb2067c2b5850912f608ce27a8db083072f1c11986350ed6060c1c882d723aa326c22842d78ed60194034850b05ae022647e808912310e463b5806500d2142c38d854f009e014403385bf131a0e441a283851fd60e1c176817902da23ea16bc06300aa0df416b85bf1fd60e441ae918112210e4602a80510d7e3af216bc56d0a923c3a0c1cbc704661dac2a7806500a60144033818306fa0b5c1a38387057a452c650438780d20154029802512d2238c47e8cff0dce1d2c36a915b114213d441d893f256a16fc2e191110b7a0f1c4a890b7219a253216bc37d0c6a01940338451056e14e42a482d7068a0bb41a5c16d27850b5e0a4806300aa0e1c2b687c912221274863814712d2303c4a34183978e08cc3b586350a9e009439c8ca3288a114429c854903060b5c1c8847b284a251c49f849f06950b5e02a8053009e0a8c33341838c6a11442a48539288a052403280690a161c6c2a7802500ce32bc0c082d70906060c1a288dd08f612741a5c969129a24ac4a88919128e1b4c20c88b70c9e10741a58c5a8307015402892371d7a060a16bc053004201444e182d722960b8c1c84caf8c6a11442a48393056a0bc4032806300aa014c027806700d2067c1ca8d710cce329e1218186994708cc03280690a161dac02a805300a2019c1a383931946452c3828ebc994708cc3b58bc719431e3464dc5490ad91ce63b5873884672f1c119877312aa1d64495848912fd263600f8025131a0032119c6410a9622a403480ab046511fe3158055009e2064427843d2b8a025c148847e9927051c607497f80ca018c0cf8dae8e731ce43c6463d80ca014c0288067207a3d4c1a3956a8c1b3ebc2b6447b80aa014c32a93728647013c02888fb1f2238744a1427f8cd2018c033825d052e0c8a117c4250a5e059ca9841ab9d2e3e8c2404189831248bc09b94c8831346bc9b884a90d863ebc380865f28ee05dc0398141031211ec23e860d149e079c047418989521b0c35b91af1f5e1c0432f947712fe18f494086890d021a343b081ab07e6293c11781890e7a1cec60183911b7106ae47a827f035518f636186b7235e3ebc32f94431aca106c31e84850c4609fc7614c8f865a32361948a34991315cc2ba8e38990f36146c14675893619d47054c6b9e16326a631d42d2255087610e82a898a705245c886cc988f02ac7aa4c39809e01545e3916f244530ae3228623045a481a407c0a12665056e9cf880f02b5307e2a890a897b73c2c2248d268307060c1754bc59ba244fc75d4b4d8c721c7c5f08bc4938f2d341b489c69783156c8f24b4d99ea2a8220fc3950e3e107c3228bb729b52a2631c82a32b3a069412949c799ea28da406c62b101920ce2ad8dde90630e1479146af8ab61aba406c64d052e2d32404c5550af51fb62a9883311462a2428847af8a7a053c2aa87ae8f8b14f43d7c7ed1e4e20d4af547ab8a9220c4890479f8192035424c865900ea01dc40483e71abd16a62ac8fd88b0f2cf422e8aac89ff156c60f44e7948a0cfc6ce41f183e2366226bc2b706ee2a32006c705001a2d92265cdaf0eb23732225c489077510160c5818f07db033c0cf432f9a7633f40c98c8e86031c6c31a8b46849b44b48e686fd10e5090670984d7228107c619f82ff060216120bbcfc709cd05ae076912c822332140888c9300c63cba088c05300a231ac722832f022205ac0f88c6282d732140328177192e0e6c8088002822305ac6438111049a090c64b81278736000a088c2c7004605ac643832f00a601447228c8903fa31ac09380551946015c61580350896318c08882cb0f5e325c1208003018230e420283ed195e4d6c650444b858e417a166c06300d2126c3c6416b80a20b341648c63192e05dc0b58f90865f01446358055194612ec2c38ca686470aa400141f1a00a0442070c2ed22321afc4fc90f703e1012e3f78186800703846c5800300963a8407ec0c90f89000e6c5804b01c23a8467d8d391c521fac70f81951c7e334407e8c4702f611dc0638e251c5a0a0c62a8e050f3e0bdc3d58003260638da07eccd11b16012c67d80e11a72065471f8ea1019203f40bf89eb1c7a38dc9ac87a508da1e549858e3281fb33446c5804b01c23a8467d87eb1c3e389462a879f0f4a1eac07e8d8b009633ec0708d39032a38fc75093031c6e000c66d40fd9b16012c0708ea119f634e471487eb1c3e065471f82f505ee3814141846d247238cc8458de71aba0c8a070cd8b009633ec0708e3f0332323470a8cd101ba38a43f58e1f25160a0c70282f7024e03f43cf87ab0ab20442070c5a91c7a362c1978e3301c2323498185751c6d03862d48e3d1b16012c67d816119a2058c623832f1c660494070844a865f362c0b18c4702ca38940b08cd101c2132c716804b19f60124236922d1a8e323471b8e1f01760fc425d8c5518a613fc3cf832f0f560442070c0e11b15132e6c585a901c2362c70c8e3d1b1611dc646816119a2362c0258cfb024a112c2338e32861f04f497e909d01ca3da47ae84cb172d03860258cfb01c203747798d3880bf017c406404b809633440998ce700ae323471481d7264a48ac06791e71c66311c70f812b061e34e40b38fab1c7a0c4c6b58f1f25de38da187cce703ae) (ReplayFast.packedGroup 6 0x1d1402780511156371a011c0890a72008c012806300cf038c022402591c6008c48c8025011214e4460908100ca0114915837d0042019c1a38109121901a63478dfe80c7018c48c402581120094031c1591179009648c8023828e007c022806300aa014c0278069004a060c13191d910ae229c7d881d10046126c20d865f0b821214372956e80471d1402a8023046611ec05f890b1f0e437c469896e84c7051c00f86af11e508ce11382a30cb63ab20e8c01f13360db44754183804a022429c801f0e8a0114032802300ce448478b83850c8622a435c8bbf12b20d1c31e868f0cf2010c9058ad502c63712071c73f288a11443429222804b0d240448539207a0dfc00f8745008a009403488ab222a22f432293cb083e0f2c6dc83110d122562044c06500c6067c044801f0e8a0154071851f02b236cc1c983951db6153c00f8045090e15ec41e85651dca060a071c08900ca018c03380691ae2038c033806300a2019402780691d461c8400f8745008a11ac2318ddb0c462e8416686410ee1038e00f8745008a014c306854f090e0eec5e088450c9e15ec7f9897d132224c2044c147009e014445594110112014400f8045090e01540e884e901c61bc42b18f090e95074600f855b09e6007c02284870aee20f47728719239e2602071c01f008a121c4b585610e32401a044c0450a8e14948d99222803f25a4071808903a2019403180550042007c0278051187225243ac815f033e23ea0e8c06500c6067c3b580550042007c027894902be0c8a071c089008a019403381d101c60dd4119868f068a305411593c302d2556a119c0e300aa0084012804f187225243a9856b095e24d2071c233008a1a240e8871d00ca018c1158bdd13ae067c071423380c60114034849b0223198c59840e380ce01941a2804f00a217e41c840bf80aa014c05f408992d202240228055009e405c4a48111092608cc2a685070c6a467c840893f00d2453c03385e7004a0f244a8805500a612346dd80e317e213d42c68afe84670114088849300aa013c4a48233011106161298185149908ce418854c8223405c044914f008a0194031806700d2126c227842d0892141c79e823302222652119c507008a018c034849b085a0154029848d2392044649f804f022201540288be9006a02ec991879312a2015402980511b76345424680e305b2172c9b34089808a018c02a804f00d2022480b894904da126c131897b0a0222f4119426380ca018c027805100ce01a4a78826284db01540278949202e0224022848709263c5c49b897b130624bc85a85510f01098e0cf88f681130114131893f0e46019449188bd0111098e39184b1009e01542838233129222f2119c05500a23ada05fc5d70b7902269158dda808b02fc022808912aa09fc11988d9009e019402a8053207e199c4d290111b9908ce02a804f04c640fc1318343008a02244aa828f05ae015402788b9178e4d7c2a784170faa228c427826d0c5608ca136c9370aae0e1413642338522192c02a80530ce22d2c2e1936f0466122449842338a9e1bbc119883115a50b5e1a180bf0e460b5a147c28f04c70d0c022808912aa192c13f806300ce0aa44618553078e22d4244853b0832098c3f688d5070a11fa1e3c06901563f3c458950711aa152c8214343808a02244aa834304fe01540279123116a10949af4343811202fc4aa878d0a72112a147c05500a6013c333426d8b7e1cf205fc089008a0194031819f017e008400f804f00a22f1c2b4815f1f21038e02a805300a23ae424684bb1a2902fe1a1826d078e0a3c1e380bf229e2f1c33185690ad625f40718971126202944cc40bf868602fc0299152878f0d0c13680bf229e014c4ca915311990d0e05f914f07160d0c4ca88cd03aa01940318053033e35e21a1c38b04fe02fc0e8914f1192019403380690bd223441a29098817f074448180bf071609fc45640bf83a2240c8a7806700d217a405f41d18dfe0e240e840bfa29e241c05f8900851f2f1c33185690ad6038c46188bf116a0294468426d851e264c4e640bf8b923a52044c089009e01542a7847c81130224022806500aa013c028806904da2f1c32c8ff32b92170c6af8417084a0d0c1e3914f0ad6404428490db00ca01a4284804f022201540288ac112f225ac4b886d122b237546e6887d19ee370c05f90610b9e00021e3cff300ca013c02889ab12762614368853f202238bc4468fc91f1614521a1c04f00aa19646af826d178e019c0348343106225a48a785e68687019402a805100d226bc2b590110a12436c4bd4089808a0222119c98300ca013c028892f20223e2c87f40899fe6013c02a95c9084a02244ad91cf12c224ac7c489468113013c02a826d0cb222e43a2806500a6019c034919f1062179c23d85c1068623f4358873b0e7a0df40bf8089191a36720c1d0030e961bc44b8404583061c8c022876e83a30af483f4045978e01140328063033e159c027875900a201a428488fb0a3e2b92071c055009e37ea022c1830e461dd45e38759229e153c032806300aa014c022804f00a201a42b58ff32b9214240cf892f082e1884147823312f225ac56088bf12e21b44852858112fe36cc47d8ceb1ade462c6d8848b01c6074497242338e4624bc0328063033e008400f804f00a236cc47d815f02e6494c8c682330723))) (q (q (ReplayFast.packedGroup 6 0x12c41c8850122c20dac27b87591cf513de1b5870f096213dc57c86570da2178c2a791610a02378c8778e691b622b0c29c817b29cd0e463178657096229cc19684b5021e2a5c3da839118ba2b0c2ef8831145a052415b93c306e632e435a86c901ea4fda35ac37327860adc0a4865718ba340caba940b226a47c45f681bf01121ad2418c36f239641c477745df8bbe1f568868e6e8f6b29cc08784b1071621ec2efca73021e12c438e91610a02177c2ac8e8d1c9a342c0a48753179918be579870f0c5e29cc25a8a968e1f1c8c579870f106228144348af88e1f1c3c389c4f715f11c3e4ee86d10e462bcc5fb8a970cc63e02317c6eb14e60cb431789dd07164434a348a2c8c5f0cb431486d10c9a0a5c92a919124ae2bbca1d8a2c8c370dbcacf8eec8bbf458419f8e4c87871c74222831118c627742e185d70fba2bc483b8a7280d72b0c373855b0896473c57988a1114a229c31a883b0efa1dfc32c857b074a121c14886950b8621bc386806b15dd0b6e37382db11420f0ca888af713ba531c9cb8a7285b720ec37382c70bbe277416d8ee68bbf0b1c1bc86e70daa1c3c8b0870d0b86177c99b894b14e60cfc7538af30e26367478b816723c5177e1b68a2d06621b5411386e70e8a1dcc3b786350cb60a8c38d83850c46094c0d983bf152e531c5399397114240ec41d90fb0e1a073c2e18289050e2dc489843bf855e0da468e88f086db089c3a2814906da0e047a991b722221c6c32187731586261c6fb82a3088a0614053817103022bbc0d981c5218e303449e911900a20c9c1df8a3115e10b6e3739511114220ec1b38a2d07860da495a8af7152e170c321822b00021cf479187410d621ae45778ed32362171c7b195b915e5000611586e72a22227c3bd8a2d07862bdc321871b114220ec95a85c30ca61b544fb8331114e1dfc45287b50e8a1dcc2ef82f5057a44bc0a3855b033a066c1d280af05220a4c5cd82db211200045ee8dac8bbf09743a286f889071b9ca8888a50efa09743a2814906da3d4c8db871b0c86511429c877315862f84ae18ae109061be46064483856a1c141dd8b9715de060c31793c5123e07a430d436d8faa0db454b406b8dba18d445585df15ea1b54516919f0ed61a2c57c88ad09062a1c1d7838115ea1b5451686dd0e8601ac60682b5066901ae15b806b126a0bac676816d060e0d7a456caf50daa072c51648ab95ea1b541888a2c85b7196416d8695158618d43198af704e22bbc36b90aa8be72bd4a22826f152e28b438d94a913422772261c723111a3b942f98af9112620ec412866915ea1e2c57091610dd6156471085c30b9220c457894b714e60f4426148698eea21da42cc48913422b0a418c5c30b924834578439194e620c4137910d17fa013c1c58aef15e627740ad8af10cba0e42418caf910621f541374831a88a09ba3ffc36f0db20b1c57a86e70ffe4eac54b47ff86f209bc99b8ac313ba18c4a9444f78e460db454b83c30faa28b21e1c72306de1e3214fcea707862a5c1b5829e87872ff4753429f86fe0c448958323284a170c1e18ac30c622dec4ee84f72af22bcc148829f1a6624f43798a728fab2bdc5fe8aef0c5a1b5c115878d06ce17cc451889f10a21dec889853904e202ac1c8885f213e350a3c6c78d111a3b942f9c36d0ab6468c9cb8a97200617ca3c6caf70f0241d45778323145a1b6478c872b29be2bca3c0c7d515ed0db657b836d145a1e345b38781111a2bbc19187d584e24534561478d86d62bda3c0cb6712c506261f381888e93185c30780cd011d007e00f8c528e7f007c615473b803e2d3239cc01f186909be00f826e8603007c1804733803e34aa38cc01f16e912fe00f84be801f007c00746f9803e308a349c01f0d251b0600f86c08dcb007c37c46af803e1d22338c01f1979199e00f92208cbf007c7704071803e01c2320c01f23490f6e00f83da8c7b007c66f461d803e35122fcc01f1eb107e600f81f88be3007c5c945e9803e1cca14fc01f053d175600f90088b97007c83345bf803e2de22dec01f17ad021600f80848b1b007c5b54341803e0d02048c01f012115de00f89ac8a7f007c91d409b803e026a284c01f10b110ae00f842a8a0f007c5b244d7803e2f52256c01f0ba9123600f8bce88ff007c5a3447b803e2cda0e1c01f0385113e00f8b528843007c5e4441f803e2f0a20ec01f17790f2600f8bb4878f007c5d843bb803e246a1c8c01f17590cd600f8334870f007c5d14359803e12b21a1c01f17310c8e00f8b9485b3007c5c8403b803e00ea16bc01f17110b3600f87fe851f007c5c34157803e055a13fc01f170909b600f8b8284c7007c5c04233803e2df20e8c01f0c39060e00f8b6081c7007c1ac40bf803e2cba044c01f153501fe00f886880cf007c5284065803e293a02ac01f0841014e00f85f08067007c0194051803e01fa027c657166101167a0851508322b02012cd8719623602011c5c3062226f2010c6570c45007e027801f11fa00840ec895a8043007c02780250042152c2a480452446008c3a28919128e0df42a9895b09ae0e1a027c02300ca0114915804f00a2250c0228053003e121c2a79003114a1df401085390af50086012802300ca0114915802100ce0152029c05312a1015608483850315014e02a80530cbe4dca031c2af0dce10ba012c023003e) (ReplayFast.packedGroup 6 0x1b9c563864f0b56073c3a28349181620ec95a8a21056a018c562886f064e0a741b3836b22322b3481e83bf03021c141719036853b2b2c41d86e700c62b14437832710aa2b1c32785ab039e1d141a48c0b256a288415a8185053a2b341df8705206d0b6e3a2834918161fa44508fe91f622b1c0f58faf0ac62b020c2c7450692302c0318ac51596117451082b50da61b9c0c2883b0e1a0c9c16d8acd053a0e1c47c83c3288e1c7c52b810717190b6e5658063158a1b4c373883b0e1a0c9c41287450692302c22e8a2105b61ab415a871b07a62b1c7818edb288e0f4426e810b1582158c26243d39596117451087450692302c7d8889f1dfe0efc52b882f01250efe3348df285b71b4c3738715085e1aac3008acd093a1c6c5cb8f030e0a2b1c560864f0b8e12ca0c2c1491aa9018e0c286cf02921b745108acd15960da4031418586921d140c28ac7078623b20c2c3d301263ec444f8eff0ef606148e08acc830b227c77f88a10fa618cc38d83bf14420d3496b822313a24484151898715960b6c0c243d386921d141e9889f0906111c566448386921d141b5858f1f622b1c1e188ed0d9e05245108acb055e1b9c30043d39dfe1dec9bc8acd06d622442fa81471442318ca1284292b161a721dfc74506920f4c5638fb1077e227a223c3d31f622b1a1e9d58107871c0c60543bf9dfe3e8431d84510a9214e404983adaa361ab48af43918a7610642448f0c870f541c0494267a78a060a049c10d15ee024c1b3806b152e099c5168af5069f0cc414ac3a10bea1fe2133c37f012504361c2809380d62a5c049810d15ee201c5778f53207a190c3678a2d15ea0da4157833104ce2be4373896d24060efc57989dd03660a8cad94267821a2bdc04986430e822bd481e8a2d066201ac54b8369100e2bbc38d876b15e6189c2e894a913ba21641d087fd0ff2213c77f866d0bfa0d32086c06b152e0d3c133829515e6043426189dc852b099c4468f1b11262bd41c88ae100d62a5c1b5829515de18b41c389dd27424b5c15586a7145a35a42e185c7235e2bc21c3c29515de18b431c826711321dfc44a8851069e2bd40358a9706d61c8c151822727b6094c3b781b30b22171ca388af1036e29ca14ac26711261f4c57a806b152e0dac391878d15f21c7414a89dd130e11141518a2d24160b6e0d98e40852b223478d88950fca024c0358a9725ae28b40e5831107862fd434682b284cf0d3c57a806b152e0dac391894120ea1e045798aef29ba0c8c4ee94b1145904361b58297021a1fe41d1410d86d62fe2049caf504ce277416d8af90e3a024c6fb8987088e05f42a6876b1dc621dc2734093852a458413389dd05b62be4332871d0a722bcc42c80930af62104424883b0efe0434a538a72821b01ac54b88df28e22bbc1b4836d1459024e13389dd05b62be438e8af310b20a548b086fd09fa13ec0358a970cca14e44a2854f284e1da48598a730eea54ac4d086ed05620cb439884171586024c3158387012e05f40c0843d102e207481d877f122a0be41d2810d032a07ec14d878919690e1ea9584171f4650bc148827303660e947d786e10ffa2bc457786491e190a5613389dd05b62be438e853900d62a5c1c386fd075a15e42be854f284e29cc14a8af711c2216457943ad8a72099c4ee82db15f20e1c1d686e90dda2bc47e38a72875b14e40358a97107e1dec6ec8af7108220ec13389dd05b62be4332871d1dd628b40a4921f15e6498c577822727160eb21c3c6650e3a2b841c886eb0ab243f457b884110763bb45168149243e2bcc9318aef06db089c1c342db84ce27740358a9708ba0db4516426784ce2be40358a970ca61b9c7c2889f1dfe4b5c2418a2c84cf14e416d8a2d02921c740358a97044a09742f18af30c9a2f4c14b8af70c86152c561862b09125714406886310c221ac436854f0ab220543e5877d0efe198c570826707a615f41d2843b0dfa4c1c05681cf09e60c9c4a98b59071e4f1438c893300ca203a2f1c53905b628b40a4806b152e487c57b854d1bb20dac1c88c65015622645708a730efe1f7425384a91ffa15da16dc06b29622a5a035c3790bc618bc2f9863500021cf489386b900d62be4ab884e702ce44ba035c62f145a2bd419882da8003178c2f98af50c5e01ac4ee876b00022be22f9caf300d6178c4ee829715ea18bc51683310c9a0e943fe884f2b8a17cc56146b582923fac0b683a5064e3052317c5e306f201ac4ee873915f2120c57a45e386f22bdc2f18a7329861c4a2f1c5e3278605545fe8aef056e05241158af706f201ac4ee82f5290e2bd41c8925515c22bcc4d381830c724f140df82530eee27e22f1ca2d0bc629cc1378af706f20dbc194854d04e2391a2f1caf706f2530c3ff8af88bbf195c62e429f84e2376c8e68d2080d70de499b8a7315ea0cb414f8af70bbe2be42f186dd1182444429c806a8bc72bd41968af9272e228441d855b0dda2bbc369886f219a456c2e18af1235e45822efc37915ea0a7c57b933714e60cb41c594e521822d7419f86b91b1e059c8c1429fa66e29cc196829f145a3a9c19f836f1c862be214fd33714e60cb411890c729ca054457c829f15de25b457984f78cb618e462e82a3221601921c8c713072213dc1bf8a2d0bbe26e454b45df8bea21f477644f789620e448b085012986156454b836b1cf2)) (q (ReplayFast.packedGroup 6 0x2f2c2858c7d0ae632020c4c189227640445e58c7a831336047189563029715540494067836e070c0a589d100ce288456594b113722a42033c1b703861bfc0338ac7159205243ee82b5053e1dac5658acd0da2518c6318a91158a0dac0c485c720ea2b048698e20853f070c15a81b70fba019c5638ac910f22a4456586e911762b341b58c6306fe2b1431685c71ace41d20e1cac9036e052c4e88067158e29ac0ea86f703861dac5658acd18ca2a447de827124da306482c829d8fae3c4a0e1ca6b036e2b2480b8ac1021e070c54882d1053e2b341bd829c853f405c39182db0dbe300c14f42db9a0e47346d442d180ce2b240db90171582070c5488a6b021e2b1c0a589d103aa0d9c14e8acd06de288469690d119f10a7631a90bb1e460b6c56241c38296274453581b700ce2b1c564834905fa0e3c1b3836b25d62b320dbc0670296274456781b7158e19443778acd1f0a227c3bd80631522070c14e82d114410b8e1ba84d685a3018c54882b717fa2b1491a950b01250a76566836f0db21cac1bc82d0838719443778acd1f0a228481d8063152214e42a68fb502b22b148978bfd057a28845b78a6a836f052c4e88acf00ce2b1c3778651124a24a4565806315223ec445088a710761dfc0db8a210daa0cc44fb92b50b9e43342e68ac5118214e427e8bc1074a031441041b7959e019c5638fb1114e1dfc5648acf00c62a4431a8e51056e0ddc68993c305221ad20a5c1c3159a06dc510814b15920a74567876b069e29ac1948380853b070c566814b0aad070e56481c3044e2c820e1c1b71442070c53586d902962b040338ac70b020b8a0e1c1c3159e018ca0f8a90838706dc510836f0e46052c560838d1596366c43e877b157214e480c8270836f06dc0e18a9100c62b3ca7481c315220cac566814b053a2b02195c1b70292052c1958ac8869f1dac43b432b8aae2b3c2a495468387523c0dbc1b70386539456741c3836e052c560809300ce2b1c2ab8acd17d622841ba883b266e29ac0e18aca836f052c54881b7159e0e1c2ab8acc836f052456481b707062b320dbc14b036d0a7653584b5159506de3918ac1012609c42a685510a020a720a5c14b15922b2c0db8a9100c62b3c7718acd06d61f6c53587dd14ae509c24e809304e2153c774888d1571070e368832d196e43342e18311158906de5658ac9029653945678067158e193c39081b70e0a29ac1968fbb114220ec8668445158906de565814b29ca2b3c0338ac70c9e0adc0a489350d6612a42538093183a228441d823100ce2b1c5648375218e4cdc0aa8a6b03860cb48668ac48297052c56781b723262a420dbc14b159e2b245108369202e1dac565834f1599052e5108ac90cb6019c563814b14d634bc5668635036e3b6456586d5196e170c2e38ac5216e0ab4aeb41b78e8a302a0a5c067158e2b2c031833115223ec499b88a706ce527a033cac900ce06dc567806315220cac4e8889d036e2b3c0318a9106562744118814b0e02288432a8a6b1a5e2b34ac08ed905460dec7cb8fa3275a4a541ab8a88865706dc5678acb0dce052c5109511114220eca4c92b485a3135c13841b7829628840db876b202d06de5658331159a0dbca8e83bd1589052e5108acb1582052c56786fb0c7206dc56288ed2b02175c35c8acd296e4c342cf81b306620dbc776887d0ef61f4455c82d104e2542c54841b782962b3c0db82db94422b2c535832b15820b6c1c0c33f0a02441c72e42e3810e024a0dbc14b159e2b2c5608a21036e274416d887915224b5c6fe87e885b71dac30d8acc829728842ab8acd1582234c548865518ba105c0a582bd0ac6489444f8fa12a1644bc9428092829728842ab8acd1a5e29aa033cac900ce2b340a582db1be62b3a16dc0671dc62b320a5c067159a18d40a58eb1159d052e3808067159a18d40a4806315220adc49a83771ca21acc24e841d0a72324c049406782962a4403382bb80c62b3a033c14b15220524033870111da2b1439181890d960aec15a82b914d60b6c29c82710ace107a16dc72f1595062639189a70d6612740498271029e48d42aa924682970524033870111da2b1456587230caa1c8415b86b30126052c56782710aaa45c424391930ad635340c48c1a82971c040a482b70d66024c31686e70ac20dd43a59499123d019e16d8067159e018ca368a9080cf052437d88ed158a18b416d91071596140438f8ac10da219542ac814b0fba2ebc54894e906d643bc4e885390c06051c31c837f00ce149c73c414b958229ac6a7810f1a16052c68d42db9582024c2af82db159e157c32a80631faa2a4444f8fa118ba4f0c20b928485b7024c56087230a0209c42a6829da20e3b2c4bb8ecc830b30143a68835113e3bfc1d6406386921d14605829d030a170c1718ac7241a0b6c4e88acd124e18a4316806285c70a740c28acb0b8e1724031cac500c62b2216dc29d030a170c8d78556853b2b2c37387450692302c4508fb12a2216dc56389d105b60dac7e38df31599061656586e710764ad451082e300c62b1414e8acd06d618b40c2892713a10a76565883b0dce4ad451082e300c62b1443783270da61c2c3a28349053a0f0c60582b514ba18d438d838105d606fc8838be103050b8e565874505c50a7656586e710764ad45108745053a0b8e5648a052b362b3214ec8551596) (q (ReplayFast.packedGroup 6 0x46dc89387ef0e36190c8c3807d0d2e2d8c043807b033e56d4953854920a63c8ca8c85f1030e090c6e78d350756355c2a78da91b3a4bac79c83130596259451a87a506663214661895f1b7d012e6ab854f1b5236748c386b90d6201041908545116600b40d082290bb61e140848ed31e7237b41658d35145613246b1400fab6a003c43f83851e46087c043850905c200f4025936d0e36190c1518b63236e1adc893867d047a022a025c385236e1adc32190531e465464ada91270e363d9c0b8880b0096482c1298d7b0e65012e0d3811316fd003e043800f0095021eada838500ea0a9c0538f66801f0e148db86b90d62449c2a48f232b6a190cab894c71da63bc4689800f1ec608640b3936d0642179c09b860d1aad012e321871b010e188c1c291b70d6e449c2a48f232b6a044c2f4804b0302022e0b8808a82274f8c12984611ec608649b985e681170a942f482430bce4ee411981131015012e35c86b104b2012c7d94087870a46dc35c86b1224e15243218f230e3618841158227010e4db433b85e900960c841738910809704cc2f8804a810f0e148db81a7224e0cac1284017810e1d140cd83850c861c6c00b865b044e42bc6fb808b078a1904042806502e2058c5448f530cce2f94239869a81170e146fb82a30cb642bc90582270c861c6c1c98fdb184a0a2c7a88f2d034a1a5423a8bbf22920c042d9808b224221cc0be8584802f066ca7980870e8a066c37c80870e8a0e5c0cd8017207a0cfc1c2871b19fe3fd4727855b239e363c4539325227a1dfc0ce83a50aea0a44725909b18ae48ac0b18133065d005e04385390a92024c0318553180a20d420c851109461284356869f0e9a228441d903b27aa43fc4c8911f115e05342bd83fb1226245c54f8a611396122c83084fd065a005c6fc40878336021caab848d133d021e0cd8385010e1dac9758ee327020cfc1a782fd071d0d3e1518df7065705f47a442fd83360e14771833f0c86195c3b59053270e546478893810e3608ac2188c5d02e211e42318cff103d021e04382db133d0b7e0be8df685b70f1411588e905a307041804087962a29f44cf82d104de28e450b833f23420e140498b0300c615fc0438aed05b60e5c778949326750b6e581865b054637dc9d693bf03663d8c518959d06ae2c2a168c22b0c86463422882b7072e0a8c68942bb86720714604429fab9a2a8a0f1c1e307be24f40e985e900a212a425380a704fd07c61c286430e3611440e984a9110a060a0e9c705172d067619f8cff1c99066e0ce87ab0336024a0cec19b1dae152459e855b0ee6290c0ce85871619066e2aa83850c86066c54e819d03a6394499d8959161a09bc5198759298a0cc4031853b1401074e1c2819b153a08ac2aa871b108a074c0b3817d27860d8c8fb8a330d7e0af48fd8b55139e29dc32f83291a022b9a0e9c38503362a7442285550456074c9e1836314660af453b832903e1074e2a5806308320e140cd8a9d108a14e411583c50aaa190c38d814702e214548fb8c4104b23f2410a883d0af6121c21a8dbd261a11f4956864116c506761c286430e82478c4228fc48337053c0cd81d31465066e0a783490aaa190c0a4944508a2018c29c88af106e3f248d387b7107a2c440cd819d24b615ec331810b015a472424386fd0ad63c748109425079a250c6a5817d086a30da0e9d1d906d23c6c3fb81b79df22c320c4c6690e8a1dcc9bf8063836e2a440318acd06f608ac3218189159e019c0e98ac523622b2a0e9c1b7152206240338063159a19a444441b783120aea031c06700c628841b78189159e446c565406383122b3c0318a9128da019c0c48acf0e4619a40498561036e14f42b687710a9a3b520dbc189159e018c54881b714d60dd403380930ac20adc0a487230e0a07440a382711c5506de0c48acf00c62a44033939b0de60adc31483751596436460b41899596062419881b7144106260338669003214045658189220e0a7c560855905a2074c53542d1865a396c8b68e4c853f00648838ac10a020a7c535940b24de3cbc16f429f864e074e0c480670cd21dd400c8ac1298a2a440db8a211b360da444341b78032062403386690eea130481e418980ce006428086690312441c6ea913f264a21fc8fd8f2f226a0ad40018335206619aa0c4cacb003214048838e5d06620cb45108a6b2b6a0dfc8de8acd20ba39ea00cc01913a2199437e871d2326405c2b593071522509c53580670cd22b2c3ba86ed0c8642bc23d84270846024c0a7843f1442509481e801f158a14e424e86d30bfd00665658019094a019c0c481b715960064365825d0c9a0a5c2b5829f015e02b40498555012615ac37e80670cd224a40e982d11522053c698921b1a6d0b461be81d080334c1c2b5825d00ce0064563916914d60e243ee8a912962288214fcacb00ce19a435b86cf02921b7400c8a21158a4a8c5638331274649a20e9c56b0cc61bf438e829f1b0e44ec9098643070a44842858443249a2d64a61817102da306c39c8f2b08aa074a14fd13f02ce05948dd8742836f405c80a80668313405c033829704ba19a43ba93070ad6198c38e81b703123594964922b1842321c6398735038703345c541b7836e070c89e95630126155471a8c8b19121cd45ec41c39b0e31cc2aa8cb101264bbc25290d52a6106de89d92132022) (ReplayFast.packedGroup 6 0x44a040c19b000a1dac00b8007028a0c9c1c28df7015e1cc42a485390246010c17a86430e36078c0c38147125a2d64a688c5d23ee217418193f705221a3c5b1849d05b612c4a0180810a9e0e943fc8fa10a260002040c0810bee15cc50f408187fa30bc6148129199237746ba8cf303fe2bea005c3710fe21fcc3d187950132002c04080ff18c1078e2ce813b0e6e3bdc07482d50bd20964347827d0e660ecc20a4145a3f6351c8f440078ed60e146fb80af0e62048c321871b028a0e5418d81a70e062fbc99881e9063e16bc0068643070a069c7b18259045a001a0d3cf570bb609620a2c76b070a37dc05787310a92010c321871b29a20af47788c5d23ee3b4c0b3816d054e1a3c5b1814500a20fac0a68705062a15b45918da70116319c61481291882268c8378cc8829b0af442e8321034a0222057c3850c8640f47a988a90d621ae4057831f06420e547b1906c815f21fc05741238ed60e14a22854b01564444a6e826f0d621ae41ca831f10fe3294057d2ab0321010e021850b2592102c057854b1fe102be38d86430086142c20782a322aa2d8c28092ef17be4b2405790cf02920ad4263847c815f1c6c32180430a16103c151915516c6102c85b850107be4bbc5ef92c90e0a44f43b582f5070a3a941ca848d078a08ac15e83210082069460482591da6042467080ae80871404382913d22aa1dac17a83850c861c6c091893d028604f40218031005208a415f814d0b060c84151868f16c606941ca885f1f0609642468ed3286602bc26681a7282102be25881a7051a081466690e519e2222c63f8cc715f602bc4db41a7800201f629d8062808704f40a1913d22aa14043b583850c861c6c00780a10306010c8d7807d078a06760328c5c80fb1c1403e84f108c6261c1ca8ea480fb11841f08987072a160a021c50101421c148aa86430e361a54151824b00860e54752858307ca4cc2021c3c500c9003e382871b0322061c2a48731140e2d640c187c8800b005c0cd83850c861c6c007876b0d121a2c002850122aa44f49b88137027a1c1449e8143029a010c8fb909b00fa061a0a6c229057e519c1294043814202ac280870525de455438d8183008600bc0a686b9033a4c345d583b125363a7c543419d8602089c488414d870a190c38d86cd06421b7449082e72a9a482c1db404383061c1438d84210a0e160c01983210dba0f14173929b1db60e52002c19b001e1a2c00b83850c861c6c002893d2216010c02581d3022e03d62538183014215da025c2b502924bf45c6830d05d9010e345864308a20ad46898385221624f4aa581490ed61c6c006804305e2012c6fb839501ea2d640b38705022715b45918db481eb37dc1ca82b507760aec0c38f2f0fd601dc2f381e30ada2c8c64e404b9a2614e4050817102fa2dfc82d804b11ba12740c1856d164637441f190f32a36024a025d01f08ea1612021c1811ded003688c81811bee0e5490e40058336003c34586890ed6005c0898005001a012c0a680428097066c00b800f0ed61a243458113000a00342a4804b00f9010e1c288a90cce4c940b1804280fb1a2c3b583850c861c6c2a4873102e22d646fb955b04a21c0c1ca82191eae0c6a006c385034201f407a9325001a37dc84d955b00860e542a5822917de2e9418d400da64a0e14053817502fa067c0068f5300f61ac435c8b270bcd03d633385490ada06746d3407d83420e1438280f500fa1774203804309da0284365818306420c7c0f2839481eb05342a581a1070a190c38d8be101ea1c146fb9057072a254c8bc40f5829a060407a414d8e0a0e147a988a9029903d605080a70e0a0e1400683cf01ea3d4c0a6c6b9140622ca07ac70502fa084c4a98420801b029c454863d02fa0512002c68b0d121dac1c2887f254e47ac2848005001a062c0c3854b0e6203d46d381a1033a13a40a682e71f5e0b820cecb23033a37420d0d4c71de10676515836921e50536160819c81eb028428483850ada0b0407a814d044e08fc2d18910829b190c168825281eb15b41e782e112a618340f48032801b21fc95391eb0a1200141c28643001a556c12981711ea622a42b885970c1a0b82006c6430e36281c43f92a723d6142400286210456089c7ce815f072a023c21080f5029a1b745ac800d0b61053610f838505c2010c3818171064a199c17384ec800b0e143218c110a921ac435b86dd031615c433382e102a6001427683e50e65044e97b819b001e1a2c344876b002e0e143218113091a30442a491230d621adc35c86dd2aa655341ca831d1ec60b9c9058253076e14d411482cc8227066c007868b0d121dac1c2811319ce04cc0cf80a71f4612042b684e12b91044e38d8643001e3da402585f103361a2c344876b002e0e140c581870a961cc405380a10226369c0a6808a833b46ac8488a87047e0c020a6cb050736361c2b98d80822715b408a84db0c7a0034aa68952811736546c985731b31012e0cd868b0d121dac00b83850e36531c15e8ef104de47dc68981631bae412c1cd800100c614ec6cb400f802e066c1c286430e461c6c89395b5236e414c79195190a921ae4043800f00f601f41f592a7082610442ec8407033e1a5c8c38d9d1b522d8c02587ef0756022c1a494d11da60c4c12181130fe20dc41658cca822730bc6148c710f0e07f45ce408b870a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c006864b04de0e1438d91e302e247dc1488deb1146213cae28062801b001c0028669001a3b5c00791e3142e0cfc0b38d9c801f16b4002400d800a001c0d094c704de19a41c2871b0ee63b5c29c816702e247dc909913b0886142c6ab854f00c620344f34007800e00341c28f530d6e003c003943d0125003e00380050cd23b5c006c5490125001e002800d00824e24003866900c6029424484190dba005c00786430aaa15ec021883f152a3e842b591670a22509c24e84ce8083016400b800f0e36010202cc005001a005c24484190aaa15ec0218841107e286c54c883b1f42174495a86a50a21010e24485550af620b4457400d802e003c0068a35008601645598069169d016602c85c3146a005c00780050cd20e149c48f23000e42dc332930d215e105c88b82ad00ee01ec95380af0912067c0438f14815f3b7c5494059808628d400b800f00b202bc9c4800700d22a4a057c71b13422b5a02cc00509120164435877d002e202204cc0e9125a061a043cdaf22da09e423e4059801a005c0078a35000a18ac02c8489083210b402182270cd20e1432186731ab60a448cb8097014e10f44098fc9216a021c454800702fa2c1c1778675067e3c52043cf6316863ebc5924043946a005c007800d000a0e14321858b0c4e1b6c021805903663d8c2c8884b10723f244328087216a356c5838faf15d1021e00286270c860e140068017001e010c36d8a3500b206cc2c8883910ca212c78d8fc90b16021ca6d8a9306d23c9a043c0051ec61c6c148866f0bf6192443389a115b23ebc5604059844e00141c2864310be09641298097052201645498add00d3199485784171dbd016620c8489103619ca021c6270b16089c2e185c5008606cc12c8059012e1064244843d10263f2485a8b1525462ba437d83e721ed010e2c5804280b328d4113885f04a62a4c56e8ad90cca1bec90685bb067e29bc0f38f61287d010e2e18a35162a2a7c951866506d21bec90685bb067e33fc7b18de88083268403140178a1a005c03e400f801e14340318017870a190c2a580ab27123fbc623849107963e740c6818f027248aa007c005001e272c2aa880c801f001400784191dbe26ca007c64d052e08942aa8200801b003454f800d146a003c002864b070a190c15780930aa6005c20c862b0a7612243f68819109e0e4421e95c519a6025c1488257044613e435486a300b1005e00287450cd23b5c2a58aca801b0034007c549000a1d143348ed6801b001432583850c86024c006857f0c4e174436981890e9e228c428884f09f21644a3c8b4a801b1d140028007153228bc0ec94a90daa0cc453a88e513be170c90692a2800f001433483850c0900160cd8659002e066c1c28643000a001c0068117022a01040598043224e40f4454868f1ed2003c05580a701425534034822904a606ec040c49700a101a64a980328087066c00b8005000e00340208117070a190c38d804300d2442c07a81d280d3565c398811504ca02cc08b8705070a190c38d8f69001e028462b81710342162404081830f3a1e5c180823f044201a2040c229057e17bc1298f630b7e0d1c18e400f870a190caad8229001d01a612882532416029c05082290e6601440c18fde8087001c0cd8017000a00340208115092e17a2020c115022e190c38d86950d220a8c1528b63202217a402092d309c2136c20a81d31ed2010c39889750ce1010e1c2871b1152064405594030495010638d864316c60f72006c007000a005c0cd8643001a1a543488b5518ea4bf428083850cce010c2a487311b4e2c8c6648041127a04d404582cb14563742020d2fd070a31d402186670a922c8c38d82a3054a012c7fd811b068e061c078882b0486068a006c00725fa00140cd83850c861c6c24b8041001a118c62e80432aae09942f8824b030d010e2b685490ccd0036003819b092e010424c8017070a1c6c7888667001a00f409a830d16e61cc45c6400d870a066c78880070082199c2a48b2325fa001400b911900d20032020d325173d00361c28f1125fa140489395970a920a94a428b23173e3c9451a800d10660f8a006c3f51cf1001e002801703360e14321871b000e449cada91b70d22565c2a486b10d721a1c0068853063e433c0a280410b42423a020ce9d08ce22ca006c385236e1ae435b86b1010e190c8298f232a3256d438d800d1e225314acb82a505221a4480b84972286119c028862316d252041db82291eae1ccc020810310160c9c79781470a02010c6628d7319de368c3df8d62808728ac1ce90f2801b565c38d86430d221a1c1c2912712960e547788c5d02ce450c8474007800a005c0cd83850c861c6c3b58007054a47a400681c301020e5402191f68103077cace4043854a0f142df93be801b1dac15291e9070a0aec03c80750e3630940068099194a0944106831a801b1ac435c89ec800f066c00b800500861dac38d8007010244840b881a1001a02641518c2523d10266890817102fa3f8a040c76b070a1ac435c81490dba1cc4040800d064a0c7c9d681452556199c0c58f051bda55ca040c7310ed60e14a638ef118ba058c3338e9d08e222ca006c76b070a190c38d8395044e42bc151825323d2315c1568a892b3a42dc5df81cd0606003489040078336005c002876b070a37dc0578549000e05140408705060e) (ReplayFast.packedGroup 6 0x89c85782870542021c1768e1b09364a8c7444087820a019203ac385000e003437f86bf0c86114437e919f0ea61d5403a82ed02da05e408e858480eb190c003919f08a20e1400686ff000a19a4a2286bf19da072c00585e10dfa130424487552816386c154849b1d120104713400d8016001c1c2864308a2003401c82b5057601d43328997034e06041784075870a002c38d80070c86003401c82bb1eae2e5caa58623076a01d40f893f7005a24cc40081ef01c20c0c12195af08f2509a01cd0d11e5a089c1298f511f7e33b2006c007278a00e4006800b0292552c39c83850c86467ca2280050cd21c6c3318075010e0384a95809901d21da43e38d2d015e11b489f88fa81d31c6c32180050cd2001c8cf83850016198c03a9445278a021c00680e12a56026439c838e8133198c3118149056a2e5c04c8337038645b4447935481c305247d180e100c902be64c866317b236ba04cc66302920ad45cb833722da517424093f52125021e331856b0306007c78e842312a60f848514075845a01d201cc643000e1144a2280050e3612242608039045a198c03ac4270c4500e62438038801b001c9e2864308a25114002871b014200342438489098200e60c18f1d003d003600580050cd2001c00681cb0bc208fc0a48243038a190c228817102fa4f148cf871b007201d433290af197e0a1c8b681c300ca21cc2d340758016001433485e1000e190c38d80411b9601d4331862280eb052438d88f500ca118c4398c82807319a42f092a31b110036321800708a206049e28385000a19a438d8801001a30fc7b6866500ca42ba006c643000e467c1c2845103020bc415a814905d24a74002866900161864a228e1b1d560c441e783fd0d9602842e5871b10024f14163935104a6482c11383b7001a1da425f818102fa13041828489025201d401c8de5008237d203ace170082380201cc03905363602006c17102fa1c6c3ac80c7001a2f3447d400d89c223ea005c3850c86001c2289445000a19a437d865d001650e42e0930d080e44ac9db936b2bda525a005c00b0f9e197437d8007070a552c3218451288a0014334871b00ea021c885800d217207b41288211292900360038643070a1c6c0028669288a552c00587cf00ea021c885854f0df6114429c8b97093a00340be8257045a060c26084890af620fc7d0901b01250036002800b0f9e001c38d86fb172e51148ca83850c8619a4aa5814900ea021c39c809904a202bc0c382dd001902be32e86fb16b102660038643070a002c03a845102e206040639119061223ea043c6fb0292484c89d820f00a23db406a8099010e2e5c8ca90ed09b24742043d40113f101d6005865d0df6190c0038451070a0014334871b044e0db438b81eb03ce01d40438259015e03a45038c1281d3052401980e1926647ec04c40af8cd2511414881e10f9e153c37d81490e3600bc1da83b117660b4c07090ed0b86104ca2180af11b613b2057c53909821224339875f10d5021e05081810486172c17483b11c3643b203ac717044e002c3e78643070a094c23a82848017197437d8643000e11441c281492a961ce48cf9445000a19a438d916d0016089c1b68717071a2d6403a81e704e60a0c8cb80a7014205f433a8087296e0ec416c801f036a250a043d4450cd216d487584132886386c7bd84c109123c5203ac65d0df650e42e084072bda4dac129400b8cba1bec1c28643000e1144a2280050cd21c6c005807528721704203930d22564edc9b5949680eb01a403a82eb05d227e43658181227101d69ae8a5b04a501a61818c088017190c003919f029200143348451070a45b432e86fb2a961ce438d81cb21722e5c5ac800b06260c0c88c8179001a097c4a1400d800e0e14499864308a205e40c0865d0df65114002866904fe129c1d984c121da16e424484111e29002e32e94392bda4dca003c0050cd2001c137800d00161bec32e80751e2e22a499d838b22da01a47cb8f63073250e203ac643000e00340058385298a08ac1e28075086205c412c81ad0cba1e0c37d838b2472418a03ac643000e0034005865d0df6531424680050cd20e1438d8fd1220a1da4398807523ee05c4764858c80eb08ac1e2821d2276029c06a810904b2061c91c86c91f5e4132005c007001a0e14a62822b078a0014334864300ea002c9de825902fa05c42188b5d2276031c08c894280eb00341c28007298a09bc00286690c861c6c78b88a9267638ec3ac838b00d247dc84480c700ea3eac9628d650ae101d633485e119ca01046414069a42644ec22190110a1615c2005c007001a0e14a62833f04de08ac1e2848d0692001433487230e3601a486094cd06c6059c0b8816d23ee032c10a92132276110c7b781190a163e4c09480751b4e022c52285551882317c165800a80eb19a42a7916d1e463ce46ce8da9059601646f04069800e00341e283850c861ae435f86cb05861cf403480750d92190400383850e3605c48fb81670c861cf400686c9000a19a41379291298a0f14909913b0886409426084891b5d01d63218385001a001c39e91850eae1632034c00d000e53141c283c50e3636ac03a8079042a4c9408c91f7014205c42188b5d016e250a02cca4b1469010633482971379005e28a841900c5003e672940f073633a2006c0050cd21dcc00286691dae)) (q (ReplayFast.packedGroup 6 0x534a078c14911ba4462077c659011d037e1b4829480db1d14036400786fe001a06ec6c30e7d036e38e824c818b1c848fb40c38c3e1d2205dc13b1ded01be0aa803280c3046408f84a901de269a02fc3af2059017623781c2809b384468682f71c9d004e6d4804d0026341c02e8c970176064c0308c4e80bb013406f8e7b00ba058c0b38c4f1cfa030c73b846d0ade3a0202ec0df0026341c6a081951d0201740be846d22c501760268c4f0186036a026c0df00ba458c6d4804d192e004c68381930301017600980df1cf6341c02e8e750976020c66b80c51b52035c06e812500921e240378e7300be257202ec04d00260172062c04d01be39ec00983f11cea017623394ee809b037c73d805d1d0215cc73b80c507e20132062c0df1cf6017474085731cee11942b78e7d1b52004c8c78d0708d211bc73a84e901e20f5c1ea895d0b4a0e9c739844918d62e3c0c58633018a3502078c0131a0e020c66b80dd024a017a037c40901ed017606f8e7b00de037c2368e771b52458c0b380c91a8205f462780f100ba020c66b80131a0e0e7c07bc1f702de04fc02840f181923e3202ec0131a0e020c66b81251ce610d402e40df81be36a49818c970106335c0098d0713d6033c7998c4e81bf1f846d440c597e64a2c2378b711cd9020e6d481611a82004c6838193192e03f46d4406f87f6036a030c1631a81004e0098da8808f09840234013802639ec0598e77010615cc740404d88d239d2009d22d01be135473a8e7707de01bc02684b102662fcc7bb8241213a052466b803716aa000c06295011ce62574408887f1c92004c095806080df425c0378d4101063a040cb9303192d01be03781671cf901be62780f10a72063c0788cd701be045c099806f192e39b4996831316aa392470780031ad604ac1308495008d03c65f9830e81bf04cc08d81dd1a82020c74080f129fe03242cc8f37045e2c8a041cda9035a39240da8d410106134407c92d319ae04ac8238e75009a4b9c73b801301be425c62740139c9207f4103820b040605bc7078e251d0637c40098e7281bf03dc2818e72810736a404180df189e030c0598e7681bf36a40be81ae81b711b473b40839cf636a40418c4f02ea06d46a08cd701be06b4724812f01b639d402683f10f12081c1018e25048637c206dc1b51a82037c6d480cf035a3924097813308ee066c02b878903ee082c4e28e82810706b47248e7b025e06d46a08da90266020c73a84e103364cbc97e80db19ae119c73b805d086a39cc0c4816f0f11020e0da8d41006a06b47248e7b01061eeca3d41a1a5fa068484e4083836a350404181ad1c9236a40998207041605bc7128e8303460a3c73b41b59b524b840b381af8166458a0d6cda91cda4c948f341a789c6052435883090422235c9148847005a3daa0d1c3a91ce505be724820302de37c20d0c1d31ed1066e1fd84671ced062e23681951d0105be7248bf303fa081c1058e0f1c4a05bc7414189809a015c23b8e748303059c6a040e587b6268487c4013834a03940098e49263239b2072c597042a2fcc07280e701d620ac13a827304b5004e04d8e7b025e0c9c1fb80db004e00bc0d2821519ae17540e682430b16004c73b8181085a43e20c0cd170781004e62781a5039a162c0094177825a00dc1fd87ac80bb179402e416f835e00bc13b413d827a4dc2091cbb9071d044e1ec9322821b24d45cb8392820b44a443340438a76010a081c36f256a434c77740f5800a2b7a070c005162d02d61bc93be815f15542ac8ae080db1584524401f803e02bc550401f803e01b404cc559152901b604c876b153a10b405a80990ed6007c244850121e62f1200fc0990ed62a7404c80b50ed610b433286fd0e3a54dc0499427029614ec20c862b091215ec421883f10323e849da843b0a22145404b8953153e298424e814700da0384196801f227e0cf46cc40e194c20cb46e495cb1cad02d62b58099015e02d407a854f0ad2040c5548ab109ea14ec07041038ed62a9455684f5201503d6586876b157502d62b480b5155e15ac2268aa6816b15a433480990eea0434052856b152902be54f9151112e1df44468fc9112640ec07a810302461504089814b0af602bc2438029004e02d2057d4270dfa1c742bd8579090e13cc78e80af2162024a057c49d0d5a13ac00f810b015e245408240b5816a1b92091c56b01e9044e081871d084a261a07ac0f515290426244857b22b220fa081c7230eea026207ac4b10fb243cc8568893111a20ec7e490b5153e024c8bf85690a1d0266081809901ea21dc002810914d20cb42589325144e13d489a8e5c821329a408784b109ea37548a08cf6820b0cc45054103813203fe0028aba8133026407a872301fe21dc53384b10ad2501c28285a88133026407a40ff81fe2abc07a8abb0abe12c42168d2481ff2a840498c1f01eb405c54a40e9800a2aa2070d49d216902be19f8d991cbe05f40bf8df68133454444b877d0a82021e27a85590af101d629e851680733df48e7402b8a9e05dc591400d91f605bc967879c801708a4a0b40078056009c050827e800b001c32180050cd2002c3b9919e8017190c0038451070a003435f800b038a48dc17881811949002e0038643070a002c00686ff00724f142288005288a1bf42608489233e1d443aa86bf0cd233b40e585e100ea) (q (ReplayFast.packedGroup 6 0x1a647c781490e4204f4176930f098e134c59c404980920adc03c816d219501e603c8041056e05243908091098e3d2a048c50100f3010403c8dc081030adc0ae81490e420d7c1b18ec9089e188407c875d0d9901e61a58049856e0bb40c080410292012432b88792786386c5fe863901021a4479a85e680930adc1788ca7221a4404020872106b601e40248dc1129e404a024c2b700920bb203cc2b705da01e439081490196131ca09908e80f30adc17690d70093504c065908e80830adc390819900f20244073910101d601041158be706c607e429284410a99010607580e7012201e40cc82b7019a476c7af836300823d248f682c7025207e400181711bc237546658cf7188608241ff804901821032066c0e701d63d2404880790332104434080cd02620b747a482b7058e07e40018ccb190a36e48f68cf7003a1e943ca80bd1886034c0b880fb151902f605e87b88263039c0758f49043e0adc2fc82f081d7035c9158f2f033503363908465019a297c07740e781220664073807903f21a3c15b8d1281cf1a14344867901220adc0a4876f0e8605e40a282ec812351b404840bf82c21d9a048c2b721824f0caa7807901221bfc69680bf009e052490f910d0eba15340c540bf81221bfc15b876702c24f0a048c72102920adc36680bf04c612ac7f0844f01221a142968020817f18e403c81490e4202fc07381351719039e05f8149243e013c2a687210cae09c46a380e70eca070ca0840e78cae118c62e40bf8e42052415b86cd00f224e407593f70456008203cc2b7029201e432b89a70dfa02fc0e8938d01030adc0a48c5d011206fc40193c480f301e424c808080f304c47af872100f2261c1cb4079829a0adc09883631ebe01e430a81931272039c27b839683272dcc1a2414d8c720adc098836300f21c843478ba1277e442caad81c50112034c0b4805103a6386c1764081856e04c41b180790e42074c0348081037a0532034c72103a60adc1b18f5f00d206c40a6c155030504c60a483c704620e5c11b823522ca0544019807902920f1c7d582b70306188430781990e423f7c0a4814d0f7a0edc24c8051026203dc40282ea829b0f84274413180a2072407b895280f308ac039807b056e05243908f5f06c601e40988193072e03ec3828069127205340b488cf2ab5064e15b807b00e604c40c98079072e3d7a098c2b706c63d7ca098131127101e615b807903321c8499b8ced0346041c32d82ed026a069414488cf0bd6118c27441a588da11a427441a3a66e0adc1b181490e423cb4380892d09ed066e083893883330adc0dc92cb05d9064e07d914a831709c4a0841818436301a07dc3390676014201bc049006e03ea0b7c135034d05ae1b7801281730cfc73140b5a0924ab413c863916c50286637819919c502163038880810719641aa406fa5264812036c22704ae182c05c40598456020c1b193c300de0bfc04293bd0c7e4d4490580b501063b241158363058a002405080331f9e001415e912d27861afc365844f02d61d8402c90870a7e475ca5a895280b31b2c35f84eb00b21f9c0c7806d147105ae04280b5018b00143ba40858012020c9e1822b06c6113c15e80051f9e05f4062808504e233fc7314085810608ac004824f000a02143ba40c5827e3b72041c163001101be004816323b90166009819b000501060b681f88013062c00489390456016435f836302de556c062876d00dd002612892650456016435f836302de556c81a80c5001240cc10c85e1288646b4380819f03010026041816f0456556c062876d0006004c02c86bf06c6062c81a926504a20d240c9839b1892399400493370e0a1c0c02089730d7500263b680030182004c1cd8cd51e92064c7b18d6b02d641040b38e630012431472a400987f200220cdc39b1cc9020e0b7822b2ab603143b6818b00b21afc1b1806f82c23d2202cc18b02de0944115955b018a3a5c932819b00b201bc7b183510bc21db40c9808280df24d412881bf2786066c0b781a880b308acaad8e9724ca094439085c300b20d442dc8f63034a05249e18935125a0ecc0374059833605bc115955b24ca09440d18059278606fc49a81a982da05840aa81830ccd068e0b780c50456556c932818f1691066e115955b24ca094474b818b12723d8c1a885e102de03140cd876d0326004a0cdc25124ca3a5c115955b031624e47b1835102de03145a48059031f0dbc3b68012830306040fc418b82de08acaad80c50eda499412881a906c60d7465290351f463a5c390818b031e44d409f9337068e4a2c0a481bf05a624b40aa8033076612120c7d265045640d412881a906c6031405d81590a9a06420c5c307262e44d41a28d651aad05be115955b018a3a5c93294c302de062c35f86fd0eaa1bec1b18505031e066c652913483373f449458161127217840cd8b4900260dbc02cc05914a5066e0c98e7f192a066468241939cce000a0c7c22b03163a5c0b794c30d7e0d8c37e85050eaa3f440c7940b17d9063e0c58e9702de1d547a4418b9d2e08acaad80c50eea1d820c4cc8f18964fb20c0c1590a9905bea93911c82770ba417882b5262d04be568927515bd008638e8020825736c486e8db4823f23741cb411b8c72096208bc027005a1c1438840fda38620d4031901b0c621a7c352917a81f3146c02940f78926) (ReplayFast.packedGroup 6 0x2451a8669018a095c1bc816a802f49947b1400986e64f0c1488669018a095ca368017016e153c004805902e2376a00bc66904ae4f0c0a38bfd05223f3ca368095016e02fc7b88016817f444c57f40b78a7a025614b89f280eb15a40ac8379089d006e0558fcd0566006c0d983b90b2501367d0877b00e9009e0628ab6804736e48e6825a80030004013804d0dfe008c27a8a78809b008c2ac804d1d9e1d74747404d8ea61d54746402f8a8214f453640278dfa1402000c6fd0a0202fc01186ff0dfa00043aa8559021e16a46c8811d24de305467f4001817e1bfc37d86fd0d7e1ac497c80c500020184090850500f601cc017802723a60d9405b83e90c420fca000c0bf25f203142de80950dfe1bec35f813101b64c94ae581f300020d7c0b1816729ce094c02640db826202fc97c85bd0dfe1afc0ab835d25260d7c0a880e70ae21b9406d81fe81cf0314073805b067e37120abc5bd0b0a03140b98c0104a636ca098c0bf25f203142de80230d7e1c7411890c123a646044a781650ae2094c5d08461050d00060bf804d0a7a000207cc375009102fe3ae80be81b7188430786fb0dfa031c5ed8458812b036c3ae86ff0dfa1afc04a85051c45025607c80db0ea61d7437f86fb0d7e3424796809504b2394a07cc0db0eba1bfc886833e81b7008c37f86b101f21d54098810f1bbe036c69141318ab2008a07cc5bd00461bf409881ad021e03e2098c02309ea008c37f86fd0ab2043c78091411d1903e637f86b11a1e036c6da40bf8d7e4712011c6ff0df61bf401186ff067e1bf407c823f045e0cb437d82110d7e04c499280bf06ce430411a81f3238a07543aa8e0c81f303e437e86bd017e09bc0228ac0826336743aa8d8e817f1afc1bc80bf223903e637f86fb0dfa008a05fc7550025008e15b8023047e4f0c5fe950b017e051c53a8a7f1582155489b4023a9ca0dd48688023045e084411a832d03aa055c9928a27226a09e4703402380462b0405fd10d0eb62cc2011c3750a82008c8a6801311321d4c3aa877f1cd616f41d085550261008e2a094e506ea434405f86d122a20cb4449889910761dfc83083a50b860a4401181d102ae03e49928179226a3822011d4e506ea008c1e281450cc606720e8d4bb03aa2ca432b8c5d008244c20abc1571add02fe1b382b72182434405f8a81165627bc9e1910d03aa04940abc7551af102fe1b38d2d0ab20adc05f93c317fa542c0a38a75226e2a1205fc10f017e1d743aa8d22817f46240928cea808b0dbc1b38541146a454444688971f921df467a8a35085a4f7c05f84f514761554022857b028e12243498a3e817f15e492d8559147500161b7836b018a093432b8541000a13cc05f8a350da24544449889710761df48bf857924b6153c67a92831f7a284205fc6fd0e3a074c49a801f2981001637e80050ad613aa002c00502921e9c37e842d06ce031436581ff051e055c02081d1071209b405f8570851f1e9c24e836b0a8218c43ec8727111a3f240498555203500161b5836f051e1e9c37e80c50cae28d42b5800509d645cc74e849d052a4a0c50d42958da20d9c1c781d1028e2ffc049428fa326007a146c5530a7a2db2082c53d24b620fc7d0877b02090a2e334826284f72cc413d8fce850f0a1c68c84b71a3d0a1e1438ecb097a3aba143c4b71d69069e12680128287104c0a18050805300a40168610800b00140d3418f800a063a0c4c00503110a1600289c684ff001459d41f5800a07d213ec0050cc109e6002913281e700140794277800a278a13ac005059d09ce00289d4825f00140974271800a2d12136c0051c3909960028a8a84c700143c5425f800a56c212cc00527d9095e002909484a70014138424d800a1dba125c0050ee109060028a68847f0014541423d800a27d211bc005137508d600289f08467001456d422f800a2cca116c005143908960028b3e844700145584221800a279210ec0051391086e0028a8e843300145ab4215800a2d7a109c005141108460028b2c841f001459a420d800a2afa105c00516b5081e0028b40840b001450a4203800a291a100c00514a907fe002854c83fb00144ec41f9800a27f20fbc005156907c60028b1283df001453d41ed800a2c020f5c005161d07a60028b0883cf001457541e5800a28da0f1c0051541078600286e283bf0afca99955d06b214941e441d99bae147c6d341cd827205d4808955a839300145078a1b146a1f6c51b41c3800a40520decc8f235106ee00294db04e106e60aa912e836b3b5422f8ec6836313d48bf882718d906be33d8256835b15642aa8b1e83533b043ac8e8680a7014c39941a78ede1bf43b241a58ab23c1a0d1c54100cd066e26b950b02b2147413640e38292443407193c283330da40a78dd2832f088c4c440fd8ac203f2029c02d004e24b402941938562127c2af814f0a321ecc783418b8822035c02841818e0a1aca0aec5c30ba20c4453a414d803e272a0a2c2b9278a06fc175821119d904f6a1d8a98826329fc1968b1e824b0dd40b080f881f706540cb8c6881f30adc3b340eb818e4d5c00440d3a21a46e2066c3fb26cd016e002805a812319a4909401180221402041c319189a2522025ca57009501e63b98012809301e415b804100923c841b18f2122021c846e08d570106404a01bc125006d01e602482b70082)))) (q (q (ReplayFast.packedGroup 6 0xa66dc802902c2015c66c816318a2059c748803501aa02641b38f2f16aa094c72989331a2210b462a93630f4a1f8c64f4029805200d404c816119b2058c62881671d220354163800517f614341ac852b059a27ac2948e8f025a04043d287a90f2a1fd43e185431d1610b421c80e51fbe4d34742831101ed00a60b0809906ce00c40144099850a015e0028367221a015c72993a904b1015e193836727521f5201ac003018e314404c8db9227a3a3c5fd8f2f1a8e03247458c9f017a1e4c3c787990f221e6c41180d107f6015c00180c1006a02c414b82931d36123c0bb80cd02de10dc07340d1818e0d9c0d540c7813236e409f83ec8133049c7294095800a2ae2044c6cb03bd01be8088698807b035c0444015818a000a005cd9f1b8a002c8f592a7012a33046bf8db9018a30f40608015000a32946fb806f007a33ac04c8369046e0a4c01b409993960a4c1cf400b82920b1c04a8cc11afe36e40628c3d018200545d48dc5030e064431c8ca51bee002c74b910d01320d14068803719d61e7418680c681a305245d4820903f636dc6b78ba506163c0c063c52316b102661638d7f187a030400a833b026a32ac6758d6f03f600da04ac0bb1b89022606a80c90ef10206002801280d70014026824680d31adca99404b9132229c77e4049800a35248ae401b82b20b8c1ba8080803308ac39081d300d206fc0c1400580920264129836706de006c04c8049000a00640258a35144628a436886e70aa63bd414681470d262892025c01b06ce02640248005078a093439082b7278644345fe81b9009607fc1a9806b028a386c01983cf12a5006600d80990092001412680192786150402582b70372443439081ff06a601ac0928dda80d7052446e830304cd012e60a81ff02c2376a00cc005049a01241b781750132024c1b78a350da242ac4468fc900360d9c025933700323bc2025c33f06de28d436890ab111a3b9400d83670e9a285c08487d51cc6367452c82df072d011627a8104800b012400d836f06ce08aca61808902ea0cfc0028361028e0114727816701a501161b78099009205d451a8a45031203448a8400586de022451a8099009205d400d836729860014522818922a2042444681bd1f921a4c00cc1470129001600c801b071602241b394c3009202641b7806b225e0aac0258c2d1422011425880048097006c1c5836f146a1b441b394c30092012c50681b115821a4c131404b86de28d4368804902ea006c1b394c3083242ac4468fc910ce0014084804a800b0dbc51a86d1009205d48558893107640ec37682fb05f2418408581cf0b8650e400281d5136500161b78a3d000a405a035c36f011228d4368804902ea051c03580c7215603464468fc90129031e024806280d7006c04c806a80330dbc0448a350132012400d836729861274365912f028e01ac3688bff141a06c400c8ac08113006c1b394c3078a00040248099056e24d49e1910d028a06e40c18147123a022412981ff0bbe031a024c01b06ce063415b822b221a19141e28b3110be06e47e68615038a06fc0198049000226a449a83af01a10126115885f038a2cc430a8fcd221a09ec3228bfd27861c84126816b127a40440249213055203640689103197605b4078418d84de006a0bac541144105ae15b910d04f6521a0adc49707b90546153902e81d73f44a0880eb2185052e90d8058827b06a476241098aaa14f408440c7803644345fe8001126a1274a728027013241148e8904d0296031c53a85010dae04f475b8759050d04f653f8bff1581031e04c80c7027a2b045ff86d715c5052e59880ab1a8504f658d8b1d13d2056c58c40c78132006c3178f41106e1edc0d24099818e02641b78a3900360d9c26b8159089e146c7a140c7a8da006a04cc01b02b24f0c3a2801b06ce135c0ac844f0a3a14e416b872106de3bc44c38063089628ca025c6931425006e025814b19ea0dac00d80c7131614f40318a9f06460264465401b86d6006c55140c78096024a02ace2f0125012e8f9804b00360dac551805529da018c318855b119502663168a9880ab012c33494ed0345012e1b58a9d23e6006c67a836b1546239c09e8a04803f1c7c49e804a8037015400d8cf501320d9c1b580630a8218c400f8131018e1f6440c8895215904c652b8268818f1bf431c86570e3a05245ac81ff29822e5c49e82bb0952129c2028733039a00840c68417012e031c053843d00a215ac24383dc80ab33d400d809906d60d9c00f86390cae02ac00580550fba530200fd4dd003e018a04cc36b153e0dac098806322a2225c3be854121e602642bc413199ea0dac19184b9026243cc0828a948263006ca7680928037006c1b58a9c80ab12a402a80dc813b14f4049401b8262121c67a871d06d60d9c0a880630646191405591231532024c29e801b0cc6106ca70809d25750546244813199ea0dac0988063064612e40a841578e3a26820a8c36b0262018c314871d02a2225442794a51342272a0a8ccf506d604c403183670c8a02ac00595910a720c8c54c8151246a024a0a8c56906b104c6314836b029a5294431877b0fb242b207dc17502f64462050cca901f60282029c6390e3a014c010411d8ad64c1c38e801f00c6124c4a782812105039e65981791a41036e2b59084817f000405bc0c529e9025620c91988013) (ReplayFast.packedGroup 6 0x2408580210e4200ac018814b04ae118c12281d51cb2367404d81671cba15d47314031806215ac390822b06f200240a8810b28ae03bc018938d067e33fc01080d304de095c0ef803f281e4b14045805b04ce094c3d8403f8e4208ac1bc800902a2042ca2b80ef02b6095c9c6833f19fe00840698001078a44b44f580f702ce058c27580bd00be3242018c22b06f24e3419f8cff0012042c0008151078a1c84090803128ae03bca07819f01ee01ec05e814304ae274c0b181872472046a018c72104da4a4c0de402b802e08ac004810b0042034c04940178056005c0f8402b84de018c01f802b0dce09d4004837904561c8402a80bf023a074c99b8cff006215843a588a103de079481d883b21f61c340e785c3051209ac1464031801200c404940558012098c01586e7001200c413782bd225e051c04984190ac2094c87f403f80561b9c13a800900620de41288055111a3b9401f82630ab603f201fc27500aa224c41d88951032074c99b809719fe1c342e1828d090e2704049402b81c2005e1bc806680130de4013827d031e09f4013826f06f207a4004806d025e081c07a8419014a18ac244820f010a0854105802b04364e744418819109e10f43398097052200fc00b8fae8057009c1bc93370056203410942159ab61ba474c8864810b009c07a8207014a083c2e185c9235e082a036c26f00c609bc0f48253089500260138215044a08cc32584190a7618ac244855d0fda2ba440c884f276a48f4ae280970b860a4400492651d2e02140368271050645aa0f4c02706f2542c0ac84d7089e1ae435f82bd0a72153c0f482150466192c24491e483d3038403185b71146213cad3923d03da170c2e4863f0b3607a213ec1e506f2070c040425184de018a07ec26f057a542c8e78e61057a0de499b950b239e094407e91a313e509468d1827c837f0a146744083a79a020a042d19704a2559404241b98aaa081a018c15902163bc406981b8805b0dfc15a8031005a27ec0df93c505e20c2c25782d4851f043c38e81a904f6072a013c669004d031e334921a80df19a4063401b80de006a00ac669002900f601e801a826304c400d415b82b6006a06dc0db0035035e06b801a80a7014c00d40f981f2006a0a8c151003507360e6801a851b1b1c00d41af835e006a020c04100350086010801a80f319a403c411b8236006a0c7c669031d03be077801a850f1c2400d427f8f3e006a13dcc5d0035013e027801a84e71cec00d426b98ae006a134d0390035099e689801a84c71be400d42598cd209fa12bc6930035092e5f1801a8493311400d4247a42a006a122cbd1003508fe334913e846343d400d422f9642006a10fcb9b00350846acb801a8413092400d41fd881e006a0f9d3e3003507ae33492ac83bf0d0400d41d5a286006a0e9cdf7003507464b3801a839709a400d41bd88fe006a051c0a3003506e652f801a836f4f3c00d41b3a9ce006a0d6d4d9003506aea75801a8353261c00d41a59f7a006a0cec94f0035066e484801a832321e400d418d9d52006a0c4d0790035061e827801a82ef421400d4175a0f6006a0b7d01f003505ae7e1801a82973f8400d41438d16006a09ec689003504d6342801a825b1a0c00d41278cfe006a08ec65b0035046632c801a821f195c00d410b8c72006a079c637003503ae319801a818b19a415440bf8546006a05ec68f003502c624c801a80eb124c00d40718d2a006a02cc6910035015e2a98070804f198c0858389004e02c489d83c502320de408892130886486c07980bf0036015c9ab8059010200143ac8ce880b308f40fe85550912132c6e4405786f2484c221827300364f0c3048ec9018a16341228057137e122402481fc804f01d4058811103fe0de408580f3022209cc01380590a9e02f407586f528263fb202cc37902160f1407980270222006c1358059227e44b43ac813d1a4226fc087856b010208d2085c0010cc6042a062c237136a04244d840b1818a02c2085c0c50ec503ce06280f280bf14e4129805f08ad03de1bc805881e7006c80b850104ba0004a7a866316620a5c001913b2022484c22181ff1b81039e002837081cb00143d740d9800a41ca00cc3730031035e8c9811c81a70de40cd40d1800a2672066c21f028502de2c4839280d71c1438c401b819a01ac00d81eb162202dc0138a770aaa01343fc85d3074102de066801b03d61ebc54e406b8036143407981eb0036158403540718a7a01aa033c005034d006e0f58b0d00ce02dc573801b096a2a7200dc093016e019c573801b03d60014009837500e1006e0f5824b003601c6519829d2395019e04980b703d6034c0338a3301a20122033c5670dfa0bd40f58005094a1c7c0a48531085624d426789a7125a051c99a8a9d0556451429c88571e3643c444c87f715fa45341d18067052244ac0e58453089201c2069c1eb000a2c4427f8b0c816f07ac05b809314ee295c519800501a62c442ad804b0efe06da069ca571466159ca1389e101a6009c54e40d383d623bc068c5392ab2068a05bc09314ee034405b8b1081a32b9c0f58005161a03140099225113e1dec777806701a22a74469837f146503461b9826e819b00140f540c7818a004a060c029002502de37f80b6817b0de40a540b180023ea2041c663010502660ff866680af364c6b082c91b41)) (q (ReplayFast.packedGroup 6 0x463148001053e01e42a0872d112e22643be877f0212024c008848910e251cc2be854f07c602244f384a503023f2c08b955d03c210a49eb8032809f0274068404d829e1f12021c0e1007f00fc049828b009a03a40218062809b00b4031804d03260532026c0630c56122427790b4808f31b40d8832d10521a843ef91be808b00141bf806e808321fc732402f83ee25b4106402b97762682012c55b037100861ca811d017e02dc0b7400f8b860c44138400b805a002c01280010dfe00ac001956703864b642a78501001e1f64879802100c600147348db102fe06b2012c02d00161bfc015809d0dfe00ac00183890126001407285550033013441f90f324b5000e00c901703864c1c1c4838d0ad61bfc01586630e3a042c12481a303fe00bc0ad8041227a045c926815f12a60284210806b0626000c01240418e3a309c2f89410805f01745ec808f25de15c200cc56b260e405c0e1838d0cc61c7420d80db00ea0674104819b1f32023411880a3036e10842ca80dd134d002e005802f260e00640e1802d01ca0102005c0190016024a017c019001600b40028045005e011c04a88970efa013c0438a7e809f00bc04a88970efa155487e8a70808f2a145748d5914dd011600c800b005a044402286d1150a03945334045801e298c533804514c9010606b8001071d00660168005202e006419f8cff002601046ce91cd02ca05fc6818d3f1eca398c0ca85751cca11b472c4019805a00fc02380270031011e0168005007e01440238a8501ca3564533804f14dd01460168005002600fc80b8a7f01ca0dd453140478da213d4082809280830cfc67f95148063106c0bb80f316ed00b60f78015805a070c80b88770a0209e46ea80c7002a0a5c110402d8082011c80b86ff04f214040c88eb30062053c028802d0fb901460a78d511baa07940b283690025011e0188041008e07940cc833103e1011e0188041029e0d242aa86ff007e198c38e81490fba011c13c93070ad612a4253838d00a2094c0ff82e51aa64a2c810813516b1014638e87330339011e3ee849d0292053c1a485550dfe198c38e80470a72094c0d980f301522d6447f8f2f01f5011e2aa90a124b5010600081e2807f00242b4800b03b500de000822280631bfc0158092805b41446a8402b801653d2012c0b319ce1392010c005131e024a00ec259047a21d4101401994c2003e0728092801709340e180098ad20024299800b0d7a002436085210d6e014a005cf430013003c80c800f02d6059c004817102e6002c05e812a801f00640b38009001e00640ac85230e3a05b400e8173284e03c40df82852a9e076200ec52503520e3a00cc153003a043c38e810b003100769e6873280331094311400f801e00240ee8ffb0a0a01cca13801d0626435400c8571027a50e40414019801e3fec0398505284e4354189801d021e4a0c18b800903ba1c742918525174e2ee4034828503b2016c6be8da31ada31dc13089da801f0024087871d1fae49c425287a7294203b40d09413001e01cc7d580191c06509c9418bb9050a078493f80eb261a3c14292816702e205cc01083ab03b2016c09e80c31afa35dc6d18d6d18ee30ec7388046801f043c93880090f4e1294a50871d03ae003c012842502b2072c0988123050a04540f0806903b249fc0758403261a01440e3859e804b109438e81a8801f043c93880090f4e1294a098fd703ae050c09e80250ae2022c292953307360762004c02b0a024bbc00480cd26e204dc0a084a51e86159c25295450286049c2b3810f24e21094010800f05024352004c4250012042c01040098a02159c310913d1f96183c08785010ace188493884ad22aa4bbc00481fd00e2014409b8567021e49c438e805d037e295c14740098a02159c25286210a6e14bc0b6810f24e212b48aa92ef0472032c114813b1eea0a146c682cd19fe421c00481be8057043c7eb8500803b1bfc0a5401982921f740304009822a0142001cccf03c1000600093c306f208ac0018027271a042c092814501c603e2001c009000602ac031400384560de40008f5f078a00b499682c7069200640e1801301ce1fcc3ca87f10f4600249e18ca50006032c015812501aa4cdc06240038176000c8708c31003a30ca016c001058e0d241bc80190386004c07387f30f2a00249e1815528da08ac7af861d12ae05840b481c5005607ac7a4402b9da2027c6214019800208ac1bc83c50e42042c00c89fb037900661bc800104564f0c0aa946d1ebe05241e2872100560e5c08f801927ee087a015c37900020f143909337035205140324009885a00049e1815528da2ff411583791ebe0f140048397024a0514019802d03a6070c0ff842d0056254ca6994b51b8100b600093c3078a0de40048145024a08ac7af82b7123a0b1c390834902d230545a88217262e093c0de81290386004c07387f10f460404665400980024f0c0aa946d04560de47af82c7078a1c8400c82bb127a3fec0168009014e05a40b18051182a2d441f582430606093c01881c3199635e400181fb053600dc67b40318e4206f2004c00128da4f0c0aa801906f20024015c42d013100261bc80012786055400c842d28da08ac7af83c50e42059c0b080f1208a4fdc00481c3047e10ca004c22b0e42042c02081af0865000600b822b06f24e3419f8cff0002) (q (ReplayFast.packedGroup 6 0x3400084250e3e06a2002c00d0a72150401240018002000c00780050126039400c4005801a00142ad805700961dfc1d1829102ea018c2a0914d111a2d9c557400f80020034007811900061b440088031007e00540ba821103e6018c2e18487215a224c41d8e21002e34a4049801b2a8600ac06f802c803700340078003002a05d40318011006200fc08c82110b8607cc24380170da242b444b877d0a821c1c2be40178da2018c85688931076388444b877d0a82040c2bd802b0aaa550c0494015801a003c0088031007e000c148823b045e024c29e890f15710046001837f000a00fa007c003000a156c006803f0dce000c00785ed0c621d1c03188a1113e074403a883b0ef6170c55c906b0a7213cc6e0817b0365003e00186d100721ca2001c00f008a00540018203044a117401b4003801a000c02280170a9e0044279800f002a010c450883b003614e40c2801d03a2170c0008026803b000c00a8045001e0044279801703fe006e0068c05106a153c00e80630a761f04392801b1bb612740a3870504fe075c90788c6803b00340d6401b99fe02e2001c01109e6003c02280150006007400d800d10663a4c01e932510fe059c0bf817902fa075c65680b50f4100760228003001e0054101822510660cc4020401b801a154c0da8ed500ea01f2008c0450006003c008801b1baa4c94014801d03c900a6006811900ee02c406a80c9019e3afc123817508023164031401d801a3cbc0cf8e5d02723374165801302fe05ec76681b304a5006e00d89eb003a00040068bbb0066042c1138244803b003400080bf0065006e006818c802300347678ddf007a27aa007c00d001e03e400d801100c603cc0ba841b177600bc6dc401b808a024a008c00d008a003c07c80030086227c7d088af03c5003e0068045002a003c00181d100c6006c083813f028230540088f25044a03fc73088c480230034007804503a2000c02188a50efa004424382530af50046006800f03aa0a1c008821e80370034915801a801f0114001801d001e3a4c00b800d00522d542708ce704d100a60068bfb0016096c1259303025a449401a817f007d003e0148133001d00a6006819f202200f4064818904d2005c30584df09b200ea007c107027e30540148021056a03ec49e919b288e05fc14c800e803b4c94022800303161abc0598107182a011c00e8028808f002c749846d04b501160068425023209ec21280452ac6289c02382791d1d011e006871f03520082022c0150ab6377c2b2850104f23752005c00b1b71010e00a884d002a400c3a591a3239e08643788264804b06b403140038006009201fc003034d00ee001810c8067000c6e7403180060a7a017c003176d00b60018aaa8057000c520402980060e4a010c003072900660018abc802f000c2b6401580060382005c16501810026001800d1f2200846dc4007849a000e0018001001a00240498007005a064c02380fe800f000c00a8003001a002400081e303ce1bf4049810b021e1c740f781f1065a002c11081a9017e053c0cc81c902920dfc0a281ab000e2d6490581bb03fe060c1698d3c8017097400180012982079a001c017260e15ac000800d0012027438e80050016000c0248031071e07240ff81a9044e0dfc6d28343039a1d9a00bc001001a002404e8029000a006400b4029801a00240494019801a00240574017809a0062007c457001d0046305861300b1003e2198062801b00442ad8011001a001400782f31209003e022800d802200340078deb1142227c81d8eff002e1c7c00082850056018c322802f2a0a2684014823720d208b2017cdeb114e1dfc44f8eff040a0904a39834d032e0872015c00f00221d14000839300221d142d6842d091236e411f8e8a8053472c31280e8802f024c008864b1136227c77f8001001a078c92281e4801f0034008800f06ce005c2e181f10b6e1724453877f00520804a39920d04bd00a62db88a70efe3be200bc1f10b6e228441d8016804f03fc6f7822c802f37bc0f2400f802200343a2801703860a14009400d83e200441bf81c30026239c013800d064e0dfc0f789ff03d90036008802706fe070c00988e70b6e228c427800d03de07b415a8323066a018c14886c4801b0044013837f0386004c47385b711461f3400081490e8a170c0ae800f062224f4906802f072a07e481380351ca600a45fd80ad012201fc006402780020bd40fa4011805600440e180270e3a0dfc0098081007e26840e1802b00160bd4013838f1b72031c01a402b81c20114008401d86fe24f2008c0110016000400e8fc100160bd40e4401d8022002c01582f50002010c0e4800b06520da40ab83a1033200743fd85472ab240ec1949391239608d2015c0110002078c005802b00c6286c00286d92422464419488931132272c3e9877f044e47f2015c005001610b40a6864d052e464450c854118f100460708001053e16b403c8011072600ac13b8e9102fe36e2015c42d00550046008802b80020a7c8118941112a213c2d68063015618a403c802b22464f2c2a38487081200cc65d885b24fe11b40b294a5190a044c621402b800216b405586450c520a7c03c8093013a013c3d78555113221c43bf841b090e51cc22d89cb02fe00aa019c0ab0c8a448c2a3803b090e185c32380d9052209540e0846b06b1) (ReplayFast.packedGroup 2 0xe0034000871f084a06a400a80010042000cab18db88007003400a80210002000c00582728007003400a800100061c7c28f80050012042c1254009804200cc011825b02fe007a002c00d0a3e1c7c1428013021605fc12580088007000c002800f0022005600681a5000100460108e90801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34245 : (runProg 6 (evenMask 217) (s34245,get4 s34245 0) p34245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h48 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R Z5304 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6610,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z7572,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R Z5478 u124 124),Z1169,Z1169⟩,⟨(R u103 Z2027 103),(R Z6943 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2897,(R Z7767 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4352,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1370,(R (R Z5777 u42 42) u106 106),Z1370,Z1370⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7245,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z696 78),(R Z4640 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u86 Z1544 86),(R Z6174 u16 16),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7428 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z5353 u42 42) u106 106),Z1018,Z1018⟩,⟨(R u117 Z1907 117),(R Z6686 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z7646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3883,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1211 86),(R (R Z5549 u42 42) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u57 Z2100 57),(R Z7015 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),(R Z7807 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4414,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z5794,Z1391,Z1391⟩,⟨Z2326,(R Z7289 u64 64),Z2326,Z2326⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z811,Z4714,Z811,Z811⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z6302 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨Z2610,(R Z7447 u16 16),Z2610,Z2610⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3760,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1113 86),Z5389,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1952,(R Z6790 u16 16),Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R Z7687 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4222,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),(R (R Z5663 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R (R Z7073 u16 16) u31 31),Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z7837,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4557 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5837,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u48 Z2362 48),(R Z7361 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3208⟩,⟨⟨(R u86 Z897 86),(R (R Z5212 u42 42) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1738 u42 42),Z6362,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,(R Z7471 u16 16),Z2665,Z2665⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5421 u42 42) u106 106),Z1135,Z1135⟩,⟨(R u103 Z2004 103),Z6898,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2845 117),Z7728,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4275 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R (R Z5753 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2233,(R Z7173 u16 16),Z2233,Z2233⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z679 78),(R (R Z4584 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1497,Z5923,Z1497,Z1497⟩,⟨(R u15 Z2417 15),(R Z7405 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3258⟩,⟨⟨Z950,(R (R Z5273 u42 42) u106 106),Z950,Z950⟩,⟨(R u103 Z1802 103),Z6502,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2713 u124 124),(R (R Z7488 u16 16) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z5312,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z6626 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z7584,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,Z5504,Z1178,Z1178⟩,⟨(R u48 Z2044 48),(R Z6970 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2902,(R Z7785 u31 31),Z2902,Z2902⟩⟩,⟨⟨(R Z490 u106 106),Z4362,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,(R (R Z5781 u42 42) u106 106),Z1375,Z1375⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7259 u31 31),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3072⟩,⟨⟨(R u78 Z700 78),Z4680,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1592,Z6206,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7432 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5362,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1914 117),(R Z6716 u16 16),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R (R Z7659 u31 31) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z3935 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1233 u96 96),Z5557,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z7031,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7812,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4475 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),Z5807,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2334,(R Z7296 u16 16),Z2334,Z2334⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z845 65),(R Z4726 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z6316 u16 16) u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z7452 u16 16) u64 64),Z2634,Z2634⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3764,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),Z5396,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1961,(R Z6838 u64 64),Z1961,Z1961⟩,⟨(R u53 Z2807 53),(R Z7696 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4236,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5668 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2217,(R Z7079 u16 16),Z2217,Z2217⟩,⟨(R u121 Z2943 121),(R Z7842 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4566 u42 42) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1447,Z5858,Z1447,Z1447⟩,⟨(R u78 Z2384 78),(R (R Z7369 u31 31) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z905,Z5220,Z905,Z905⟩,⟨Z1761,Z6410,Z1761,Z1761⟩,⟨Z2671,(R Z7476 u16 16),Z2671,Z2671⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1154 u31 31),Z5429,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2010 103),Z6913,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,(R Z7736 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1335,Z1335⟩,⟨Z2237,(R Z7192 u16 16),Z2237,Z2237⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z683 78),(R (R Z4588 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1501 32),Z6014,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u103 Z2441 103),(R (R Z7410 u16 16) u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3263⟩,⟨⟨Z958,Z5277,Z958,Z958⟩,⟨Z1815,(R Z6534 u31 31),Z1815,Z1815⟩,⟨(R Z2717 u124 124),Z7512,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z5319,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z7601 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z5522 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u103 Z2057 103),Z6988,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2906,(R (R Z7793 u31 31) u64 64),Z2906,Z2906⟩⟩,⟨⟨Z517,Z4376,Z517,Z517⟩,⟨Z1381,(R (R Z5785 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2316,(R (R Z7264 u31 31) u64 64),Z2316,Z2316⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z704 78),Z4690,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1601 u96 96),Z6226,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2582,(R Z7436 u16 16),Z2582,Z2582⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R Z5377 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z6747 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2761 53),Z7675,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4200,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),Z5564,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z7038 u16 16),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7825,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4496,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1407 32),Z5813,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2344,(R Z7304 u16 16),Z2344,Z2344⟩,Z3196⟩,⟨⟨Z859,Z5196,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z6330 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R (R Z7456 u16 16) u31 31),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1123 86),Z5407,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1966,(R (R Z6855 u31 31) u64 64),Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R Z7703 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4244 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,Z5686,Z1310,Z1310⟩,⟨Z2222,(R Z7117 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R Z7848 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4572 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u31 31),Z5862,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u48 Z2402 48),(R Z7391 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3242⟩,⟨⟨Z924,(R (R Z5248 u42 42) u106 106),Z924,Z924⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨Z2677,(R Z7480 u16 16),Z2677,Z2677⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R (R Z5464 u42 42) u106 106),Z1158,Z1158⟩,⟨(R u103 Z2014 103),(R Z6933 u16 16),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2883 u64 64),Z7746,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5763 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2241,(R Z7198 u16 16),Z2241,Z2241⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z687 78),Z4604,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z6098 u64 64),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u48 Z2456 48),(R Z7417 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z967,Z5283,Z967,Z967⟩,⟨(R u4 Z1827 4),(R Z6566 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),(R Z7530 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z5328,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z6670 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R Z7622 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3879,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z5545 u42 42) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2066 103),(R Z7003 u31 31),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2910,Z7801,Z2910,Z2910⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4384 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1387,Z5790,Z1387,Z1387⟩,⟨Z2321,Z7283,Z2321,Z2321⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z723 15),(R Z4700 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1605 u79 79),Z6262,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2602,(R Z7441 u16 16),Z2602,Z2602⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3749,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5381 u42 42) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1942,(R Z6782 u16 16),Z1942,Z1942⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7682,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z334,(R (R Z4214 u42 42) u106 106),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z7068 u16 16),Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R Z7832 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4510,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1422,Z5830,Z1422,Z1422⟩,⟨Z2348,(R Z7342 u64 64),Z2348,Z2348⟩,Z3200⟩,⟨⟨Z888,Z5204,Z888,Z888⟩,⟨Z1712,(R (R Z6346 u16 16) u64 64),Z1712,Z1712⟩,⟨Z2660,(R (R (R Z7460 u16 16) u31 31) u64 64),Z2660,Z2660⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1127 86),Z5414,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1973,(R Z6877 u64 64),Z1973,Z1973⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7722 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4252,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R Z5699 u124 124),Z1325,Z1325⟩,⟨Z2226,(R (R Z7144 u31 31) u64 64),Z2226,Z2226⟩,⟨(R u57 Z2953 57),(R Z7852 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,(R Z5867 u124 124),Z1485,Z1485⟩,⟨(R u48 (R u15 Z2408 15) 48),(R Z7399 u16 16),(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,Z3247⟩,⟨⟨Z940,Z5256,Z940,Z940⟩,⟨(R Z1791 u39 39),Z6478,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2698,(R Z7484 u16 16),Z2698,Z2698⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1163,Z1163⟩,⟨(R u103 Z2023 103),(R (R Z6937 u16 16) u31 31),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2893,Z7760,Z2893,Z2893⟩⟩,⟨⟨Z440,Z4314,Z440,Z440⟩,⟨(R Z1363 u31 31),(R (R Z5767 u42 42) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2252,(R Z7226 u64 64),Z2252,Z2252⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z691 78),(R Z4612 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6126,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R Z7422 u16 16) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3319⟩,⟨⟨(R u4 Z973 4),Z5299,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z6598 u31 31) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2727 53),Z7561,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),Z5305,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6614,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z7576,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z5479,Z1172,Z1172⟩,⟨(R u103 Z2028 103),(R Z6944 u16 16),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2898,(R Z7768 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z467 78),Z4356,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1372,(R (R Z5778 u42 42) u106 106),Z1372,Z1372⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7247 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z697 78),Z4644,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1545 78),Z6194,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7429 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6694,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2752 117),Z7650,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1212 86),(R (R Z5550 u42 42) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2102 57),(R Z7021 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z7809,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1392,Z5795,Z1392,Z1392⟩,⟨Z2328,(R Z7291 u64 64),Z2328,Z2328⟩,Z3158⟩,⟨⟨(R u1 Z814 1),Z4718,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z6306 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨Z2611,(R Z7448 u16 16),Z2611,Z2611⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3761,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1114 86),Z5393,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1954,(R (R Z6792 u16 16) u64 64),Z1954,Z1954⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7688 u31 31),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4224,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z5664 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,(R Z7076 u16 16),Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z7838,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4558 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1444 u124 124),(R Z5854 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z7364 u31 31),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3209⟩,⟨⟨Z899,Z5213,Z899,Z899⟩,⟨Z1741,Z6370,Z1741,Z1741⟩,⟨Z2666,(R (R Z7473 u16 16) u64 64),Z2666,Z2666⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1136,Z5422,Z1136,Z1136⟩,⟨(R u103 Z2005 103),(R Z6900 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7729 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4276 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1331,(R (R Z5755 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2234,Z7184,Z2234,Z2234⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u78 Z680 78),(R (R Z4585 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,(R Z5970 u16 16),Z1498,Z1498⟩,⟨(R u15 Z2420 15),(R Z7406 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3259⟩,⟨⟨Z952,(R (R (R Z5274 u42 42) u106 106) u124 124),Z952,Z952⟩,⟨(R u103 Z1803 103),Z6518,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2714 u124 124),(R Z7500 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z5313,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6634,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z7586,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R Z5506 u124 124),Z1179,Z1179⟩,⟨(R u48 Z2045 48),Z6979,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2903,(R (R Z7786 u31 31) u64 64),Z2903,Z2903⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨Z1376,(R (R Z5782 u42 42) u106 106),Z1376,Z1376⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7260 u31 31),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z701 78),(R Z4682 u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1594,Z6214,Z1594,Z1594⟩,⟨Z2560,(R (R Z7433 u16 16) u64 64),Z2560,Z2560⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5373 u42 42) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1917 117),(R Z6730 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z7666 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4190,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1235,Z5558,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7033 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7814 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4476 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R Z5808 u124 124),Z1398,Z1398⟩,⟨Z2336,(R (R Z7298 u16 16) u31 31),Z2336,Z2336⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z849 65),(R Z4728 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z6318 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R (R Z7453 u16 16) u31 31),Z2635,Z2635⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),Z5403,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1963,Z6842,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z7699 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4238,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1300,Z1300⟩,⟨Z2219,(R (R Z7081 u16 16) u64 64),Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z7843,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4567 u42 42) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1453,Z5859,Z1453,Z1453⟩,⟨(R u78 Z2394 78),Z7374,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u86 Z908 86),(R (R Z5225 u42 42) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1762 u106 106),(R Z6414 u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,(R Z7477 u16 16),Z2673,Z2673⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3831,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1155 u31 31),(R (R Z5444 u42 42) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2011 103),(R Z6916 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2878,(R Z7738 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z5759 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2238,(R (R Z7193 u16 16) u31 31),Z2238,Z2238⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z684 78),Z4592,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1504 32),(R Z6026 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u103 Z2444 103),(R Z7412 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3292⟩,⟨⟨Z961,Z5280,Z961,Z961⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R Z2718 u124 124),(R Z7513 u31 31),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z5323,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z6650 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R (R Z7604 u31 31) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1187 32),(R Z5529 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u103 Z2059 103),(R Z6991 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2907,(R (R Z7795 u31 31) u64 64),Z2907,Z2907⟩⟩,⟨⟨Z522,(R (R Z4381 u42 42) u106 106),Z522,Z522⟩,⟨Z1384,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1384,Z1384⟩,⟨Z2318,Z7274,Z2318,Z2318⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z716 15),Z4692,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6230 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2585,(R Z7438 u16 16),Z2585,Z2585⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z5378 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,(R Z6763 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2780 117),(R Z7677 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4206,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1253 57),(R Z5574 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,(R Z7052 u64 64),Z2191,Z2191⟩,⟨(R u121 Z2931 121),(R Z7826 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4498,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1412 32),(R Z5814 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2345,(R Z7305 u16 16),Z2345,Z2345⟩,Z3197⟩,⟨⟨Z864,(R (R Z5198 u42 42) u106 106),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z6334 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R (R Z7457 u16 16) u31 31),Z2648,Z2648⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1124 86),Z5408,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1968,(R Z6862 u64 64),Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R (R Z7704 u31 31) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4246,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5693,Z1316,Z1316⟩,⟨Z2223,(R Z7119 u31 31),Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z7849,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4574 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u31 31),Z5864,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u48 Z2404 48),Z7392,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3243⟩,⟨⟨Z928,Z5249,Z928,Z928⟩,⟨Z1773,(R Z6446 u64 64),Z1773,Z1773⟩,⟨Z2680,(R Z7481 u16 16),Z2680,Z2680⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R (R Z5465 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2016 103),(R Z6934 u16 16),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2885 u64 64),(R Z7747 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4308,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z5764 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2242,(R Z7199 u16 16),Z2242,Z2242⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z688 78),Z4606,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 Z1531 86),(R Z6100 u64 64),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u48 Z2459 48),(R Z7418 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z968,(R Z5289 u124 124),Z968,Z968⟩,⟨(R u4 Z1828 4),(R Z6568 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z7551 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5330 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6674,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2748 117),(R Z7626 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5546 u42 42) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u112 112),(R Z7004 u31 31),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2911,(R Z7802 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z541 u79 79),Z4398,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1388,Z5791,Z1388,Z1388⟩,⟨Z2322,Z7284,Z2322,Z2322⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),Z4704,(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨(R u32 Z1617 32),Z6278,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2607,(R Z7442 u16 16),Z2607,Z2607⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1104 86),Z5382,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1945,(R Z6783 u16 16),Z1945,Z1945⟩,⟨(R u117 Z2784 117),Z7683,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4215 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5584 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z7070 u16 16),Z2198,Z2198⟩,⟨(R u121 Z2936 121),Z7834,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4512,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1423,Z5833,Z1423,Z1423⟩,⟨(R u48 Z2350 48),(R Z7344 u31 31),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3205⟩,⟨⟨(R u86 Z891 86),Z5206,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1718,(R (R Z6348 u16 16) u64 64),Z1718,Z1718⟩,⟨Z2661,(R Z7464 u16 16),Z2661,Z2661⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1128 86),(R Z5415 u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1974,(R Z6880 u64 64),Z1974,Z1974⟩,⟨(R u117 Z2836 117),Z7724,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨Z1327,(R Z5705 u124 124),Z1327,Z1327⟩,⟨Z2228,Z7164,Z2228,Z2228⟩,(R u57 Z2955 57)⟩,⟨⟨Z644,(R (R (R Z4580 u42 42) u106 106) u124 124),Z644,Z644⟩,⟨Z1487,Z5868,Z1487,Z1487⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z7400 u16 16),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,Z3255⟩,⟨⟨Z941,(R (R Z5268 u42 42) u106 106),Z941,Z941⟩,⟨(R u103 Z1792 103),(R Z6492 u64 64),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2699,(R (R Z7485 u16 16) u64 64),Z2699,Z2699⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,(R (R Z5471 u42 42) u106 106),Z1164,Z1164⟩,⟨(R u103 Z2024 103),(R Z6940 u16 16),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2894,(R Z7762 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4330 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1364 u31 31),(R (R Z5774 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u48 Z2259 48),(R Z7237 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z692 78),Z4616,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 Z1535 86),Z6130,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z7423 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3331⟩,⟨⟨(R u4 Z976 4),(R Z5300 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z6600 u31 31) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z7562,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z5308,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z6618,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z7577 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5485 u124 124),Z1176,Z1176⟩,⟨(R u103 Z2029 103),(R (R Z6945 u16 16) u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2899,(R (R Z7775 u31 31) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z472 78),(R Z4358 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,(R (R Z5779 u42 42) u106 106),Z1373,Z1373⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7255,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z698 78),Z4648,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6198 u31 31),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7430 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z5359,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6698 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2753,(R Z7651 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z264 86),Z3885,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1221 86),Z5555,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2121 121),(R Z7026 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z7810,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4473 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,(R Z5804 u124 124),Z1393,Z1393⟩,⟨Z2330,(R Z7292 u64 64),Z2330,Z2330⟩,Z3175⟩,⟨⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z6310 u16 16),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨Z2613,(R Z7449 u16 16),Z2613,Z2613⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u86 Z1115 86),(R Z5394 u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1957,(R Z6817 u64 64),Z1957,Z1957⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7692,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5666 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R Z7077 u16 16),Z2215,Z2215⟩,⟨(R u121 Z2941 121),(R Z7839 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R (R Z4559 u42 42) u106 106),Z595,Z595⟩,⟨(R (R Z1445 u96 96) u124 124),Z5855,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2382,(R Z7365 u31 31),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R u86 Z901 86),Z5217,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1744,Z6386,Z1744,Z1744⟩,⟨Z2667,(R Z7474 u16 16),Z2667,Z2667⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1151 u31 31),Z5423,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2007 103),(R Z6902 u16 16),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2847 117),(R Z7731 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1332,(R (R Z5756 u42 42) u106 106),Z1332,Z1332⟩,⟨Z2235,(R Z7190 u16 16),Z2235,Z2235⟩,Z2999⟩,⟨⟨(R u78 Z681 78),(R (R Z4586 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,(R Z5994 u31 31),Z1499,Z1499⟩,⟨(R u103 Z2438 103),(R Z7407 u16 16),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3260⟩,⟨⟨Z954,(R (R Z5275 u42 42) u106 106),Z954,Z954⟩,⟨Z1805,(R Z6529 u64 64),Z1805,Z1805⟩,⟨Z2715,Z7506,Z2715,Z2715⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z5315,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z6638,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7587 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R Z5507 u124 124),Z1180,Z1180⟩,⟨(R u48 Z2050 48),(R Z6981 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2904,(R Z7788 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z505 15),Z4366,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1377,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1377,Z1377⟩,⟨Z2295,(R Z7261 u31 31),Z2295,Z2295⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z702 78),(R Z4683 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1597,Z6218,Z1597,Z1597⟩,⟨Z2576,(R Z7434 u16 16),Z2576,Z2576⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5374 u42 42) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1924,(R Z6733 u16 16),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z7672 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4196,Z281,Z281⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7035 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7817 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4478,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1401 32),Z5809,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2339,(R Z7301 u16 16),Z2339,Z2339⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z851 65),Z4730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z6322 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R (R Z7454 u16 16) u31 31),Z2639,Z2639⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),Z5404,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1964,Z6846,Z1964,Z1964⟩,⟨(R u53 Z2810 53),(R Z7700 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4240,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5670 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2220,Z7087,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R Z7845 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4568 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1469 u31 31),(R Z5860 u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7387 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z914,Z5231,Z914,Z914⟩,⟨(R Z1763 u106 106),Z6418,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2674,(R (R Z7478 u16 16) u64 64),Z2674,Z2674⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,Z5446,Z1156,Z1156⟩,⟨(R u103 Z2012 103),(R Z6917 u16 16),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2880 u64 64),(R (R Z7740 u31 31) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5760 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2239,(R Z7196 u16 16),Z2239,Z2239⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z685 78),Z4598,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1507,(R Z6042 u16 16),Z1507,Z1507⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7413 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z964,Z5281,Z964,Z964⟩,⟨(R u4 Z1822 4),Z6554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z7518,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z5325,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,Z6658,Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R Z7611 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3877,Z225,Z225⟩,⟨(R u32 Z1190 32),(R (R Z5542 u42 42) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u103 Z2060 103),Z6999,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2908,(R (R Z7796 u31 31) u64 64),Z2908,Z2908⟩⟩,⟨⟨Z529,(R (R Z4382 u42 42) u106 106),Z529,Z529⟩,⟨Z1385,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1385,Z1385⟩,⟨Z2319,(R Z7277 u64 64),Z2319,Z2319⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z718 15),Z4696,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6234 u16 16),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2600,(R Z7439 u16 16),Z2600,Z2600⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z6770 u31 31),Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z7679,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4208,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1265 121),Z5575,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2193,(R Z7053 u16 16),Z2193,Z2193⟩,⟨(R u121 Z2932 121),Z7827,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4502 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),Z5816,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2346,(R (R Z7306 u16 16) u64 64),Z2346,Z2346⟩,Z3198⟩,⟨⟨(R Z885 u22 22),Z5200,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1703 65),(R Z6338 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R (R Z7458 u16 16) u31 31),Z2649,Z2649⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),Z5410,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1971,(R Z6868 u64 64),Z1971,Z1971⟩,⟨(R u117 Z2833 117),(R Z7711 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4248,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,Z5694,Z1317,Z1317⟩,⟨Z2224,(R Z7127 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z7850 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4576 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1474,Z5865,Z1474,Z1474⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z7394 u64 64),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,Z3244⟩,⟨⟨Z935,Z5250,Z935,Z935⟩,⟨(R Z1787 u39 39),Z6450,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2681,(R (R Z7482 u16 16) u64 64),Z2681,Z2681⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3840,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R (R Z5467 u42 42) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2018 103),(R Z6935 u16 16),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2891,(R Z7753 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z7200 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z689 78),Z4608,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),(R Z6110 u16 16),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2465 48),(R Z7420 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z969,Z5290,Z969,Z969⟩,⟨(R u4 Z1831 4),(R Z6570 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7555,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z5338,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z6678,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3881,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z5547 u42 42) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2083,(R Z7006 u31 31),Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7803,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z543,Z4406,Z543,Z543⟩,⟨Z1389,Z5792,Z1389,Z1389⟩,⟨Z2323,(R Z7286 u64 64),Z2323,Z2323⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),Z4706,(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z6294 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨Z2608,(R (R Z7443 u16 16) u64 64),Z2608,Z2608⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),Z5385,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1948,(R (R Z6784 u16 16) u31 31),Z1948,Z1948⟩,⟨(R u117 Z2785 117),(R Z7684 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4218,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),(R Z5585 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z7071 u16 16),Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7835,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4554 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1441 u96 96),Z5834,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u48 Z2351 48),Z7349,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3206⟩,⟨⟨Z892,Z5207,Z892,Z892⟩,⟨Z1724,Z6354,Z1724,Z1724⟩,⟨Z2662,(R Z7465 u16 16),Z2662,Z2662⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R Z5416 u124 124),Z1129,Z1129⟩,⟨Z1975,(R Z6882 u64 64),Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z7726 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4258,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5706 u124 124),Z1328,Z1328⟩,⟨Z2230,(R Z7166 u64 64),Z2230,Z2230⟩,(R u121 Z2977 121)⟩,⟨⟨Z645,(R (R Z4582 u42 42) u106 106),Z645,Z645⟩,⟨Z1495,(R Z5869 u124 124),Z1495,Z1495⟩,⟨Z2413,(R Z7401 u16 16),Z2413,Z2413⟩,Z3256⟩,⟨⟨Z942,(R (R Z5269 u42 42) u106 106),Z942,Z942⟩,⟨(R u103 Z1796 103),Z6494,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2704,(R Z7486 u16 16),Z2704,Z2704⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R (R Z5472 u42 42) u106 106),Z1165,Z1165⟩,⟨(R u103 Z2025 103),(R Z6941 u16 16),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2895,(R Z7765 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4332 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1367 u31 31),(R (R Z5775 u42 42) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u48 Z2261 48),(R Z7239 u31 31),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z693 78),Z4632,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1536 78),Z6138,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z7424 u16 16),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3337⟩,⟨⟨(R u4 Z978 4),Z5301,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6602,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7566 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z5310 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6622,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z7583,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3864,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,Z5495,Z1177,Z1177⟩,⟨Z2030,(R Z6958 u64 64),Z2030,Z2030⟩,⟨Z2901,(R Z7783 u31 31),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z478 78),(R Z4360 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1374,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1374,Z1374⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7256 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3062⟩,⟨⟨(R u78 Z699 78),Z4676,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1590,Z6202,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7431 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5360 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6710 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2754 53),(R Z7654 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3886,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1224 86),(R Z5556 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2123 121),(R Z7030 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7811 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4474 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5806,Z1394,Z1394⟩,⟨Z2332,(R Z7295 u16 16),Z2332,Z2332⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z843 65),(R Z4722 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z6314 u16 16) u31 31),Z1659,Z1659⟩,⟨Z2623,(R Z7450 u16 16),Z2623,Z2623⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),Z5395,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1959,(R Z6828 u64 64),Z1959,Z1959⟩,⟨Z2806,Z7693,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R (R Z5667 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2216,(R Z7078 u16 16),Z2216,Z2216⟩,⟨(R u121 Z2942 121),(R Z7841 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R (R Z4560 u42 42) u106 106),Z599,Z599⟩,⟨(R (R Z1446 u96 96) u124 124),Z5856,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u78 Z2383 78),(R Z7367 u31 31),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u86 Z903 86),(R Z5219 u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1760 u106 106),(R Z6398 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,(R Z7475 u16 16),Z2668,Z2668⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1153 u31 31),(R Z5428 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2008 103),Z6904,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7732 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4282,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,(R (R Z5757 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2236,(R Z7191 u16 16),Z2236,Z2236⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z682 78),(R (R Z4587 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨Z2439,(R Z7408 u16 16),Z2439,Z2439⟩,Z3261⟩,⟨⟨Z956,(R (R Z5276 u42 42) u106 106),Z956,Z956⟩,⟨(R u103 Z1808 103),(R Z6530 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2716 u124 124),(R Z7511 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z5317 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z6642,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z7596 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨(R Z2053 u39 39),(R Z6983 u31 31),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2905,(R (R Z7790 u31 31) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z512 15),Z4368,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1379,(R (R Z5784 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2302,(R Z7262 u31 31),Z2302,Z2302⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z703 78),(R Z4684 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6222,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2581,(R (R Z7435 u16 16) u31 31),Z2581,Z2581⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z5376 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z6740,Z1925,Z1925⟩,⟨(R u53 Z2759 53),Z7674,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4198,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1242 57),(R Z5563 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R Z7036 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z7823,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4484,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1403,(R Z5811 u124 124),Z1403,Z1403⟩,⟨Z2342,(R Z7303 u16 16),Z2342,Z2342⟩,Z3183⟩,⟨⟨(R u65 Z854 65),Z4732,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z6326 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z7455 u16 16) u31 31),Z2646,Z2646⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5405 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1965,(R Z6847 u64 64),Z1965,Z1965⟩,⟨(R u53 Z2817 53),(R Z7701 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4242 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5671 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2221,(R Z7094 u64 64),Z2221,Z2221⟩,⟨Z2946,(R Z7847 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4570 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1470 u31 31),(R Z5861 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2401,Z7389,Z2401,Z2401⟩,(R Z3237 u31 31)⟩,⟨⟨Z917,Z5234,Z917,Z917⟩,⟨(R Z1764 u106 106),Z6422,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2675,(R Z7479 u16 16),Z2675,Z2675⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R Z5451 u124 124),Z1157,Z1157⟩,⟨(R u103 Z2013 103),Z6928,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2881 u64 64),Z7744,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5762 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2240,(R Z7197 u16 16),Z2240,Z2240⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z686 78),Z4600,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1513 32),Z6070,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2455 48),(R (R Z7414 u16 16) u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z966,(R Z5282 u124 124),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z6565 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R Z7521 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5326,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6666,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7621,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3878,Z228,Z228⟩,⟨(R u32 Z1191 32),(R (R Z5543 u42 42) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2062 103),(R Z7000 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2909,Z7797,Z2909,Z2909⟩⟩,⟨⟨Z535,(R (R Z4383 u42 42) u106 106),Z535,Z535⟩,⟨Z1386,(R (R Z5788 u42 42) u106 106),Z1386,Z1386⟩,⟨Z2320,(R Z7282 u64 64),Z2320,Z2320⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z720 15),(R Z4698 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6258 u31 31),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2601,(R Z7440 u16 16),Z2601,Z2601⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5380 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6776,Z1939,Z1939⟩,⟨(R u117 Z2782 117),(R Z7681 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4213 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z7059 u31 31),Z2194,Z2194⟩,⟨(R u121 Z2933 121),(R Z7829 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4508,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,(R Z5825 u124 124),Z1418,Z1418⟩,⟨Z2347,Z7340,Z2347,Z2347⟩,Z3199⟩,⟨⟨(R Z887 u22 22),Z5202,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1706,(R Z6342 u16 16),Z1706,Z1706⟩,⟨Z2659,(R (R Z7459 u16 16) u31 31),Z2659,Z2659⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1126 86),Z5411,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1972,(R Z6873 u64 64),Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z7720,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4250,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R Z5695 u124 124),Z1322,Z1322⟩,⟨Z2225,(R Z7136 u64 64),Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R Z7851 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,(R Z5866 u124 124),Z1476,Z1476⟩,⟨(R u48 Z2407 48),(R Z7396 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3246⟩,⟨⟨Z938,(R Z5255 u124 124),Z938,Z938⟩,⟨(R Z1790 u39 39),Z6462,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2693,(R Z7483 u16 16),Z2693,Z2693⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3841,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R (R Z5469 u42 42) u106 106),Z1162,Z1162⟩,⟨(R u103 Z2021 103),(R Z6936 u16 16),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2892,(R Z7758 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z436,Z4312,Z436,Z436⟩,⟨Z1349,(R (R Z5766 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2250,(R (R Z7201 u16 16) u64 64),Z2250,Z2250⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z690 78),(R Z4610 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1533,Z6114,Z1533,Z1533⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7421 u16 16),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3317⟩,⟨⟨Z970,Z5298,Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z6594 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z7560 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z5339,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),(R Z7642 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3882,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1209 86),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2095 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7806,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4410 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,(R Z5793 u124 124),Z1390,Z1390⟩,⟨Z2325,Z7287,Z2325,Z2325⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4708,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6298 u16 16),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2609,(R (R Z7444 u16 16) u31 31),Z2609,Z2609⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1108 86),Z5386,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1951,(R Z6787 u16 16),Z1951,Z1951⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7686 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4220,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),Z5586,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z7072 u16 16),Z2210,Z2210⟩,⟨(R u121 Z2938 121),(R Z7836 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4556 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5835 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2356,(R Z7352 u64 64),Z2356,Z2356⟩,Z3207⟩,⟨⟨(R u86 Z895 86),Z5210,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1734 u42 42),Z6358,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2663,(R (R Z7467 u16 16) u64 64),Z2663,Z2663⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1130,Z5417,Z1130,Z1130⟩,⟨Z1976,(R Z6886 u16 16),Z1976,Z1976⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7727,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4274 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5707,Z1329,Z1329⟩,⟨Z2232,(R Z7171 u64 64),Z2232,Z2232⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z651 u79 79),(R (R Z4583 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1496,(R Z5872 u124 124),Z1496,Z1496⟩,⟨(R u15 Z2414 15),(R (R Z7402 u16 16) u31 31),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3257⟩,⟨⟨Z948,(R (R Z5271 u42 42) u106 106),Z948,Z948⟩,⟨Z1799,(R Z6498 u31 31),Z1799,Z1799⟩,⟨Z2705,(R (R Z7487 u16 16) u64 64),Z2705,Z2705⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,Z5473,Z1167,Z1167⟩,⟨(R u103 Z2026 103),(R Z6942 u16 16),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2896,Z7766,Z2896,Z2896⟩⟩,⟨⟨(R Z464 u42 42),Z4346,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1368,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1368,Z1368⟩,⟨(R Z2266 u42 42),Z7244,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z694 78),(R Z4638 u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6154,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7425 u16 16) u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3339⟩,⟨⟨(R u4 Z980 4),Z5303,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6606,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z7567,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34245 ok34245)
