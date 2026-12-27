import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s29421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 483371) (lf 981879284820557868) (lf 483371) (lf 483371)) (node (lf 130305886822541) (lf 1044959921273897028) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1153035864822644772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 837764097616855084) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 8855419052257054507084) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 5903624714399380570126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 140750106329148) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1080983766262743130) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 1022421578413490188) (lf 8389107757) (lf 8389107757)) (node (lf 6376005665) (lf 120958628298772) (lf 6376005665) (lf 6376005665)) (node (lf 3195139) (lf 1153035866970128452) (lf 3195139) (lf 3195139))) (node (node (lf 14832607373) (lf 131955086458956) (lf 14832607373) (lf 14832607373)) (node (lf 15503794375) (lf 1022424878559035428) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110232232) (lf 7674638256163890004000) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 9371864823832450269238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945543) (lf 124809469722718) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419314353) (lf 1044936279760633894) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 100064618512438) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 9298185947122674466894) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966907031) (lf 6936768483318561112078) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988130267224) (lf 140751448506448) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10268893331) (lf 1135033558995271782) (lf 10268893331) (lf 10268893331)) (node (lf 8523341879) (lf 1022405086275698708) (lf 8523341879) (lf 8523341879)) (node (lf 59930430971941) (lf 828750302432985110) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 1044956074325377112) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 983124) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 1044959919260631078) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7674692299359418548256) (lf 1941707) (lf 1941707)) (lf 3342663))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 918836586618650682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465229) (lf 6936696424625011425292) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 140749837828144) (lf 811059) (lf 811059))) (node (node (lf 113259295359110) (lf 102263507845178) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 139646433427540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564262040) (lf 7674701296663068655630) (lf 14564262040) (lf 14564262040)) (node (lf 141304224719037) (lf 990899682778054716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416393365) (lf 125355869110316) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7674701301061115166742) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 6912663591) (lf 138553901154406) (lf 6912663591) (lf 6912663591)) (node (lf 6107521091) (lf 103366442049596) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 8560172043696106668064) (lf 7315693613) (lf 7315693613)) (lf 3211609))) (node (node (node (lf 79791760605869320014184452) (lf 14630838362) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030833321) (lf 9371972912422530613306) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118928) (lf 936849886958714892) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9224480056518695862450) (lf 990906279042613296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1026933973798649934) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 9372081021903331885156) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 828750302298767380) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953151) (lf 7969930293024530235454) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 981886983751221386) (lf 139650191573046) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681079912863791333380) (lf 1022413883174158368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1153025968546758682) (lf 66528037642343) (lf 66528037642343)) (lf 3391797)) (node (node (lf 11879653543) (lf 8855274919476792344620) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022431477239513148) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 6936768495413189017636) (lf 8523751535) (lf 8523751535)) (lf 3391845)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 12550774955) (lf 9371981911925203976236) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 124809335324742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 140752253648932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812062219) (lf 1026915281966759980) (lf 1812062219) (lf 1812062219)) (node (lf 4094058517) (lf 8855464088253328293964) (lf 4094058517) (lf 4094058517)) (node (lf 14564352199) (lf 6051252710184853962766) (lf 14564352199) (lf 14564352199)) (node (lf 7986798647) (lf 120959031246910) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1035953267547095140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 124809334849548) (lf 16980091067) (lf 16980091067)) (node (lf 193520355377184) (lf 7010609506107596963860) (lf 193520355377184) (lf 193520355377184)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853200012) (lf 13825114190) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15503843527) (lf 1022439172210409508) (lf 15503843527) (lf 15503843527)) (node (lf 893003) (lf 846777895753318432) (lf 893003) (lf 893003)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 100063611879478) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945487) (lf 140752723886174) (lf 122609573945487) (lf 122609573945487)) (node (lf 9445818464107210014896) (lf 1153025969352065062) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887797121270329483268) (lf 100064618807350) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107859607) (lf 9371981930616901648462) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878626533526) (lf 846777894545358862) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1007675) (lf 140751985377368) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 138547525812344) (lf 1253401) (lf 1253401)) (node (lf 139650796044470) (lf 1022420479438716948) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 7674566193072293806102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 140752388325470) (lf 3244303) (lf 3244303))) (node (node (lf 3020234789) (lf 126458467762266) (lf 3020234789) (lf 3020234789)) (node (lf 15638012103) (lf 1130506872374657072) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1153024869437767712) (lf 1958059) (lf 1958059)) (lf 3457357))) (node (node (node (lf 581639) (lf 12483338298) (lf 581639) (lf 581639)) (node (lf 2886000655) (lf 927843785873408058) (lf 2886000655) (lf 2886000655)) (node (lf 7583965257) (lf 7674566187574735667212) (lf 7583965257) (lf 7583965257)) (node (lf 2007267) (lf 7674692308155511570480) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 1144016568389681159) (lf 3288473615) (lf 3288473615)) (node (lf 12416630936) (lf 9371972930014716657754) (lf 12416630936) (lf 12416630936)) (node (lf 12765696389844703002650) (lf 8191291195521168441358) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345131228) (lf 990906279847919676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139161) (lf 138550008840236) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 1022405086678351898) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 1153035863883120662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359011)) (node (node (lf 819747502366670982) (lf 139654083887216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698520779) (lf 124809066774616) (lf 14698520779) (lf 14698520779)) (node (lf 16175177957) (lf 1153035864554209312) (lf 16175177957) (lf 16175177957)) (lf 3440987))) (node (node (node (lf 1646727) (lf 16107217008) (lf 1646727) (lf 1646727)) (node (lf 1080961228892078224) (lf 1144016568390189114) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 140749837533196) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 999920075367235632) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027071633) (lf 1135020364855738446) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150619963546) (lf 1144040757646000230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 7969714097152671875092) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 990910678028714046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832378011) (lf 119859250413626) (lf 14832378011) (lf 14832378011)) (node (lf 125907840344261) (lf 1022424878290599968) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 828752502127362080) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 12416524453) (lf 7600977387255553949740) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 1044959920737026108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 936849888569327652) (lf 7449927759) (lf 7449927759)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837764100167843978) (lf 9372080991117006307372) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232238784583) (lf 124809335406672) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419363537) (lf 1153018272770555942) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476770955) (lf 94566926450732) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460931465236) (lf 1035940072535146572) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 14967054487) (lf 7010483402019495477262) (lf 14967054487) (lf 14967054487)) (node (lf 2023655) (lf 120959433900100) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 125353252028516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341815) (lf 1022405085873045518) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1153030366190682132) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 8560262142076933308496) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 131955220676686) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 124806919143462) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 972878685319921696) (lf 909387) (lf 909387)) (lf 3195205))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 9371927874227233570870) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 7674485122781442850828) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 846777896827060272) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758505101) (lf 927843786880041018) (lf 13758505101) (lf 13758505101)) (node (lf 105015642841239) (lf 1080989262411497556) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568218308758) (lf 972878684111962126) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056379) (lf 140752388030558) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 1144052852273938439) (lf 2214797333) (lf 2214797333)) (node (lf 4228358177) (lf 1022435872601735188) (lf 4228358177) (lf 4228358177)) (node (lf 134705812644005) (lf 6936768487716607623190) (lf 134705812644005) (lf 134705812644005)) (lf 3195157)) (node (node (lf 125905692565667) (lf 139652607492186) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 120958091026480) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 7969849211738563002400) (lf 1663147) (lf 1663147)) (lf 3244369))) (node (node (node (lf 1630343) (lf 13825515598) (lf 1630343) (lf 1630343)) (node (lf 11142328850567661961230) (lf 1144016568389894202) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 132505178595533) (lf 7010501415318493364236) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 8560136023695180660784) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 112159246712908) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9372081016405773746266) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 999920073085534222) (lf 122610379350171) (lf 122610379350171)) (node (lf 9335178535360133824700) (lf 8191327249606954909756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 50031738707979) (lf 113261912113206) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 1022424877887946778) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 6936696432321592819738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391789)) (node (node (lf 1384489) (lf 6863008545114027376684) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 122058139525214) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 999920074293493792) (lf 16980484325) (lf 16980484325)) (lf 3318163))) (node (node (node (lf 1646725) (lf 983047) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 8855365009061525962828) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8191237151226128269324) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 1153049059767681072) (lf 1024117) (lf 1024117))) (node (node (lf 1812111379) (lf 126452897726548) (lf 1812111379) (lf 1812111379)) (node (lf 499771) (lf 1144052852273938552) (lf 499771) (lf 499771)) (node (lf 69825364451407) (lf 828752501322055700) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304359002353) (lf 1153043563148984382) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832607387) (lf 12483231802) (lf 14832607387) (lf 14832607387)) (node (lf 1026932878448541828) (lf 124809335013408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 7969732118148251156512) (lf 132506789404873) (lf 132506789404873)) (lf 3522871)) (node (node (lf 15637881001) (lf 8486430109994477797420) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022431477373730878) (lf 114912724082829) (lf 114912724082829)) (node (lf 909391) (lf 1044936279626416164) (lf 909391) (lf 909391)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 837769594302578742) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028197523471) (lf 124809335472216) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347153) (lf 936849888703545382) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 1144008871808172039) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 1144026463994839116) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 828752500919402510) (lf 14967005383) (lf 14967005383)) (node (lf 13872496543863466164312) (lf 140750777417798) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256632912558071889926) (lf 1080990363466727526) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8523341879) (lf 1022431474152505358) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 1153040261795479572) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 140752254009424) (lf 3326217) (lf 3326217))) (node (node (lf 87650737709102135901454371) (lf 14630469716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286981) (lf 1022425978204897318) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 140749837697056) (lf 614443) (lf 614443)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486564) (lf 1144014369366933558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 8191029985643268849676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 972878686393663536) (lf 974947) (lf 974947))) (node (node (lf 9961593089371192508422) (lf 102263641767994) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7010591510958326464662) (lf 126451891093588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 140749837549582) (lf 5973385241) (lf 5973385241)) (node (lf 1711436586065756220) (lf 7969849227131725791292) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780631) (lf 112161729380396) (lf 10805780631) (lf 10805780631)) (node (lf 175926021685280) (lf 140752723279892) (lf 175926021685280) (lf 175926021685280)) (node (lf 9003074085041039229092) (lf 999900282413105174) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211543)) (node (node (lf 1026915284114751620) (lf 138553766936676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 140752723509296) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7305793446681575456800) (lf 7584194637) (lf 7584194637)) (lf 3424597))) (node (node (node (lf 598033) (lf 1089620) (lf 598033) (lf 598033)) (node (lf 925745) (lf 9371927876426256826426) (lf 925745) (lf 925745)) (node (lf 132505178579089) (lf 7674638245168773726220) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 1153025970023153712) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 1144026463994478599) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 9298240002412830916708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029609626) (lf 7969669061156398088212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902398014) (lf 1153043563014766652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698111123) (lf 126456051843126) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 1022439171539320858) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 140749837647898) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359023)) (node (node (lf 3288670245) (lf 8412535047308448284716) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 17181376635) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 1153043561135718432) (lf 16980484269) (lf 16980484269)) (lf 3473761))) (node (node (node (lf 1384601) (lf 16912539772) (lf 1384601) (lf 1384601)) (node (lf 417811) (lf 1035940071327039564) (lf 417811) (lf 417811)) (node (lf 48933972369429) (lf 8191327223218675843084) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 972880885953790012) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 138547525812308) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 1022407284762116108) (lf 8389107771) (lf 8389107771)) (node (lf 17114587343) (lf 1153018271562596372) (lf 17114587343) (lf 17114587343)) (node (lf 141304291885296) (lf 1153030369411907652) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14832377997) (lf 13690896460) (lf 14832377997) (lf 14832377997)) (node (lf 98531217785703672605851654) (lf 1022408385884373028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 8191102054232423186464) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473723)) (node (node (lf 3020251171) (lf 94566053740588) (lf 3020251171) (lf 3020251171)) (node (lf 114912724033677) (lf 1022431477776384068) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 990895283120865316) (lf 17114718439) (lf 17114718439)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 352267) (lf 9371927868729675431980) (lf 352267) (lf 352267)) (node (lf 8707854109071898132676) (lf 140752723673156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 990910676283883556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 927836086473162759) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 981896877006602316) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 1153002877996924942) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 891817192172601406) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 119855828107354) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 1022424876948422668) (lf 8389107757) (lf 8389107757)) (node (lf 5973352481) (lf 999900282278887444) (lf 5973352481) (lf 5973352481)) (node (lf 3227907) (lf 8560262135479863541828) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 13691191372) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13893165251) (lf 1022431475628900388) (lf 13893165251) (lf 13893165251)) (node (lf 1080992018976014504) (lf 7969786161343779700768) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 927841586850152502) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 127558584336488) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 7010609516003201613862) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 981884783385329718) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 9371972923417646891086) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716375) (lf 7010555459613533536270) (lf 16577716375) (lf 16577716375)) (node (lf 1024123) (lf 120960776077400) (lf 1024123) (lf 1024123))) (node (node (lf 12282175639) (lf 1144040758250029158) (lf 12282175639) (lf 12282175639)) (node (lf 140200551866551) (lf 1022408384810631188) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 6936696430122569564182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 140752254074968) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 16912449620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 140752723427366) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7969840204539308245024) (lf 1941675) (lf 1941675)) (lf 3375437))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 4228259879) (lf 9371864826031473524794) (lf 4228259879) (lf 4228259879)) (node (lf 7583965263) (lf 7010483400919983849484) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 7010609521500759752752) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1144052852273938516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7969849201842958352398) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1153029269363392572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877013) (lf 126455380754476) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 7969849206241004863510) (lf 65427989127239) (lf 65427989127239)) (lf 3195163)) (node (node (lf 88859811120682653817520134) (lf 139653412798566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 124807321944126) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 8560181050895361425440) (lf 8389501005) (lf 8389501005)) (lf 3277145))) (node (node (node (lf 1187975) (lf 15301910628) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 8855473085556978401338) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360086160) (lf 972878683977744396) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 1153035865627951152) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1035941173053407310) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 9298240003512342544486) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 6936696429023057936404) (lf 16980353243) (lf 16980353243)) (node (lf 141304358887647) (lf 990906279982137406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797013) (lf 112162668904506) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115941660810297348) (lf 124806919094304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243881) (lf 1153035864151556122) (lf 62129454243881) (lf 62129454243881)) (lf 3424565)) (node (node (lf 12416524455) (lf 837764096744439852) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 1022435875286089788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 7010555471708161441828) (lf 7584211023) (lf 7584211023)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 9298239971626505338924) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1044959921408114758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 828759099599880230) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2885804043) (lf 1080958477495304236) (lf 2885804043) (lf 2885804043)) (node (lf 3422855189) (lf 1026932873280389196) (lf 3422855189) (lf 3422855189)) (node (lf 14564352151) (lf 6125039686479826386958) (lf 14564352151) (lf 14564352151)) (node (lf 17114783975) (lf 999903583229689918) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1035953267681312868) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 1022439170599796748) (lf 16980091053) (lf 16980091053)) (node (lf 193519952724000) (lf 990895282047123476) (lf 193519952724000) (lf 193519952724000)) (node (lf 3547567) (lf 999920076843630662) (lf 3547567) (lf 3547567))) (node (node (lf 990895282450497676) (lf 119860592590926) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8486430125394151096454) (lf 1044959919126413348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 855785095008075808) (lf 892971) (lf 892971)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 1144014369366638646) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 140753059471464) (lf 131405666967695) (lf 131405666967695)) (node (lf 8892402629997261095088) (lf 1153030367398641702) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11610988683) (lf 1135007170716205110) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 1144027563506466894) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621060246) (lf 855785093800116238) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2072827) (lf 122060556140638) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 139646433427463) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 1022424877485293588) (lf 17047216314) (lf 17047216314)) (node (lf 107598678058756990325784612) (lf 7969714098252183502870) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260687) (lf 140753059414120) (lf 3260687) (lf 3260687))) (node (node (lf 6778331173) (lf 131956025983066) (lf 6778331173) (lf 6778331173)) (node (lf 14027399365) (lf 1022421580829409328) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 7231979448788838760480) (lf 1859787) (lf 1859787)) (lf 3490125))) (node (node (node (lf 1171591) (lf 12483354682) (lf 1171591) (lf 1171591)) (node (lf 4228177935) (lf 9371873833230728282170) (lf 4228177935) (lf 4228177935)) (node (lf 7583965201) (lf 7969714092754625363980) (lf 7583965201) (lf 7583965201)) (node (lf 2007251) (lf 7969840213335401267248) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 927853682484691020) (lf 5435957263) (lf 5435957263)) (node (lf 101717040758936) (lf 1035947769116541018) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696389844702937114) (lf 1153035863346249742) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131196) (lf 8191291220809935880252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7969822190145161576596) (lf 139649520484396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161584323) (lf 124806919045146) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1153040261929697302) (lf 131407277777095) (lf 131407277777095)) (lf 3211559)) (node (node (lf 1035920284480454790) (lf 16912449656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 14765457507) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 990910676015448096) (lf 16980517101) (lf 16980517101)) (lf 3473755))) (node (node (node (lf 1187973) (lf 16107233392) (lf 1187973) (lf 1187973)) (node (lf 131953275011216) (lf 9372080998813587701818) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107586627) (lf 7010609501709550452748) (lf 6107586627) (lf 6107586627)) (node (lf 991349) (lf 1044956071641022512) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 1144027564110495822) (lf 14027202705) (lf 14027202705)) (node (lf 9224218816401005428890) (lf 9372081023002843512934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087631) (lf 8191075026037589147668) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 8191327250706466537534) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832328853) (lf 125356808634426) (lf 14832328853) (lf 14832328853)) (node (lf 918844288368394372) (lf 1022425977802244128) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 6936714450018637217824) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408183)) (node (node (lf 15637749925) (lf 9371864818334892130348) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531337228) (lf 140752723607612) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909415) (lf 972878685588357156) (lf 909415) (lf 909415)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 837769591886659638) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022439175163199568) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363505) (lf 846777896155971622) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624254603) (lf 1135001673023848492) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950563344404) (lf 9371981929517390020684) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 16577667271) (lf 7674566188674247294990) (lf 16577667271) (lf 16577667271)) (node (lf 16577781943) (lf 1044942878038360132) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1144039658604183652) (lf 10268876947) (lf 10268876947)) (node (lf 516155) (lf 1022413881966198798) (lf 516155) (lf 516155)) (node (lf 811075) (lf 8191291198819703324692) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 1153040265822011472) (lf 3227913) (lf 3227913))) (node (node (lf 270353) (lf 13825409102) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 101166210834470) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 120958628397088) (lf 909355) (lf 909355)) (lf 3227973))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 130303739076749) (lf 1035927977907241014) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1152999579327774732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 855785096081817648) (lf 974965) (lf 974965))) (node (node (lf 13758734477) (lf 102260219002885) (lf 13758734477) (lf 13758734477)) (node (lf 100617327796375) (lf 125352379449428) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 120958628249614) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 140753059119208) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1144052852877934716) (lf 5972893717) (lf 5972893717)) (node (lf 4228259873) (lf 124809334915092) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 1153018271696814102) (lf 128108474179749) (lf 128108474179749)) (lf 3227925)) (node (node (lf 774711505958748292) (lf 126459138850916) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638077641) (lf 124809335144496) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 990896382364074016) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342673))) (node (node (node (lf 335877) (lf 13825064967) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1153011673955860492) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 1153024870511509552) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1135019265344110668) (lf 3288604689) (lf 3288604689)) (node (lf 34638710399003) (lf 1035953266674679908) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 1153043559927758862) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 1153040264479834172) (lf 2089087) (lf 2089087))) (node (node (lf 1270046982567772170) (lf 12214501430) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8338874188302428700867) (lf 1022425977399590938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 6936768489915630878746) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440941)) (node (node (lf 2751782949) (lf 7527091331768779194412) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 127558584041576) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 1044956070567280672) (lf 15906676941) (lf 15906676941)) (lf 3375457))) (node (node (node (lf 1253521) (lf 1106040) (lf 1253521) (lf 1253521)) (node (lf 450611) (lf 927853681478058060) (lf 450611) (lf 450611)) (node (lf 1728659) (lf 7969930265536739541004) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 855787295641944124) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 131950321729620) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 1022398488668962828) (lf 4094124077) (lf 4094124077)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (node (lf 141304291885296) (lf 7674737355146901635140) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805747853) (lf 138550948364346) (lf 10805747853) (lf 10805747853)) (node (lf 1026932878649892996) (lf 1022439171941974048) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 828753601639006240) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)) (node (node (lf 8560118009301034123428) (lf 9298086849239174463532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849541) (lf 1022435875420307518) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 140749837729828) (lf 16175194343) (lf 16175194343)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 9371783759039157452854) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 1022439175700070488) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347121) (lf 972878685722574886) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476885643) (lf 837769595174993974) (lf 11476885643) (lf 11476885643)) (node (lf 65424633159703) (lf 9372081008709192351820) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967005335) (lf 6936723447322287325198) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583272) (lf 972891881070067792) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1252013892092182534) (lf 126452763656294) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1040447) (lf 1022435872199081998) (lf 1040447) (lf 1040447)) (node (lf 1859779) (lf 140752253517844) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 1153043564356943952) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 15301640276) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1022431475763118118) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 7010609512704666730528) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211591))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 8707655931444491223180) (lf 9372080996614564446262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 6051252709085342334988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 120958628528176) (lf 974931) (lf 974931))) (node (node (lf 79174434898054) (lf 981886982408585274) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653869361651925158) (lf 1144040757645852756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 7010609502809062080526) (lf 8120901705) (lf 8120901705)) (node (lf 1711436586065690684) (lf 8191210156016643063868) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393367) (lf 113261241024556) (lf 12416393367) (lf 12416393367)) (node (lf 1441185969645944864) (lf 1022401787874983958) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 8707908163813707907236) (lf 140749837615126) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227927)) (node (node (lf 1026915284316102788) (lf 139653278580836) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302231115) (lf 140754334122032) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 7674728328156437577760) (lf 7584194605) (lf 7584194605)) (lf 3473749))) (node (node (node (lf 335897) (lf 688135) (lf 335897) (lf 335897)) (node (lf 3288703017) (lf 8486529196882861523002) (lf 3288703017) (lf 3288703017)) (node (lf 1080978823360118984) (lf 1153018271025725452) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 1153029268558086192) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 1144026464598868044) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 9372026978707803340900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 5903651739295679725588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544365527102) (lf 1153049060572987452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627467) (lf 131953610063926) (lf 12550627467) (lf 12550627467)) (node (lf 55531042054213) (lf 140752723329050) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1153024869035114522) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 7046766629) (lf 8855256905078282829868) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 1022421581634715708) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1153049058693939232) (lf 15906480301) (lf 15906480301)) (lf 3490145))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 112158239785036) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1153040261258608652) (lf 48933972254741) (lf 48933972254741)) (node (lf 16913440996) (lf 120958897029180) (lf 16913440996) (lf 16913440996))) (node (node (lf 12013707411) (lf 139646433132551) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 1022413881831981068) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790286) (lf 882806691967041556) (lf 139652943790286) (lf 139652943790286)) (node (lf 17249059056) (lf 7969930296323065118788) (lf 17249059056) (lf 17249059056))) (node (node (lf 14832607393) (lf 119860458373196) (lf 14832607393) (lf 14832607393)) (node (lf 12027736542807803314182) (lf 1022413883442593828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461608) (lf 828759099197227040) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491)) (node (node (lf 3959791659) (lf 1144008871808499756) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 1022435875822960708) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 1153024869706203172) (lf 16040911055) (lf 16040911055)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 3959775243) (lf 8855464070661142249516) (lf 3959775243) (lf 3959775243)) (node (lf 8117504253868195217548) (lf 1022431477910601798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 1153040262869221412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812045835) (lf 94566926155820) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 9371927886321861476428) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 6124994650483552600078) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 936853188446388286) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1135026961925505114) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 1022431474018287628) (lf 12685107373) (lf 12685107373)) (node (lf 193520355442768) (lf 1044936278552674324) (lf 193520355442768) (lf 193520355442768)) (node (lf 3260675) (lf 140752253911108) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 138552156323916) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127007486173379) (lf 1022435873675477028) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 990888685782564896) (lf 909421) (lf 909421)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 9371873831031705026614) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 17181728988) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 1153024869840420902) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 1080963975053443126) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091735) (lf 8855473096552094679118) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577519767) (lf 990888684574605326) (lf 16577519767) (lf 16577519767)) (node (lf 1040507) (lf 999917876880851032) (lf 1040507) (lf 1040507))) (node (node (lf 12282159251) (lf 1135039056419192944) (lf 12282159251) (lf 12282159251)) (node (lf 12819316918) (lf 1022413882368851988) (lf 12819316918) (lf 12819316918)) (node (lf 59930162274341) (lf 7010483406417541988374) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 1153043564893814872) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 17046683732) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 124806919225392) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 8191201133424225517600) (lf 1958115) (lf 1958115)) (lf 3391821))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 3288653839) (lf 8043708259921224646714) (lf 3288653839) (lf 3288653839)) (node (lf 5436465169) (lf 7231844329804901122060) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395718072385586) (lf 7231970450385677025328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 1144016568389681157) (lf 1140973581) (lf 1140973581)) (node (lf 101717040758936) (lf 8855464095949909688410) (lf 101717040758936) (lf 101717040758936)) (node (lf 52232909905947) (lf 990896381156114446) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304224653501) (lf 1153030368875036732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416458905) (lf 131952938975276) (lf 12416458905) (lf 12416458905)) (node (lf 97322144410151951708749891) (lf 124809334931478) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 1153025968278323222) (lf 57731273252903) (lf 57731273252903)) (lf 3244315)) (node (node (lf 127005875314855) (lf 16107110512) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 124807724597316) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 990906277968871456) (lf 8389500973) (lf 8389500973)) (lf 3359067))) (node (node (node (lf 1253511) (lf 15301927012) (lf 1253511) (lf 1253511)) (node (lf 97318323159184) (lf 9371981919621785370682) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823225868432) (lf 120958628233228) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389599349) (lf 990910677089189936) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 113258624122958) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 9372026979807314968678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 7010483405318030360596) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 8191291221909447508030) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797005) (lf 113262180548666) (lf 10805797005) (lf 10805797005)) (node (lf 97926681115943860034904068) (lf 1022420480244023328) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 1153049058291286042) (lf 66528037642341) (lf 66528037642341)) (lf 3473717)) (node (node (lf 15637749927) (lf 9297996777246626889772) (lf 15637749927) (lf 15637749927)) (node (lf 12248998395249496195084) (lf 124809335242812) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 925807) (lf 990888686051000356) (lf 925807) (lf 925807)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 9372026947921477763116) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 140752723689542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 6936768496512700645414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2885902347) (lf 1080958476085460999) (lf 2885902347) (lf 2885902347)) (node (lf 4093943829) (lf 9371972922318135263308) (lf 4093943829) (lf 4093943829)) (node (lf 14967054535) (lf 828750301896114190) (lf 14967054535) (lf 14967054535)) (node (lf 2089207) (lf 1044939579503476798) (lf 2089207) (lf 2089207))) (node (node (lf 5704425491) (lf 1080989263820882020) (lf 5704425491) (lf 5704425491)) (node (lf 138551150198956) (lf 1044959917515800588) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 1153024868632461332) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 140752253927494) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853150860) (lf 125358150811726) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1646665) (lf 140752723410980) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 882806692772347936) (lf 909411) (lf 909411)) (lf 3359043))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8412697182392592056374) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 5903597691702104670220) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 1153035864956862502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758472331) (lf 1144014369970962486) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 9372081009808703979598) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004269683425430) (lf 882806691564388366) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2089211) (lf 127558114279528) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 139647037456504) (lf 2214797335) (lf 2214797335)) (node (lf 17047216310) (lf 1022425976996937748) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076771388835266596) (lf 8191075027137100775446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326223) (lf 1153049062854688862) (lf 3326223) (lf 3326223))) (node (node (lf 6778363941) (lf 14630715482) (lf 6778363941) (lf 6778363941)) (node (lf 14564270277) (lf 1022424879364341808) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7305766425083811184672) (lf 1859755) (lf 1859755)) (lf 3178833))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 7449403407) (lf 1026922976333430842) (lf 7449403407) (lf 7449403407)) (node (lf 101553901283135817486237712) (lf 8560009903114404757516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 990895283926171696) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 112159246417996) (lf 2214731789) (lf 2214731789)) (node (lf 101717040758936) (lf 9371981937213971415130) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388194831515674) (lf 8191327224318187470862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345000124) (lf 1153035866433257532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1022420479841370138) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 140752253534230) (lf 135805324288167) (lf 135805324288167)) (lf 3309863)) (node (node (lf 8486322021408760414342) (lf 17046683768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198019) (lf 15235514552) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 8191327234213792120864) (lf 16175177933) (lf 16175177933)) (lf 3490139))) (node (node (node (lf 1253509) (lf 983045) (lf 1253509) (lf 1253509)) (node (lf 131953274978448) (lf 8043708269816829296716) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107586579) (lf 1153024868095590412) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 140752253747248) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 119855827861588) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1135039055815180400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604059) (lf 8560009907512451268628) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 999920076306759742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684845197) (lf 126456320278586) (lf 12684845197) (lf 12684845197)) (node (lf 8412634141899923931268) (lf 1022431475360464928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 7231862355198526914592) (lf 132506789404901) (lf 132506789404901)) (lf 3424567)) (node (node (lf 12416589993) (lf 927836086876094508) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 140754334220348) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 120958628429860) (lf 8523735119) (lf 8523735119)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 8412553067204515938358) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784527) (lf 1044959922079203408) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507191877809) (lf 855785095410728998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 1144008871808172037) (lf 10403045515) (lf 10403045515)) (node (lf 1387172460931350548) (lf 1080976068808933452) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 14564253847) (lf 7969714093854136991758) (lf 14564253847) (lf 14564253847)) (node (lf 2023607) (lf 140750643200068) (lf 2023607) (lf 2023607))) (node (node (lf 83572884127876) (lf 1144039658738401380) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523341883) (lf 1022420479036063758) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1153035863748902932) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 999920077514719312) (lf 3260681) (lf 3260681))) (node (node (lf 10805772432) (lf 138552290541646) (lf 10805772432) (lf 10805772432)) (node (lf 7047028807) (lf 1022420480646676518) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 999900283084193824) (lf 811083) (lf 811083)) (lf 3260741))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (node (lf 130304812884109) (lf 9371981917422762115126) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 7231790286609372577804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 891813893100847152) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 102263507550266) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642742935) (lf 1144039658134208596) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 999900281876234254) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756268) (lf 7231979464182001549372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972959257) (lf 100067101294636) (lf 5972959257) (lf 5972959257)) (node (lf 4094042145) (lf 1022439171136667668) (lf 4094042145) (lf 4094042145)) (node (lf 134705543946405) (lf 936849887629803542) (lf 134705543946405) (lf 134705543946405)) (lf 3277077)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 1044959919931719728) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 8191210140623480274976) (lf 7584194661) (lf 7584194661)) (lf 3375445))) (node (node (node (lf 204817) (lf 13825531982) (lf 204817) (lf 204817)) (node (lf 401453) (lf 8855419042361449857082) (lf 401453) (lf 401453)) (node (lf 132505178595473) (lf 6936768482219049484300) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 990896383437815856) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 1144026463994478597) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 9298194966416557129828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 5903633724897170210836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 999920076172542012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270064574753816586) (lf 119858981978166) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1613893) (lf 1022431474957811738) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1153018271965249562) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457325)) (node (node (lf 3288670247) (lf 819749695819005996) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 17181376611) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 140752253616160) (lf 15906676909) (lf 15906676909)) (lf 3408225))) (node (node (node (lf 1384593) (lf 16912523388) (lf 1384593) (lf 1384593)) (node (lf 483379) (lf 9371873843126332932172) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 1153035863212032012) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 882808893406216252) (lf 958565) (lf 958565))) (node (node (lf 5570256915) (lf 131950455947348) (lf 5570256915) (lf 5570256915)) (node (lf 8389107771) (lf 1022401787203895308) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 828759098391920660) (lf 17114587355) (lf 17114587355)) (node (lf 141304291885296) (lf 990900782826569796) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14832378005) (lf 139650460008506) (lf 14832378005) (lf 14832378005)) (node (lf 1630279) (lf 1044959918857977888) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 6936723457217891975200) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 1400875) (lf 9371873825534146887724) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 140750239850558) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 7010609514903689986084) (lf 17114734831) (lf 17114734831)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 918834385179476022) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945547) (lf 1044959922616074328) (lf 122609573945547) (lf 122609573945547)) (node (lf 132507057660081) (lf 120958628446246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624369291) (lf 837769595309211702) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544503578662) (lf 8855419053356566134862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14161600663) (lf 990883187016384526) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583256) (lf 120960239206480) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1252030384833748998) (lf 126451891093511) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 69823216705591) (lf 124809334865934) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1153049057888632852) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 1153049061915164752) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 15435874388) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1022435873809694758) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 7231970441589584003104) (lf 1958125) (lf 1958125)) (lf 3227975))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486540) (lf 7600977394952135344186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 6125039685380314759180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 999900284157935664) (lf 974899) (lf 974899))) (node (node (lf 927820697673220230) (lf 1026922978548154426) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653869361651925142) (lf 131949449314388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 7231970431693979353102) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675347516) (lf 8560145037491505184828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 11543412780) (lf 14563877015) (lf 14563877015)) (node (lf 175926021586976) (lf 1022405086409916438) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003056068993060733092) (lf 7010609507207108591638) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 103366441852988) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 7969876233336327274528) (lf 8389501029) (lf 8389501029)) (lf 3490133))) (node (node (node (lf 598041) (lf 1106004) (lf 598041) (lf 598041)) (node (lf 7583703085) (lf 8855464078357723643962) (lf 7583703085) (lf 7583703085)) (node (lf 941365585509941392) (lf 882806691430170636) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 990900781484392496) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 113258758045774) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559979) (lf 1135032458745413732) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 6051252713483388846100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 1153029269497610302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698111115) (lf 12214796342) (lf 14698111115) (lf 14698111115)) (node (lf 55531042086981) (lf 1022407286104293408) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7674701303260138422298) (lf 62129454243941) (lf 62129454243941)) (lf 3457327)) (node (node (lf 7046832169) (lf 9371765739143089799212) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 1022424880169648188) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 12550856883) (lf 1144026463994544204) (lf 12550856883) (lf 12550856883)) (node (lf 64327403610133) (lf 1153043559793541132) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 999902483718062140) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 139647037456468) (lf 14161191059) (lf 14161191059)) (node (lf 499757) (lf 124806918930444) (lf 499757) (lf 499757)) (node (lf 6376071249) (lf 936849887495585812) (lf 6376071249) (lf 6376071249)) (node (lf 17249042672) (lf 990906280384790596) (lf 17249042672) (lf 17249042672))) (node (node (lf 14832279693) (lf 125358016593996) (lf 14832279693) (lf 14832279693)) (node (lf 12027736546106405347334) (lf 124806919127076) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8855486620552901755048) (lf 6936768493214165762080) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522875)) (node (node (lf 3020251147) (lf 8412697176895033917484) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 124809335308356) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 1153025969217847332) (lf 17114718415) (lf 17114718415)) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 11611234467) (lf 9371972904725949218860) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 1022435875957178438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 999920074561929252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885787659) (lf 94567060373548) (lf 2885787659) (lf 2885787659)) (node (lf 4094058533) (lf 8486529206778466173004) (lf 4094058533) (lf 4094058533)) (node (lf 14967054547) (lf 7305586271203111387150) (lf 14967054547) (lf 14967054547)) (node (lf 8523800631) (lf 972881985465417790) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1144034161180262490) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 1022435872064864268) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520355442720) (lf 140749837598740) (lf 193520355442720) (lf 193520355442720)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853200020) (lf 139651667968076) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15503777987) (lf 124809335046180) (lf 15503777987) (lf 15503777987)) (node (lf 893027) (lf 1153018272367902752) (lf 893027) (lf 893027)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1026920777310175286) (lf 95119232770189) (lf 95119232770189)) (node (lf 131406606508239) (lf 1044959923018727518) (lf 131406606508239) (lf 131406606508239)) (node (lf 9445818464107210014928) (lf 990896382766727206) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 81000834017446539126980612) (lf 100064484589622) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 9298194954321929224270) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568621060294) (lf 1153018271159943182) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007707) (lf 1044953873154637912) (lf 1007707) (lf 1007707))) (node (node (lf 819738705199775878) (lf 138547391594616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650796044470) (lf 124806918995988) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 7231844335302459260950) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 1044957174105440350) (lf 3211535) (lf 3211535))) (node (node (lf 6778298403) (lf 125358956118106) (lf 6778298403) (lf 6778298403)) (node (lf 14564270279) (lf 1022420481317765168) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 8560136014899087638560) (lf 1958091) (lf 1958091)) (lf 3440973))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (node (lf 4228259855) (lf 8412643141396086767674) (lf 4228259855) (lf 4228259855)) (node (lf 7583965261) (lf 7305631306099873546252) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 7305757426680649449520) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 12416630952) (lf 1026940569861783642) (lf 12416630952) (lf 12416630952)) (node (lf 12765696389844703002698) (lf 7969930266636251168782) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304224522429) (lf 7969930291925018607676) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14563942553) (lf 11543707692) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 140752723296278) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1153030366324899862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277083)) (node (node (lf 127005875298467) (lf 138554572243056) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 124808529903696) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 8560226086891635212320) (lf 7315497005) (lf 7315497005)) (lf 3391835))) (node (node (node (lf 1384583) (lf 15436144742) (lf 1384583) (lf 1384583)) (node (lf 131953275011240) (lf 9372026955618059157562) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728595) (lf 1044936278015803404) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 1153040263674527792) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879587985) (lf 113258758340686) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029082) (lf 1135033558257041510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944780) (lf 7674566191972782178324) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304358756543) (lf 1153035866567475262) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894363) (lf 12482936890) (lf 12684894363) (lf 12684894363)) (node (lf 125907840311491) (lf 1022421579755667488) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 6493992592248802672672) (lf 66527500738633) (lf 66527500738633)) (lf 3522869)) (node (node (lf 11879653541) (lf 9371783753541599313964) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 1022439173821022268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 1153018272636338212) (lf 8523735143) (lf 8523735143)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 1144008871808794668) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 1022435876628267088) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 990888686185218086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 1080958477629521964) (lf 9597722763) (lf 9597722763)) (node (lf 1387172460931465252) (lf 8855473095452583051340) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 16577716441) (lf 6936696425724523053070) (lf 16577716441) (lf 16577716441)) (node (lf 17114783927) (lf 140750240546878) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704458261) (lf 1080989263955099748) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 140752723214348) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1153025968144105492) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 990910679236673616) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 126457662455886) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 936849888300892192) (lf 1007727) (lf 1007727)) (lf 3178821))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 8855419040162426601526) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 6051171644292049518604) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464106941382832) (lf 140752253665318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11611021453) (lf 918836587625283642) (lf 11611021453) (lf 11611021453)) (node (lf 105015642841255) (lf 1035953265466703956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568620961942) (lf 936849887092932622) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2056411) (lf 17181671608) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 1144052852743716988) (lf 5972893719) (lf 5972893719)) (node (lf 4228358193) (lf 1022431474555158548) (lf 4228358193) (lf 4228358193)) (node (lf 134705812644037) (lf 1153009475603660822) (lf 134705812644037) (lf 134705812644037)) (lf 3178773)) (node (node (lf 95119098552483) (lf 138553095848026) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012101) (lf 1022431476434206768) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 7674701306558673305632) (lf 2056363) (lf 2056363)) (lf 3211601))) (node (node (node (lf 1368199) (lf 13825064965) (lf 1368199) (lf 1368199)) (node (lf 11142328850567661961254) (lf 102262635135034) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858317001) (lf 1153009474932572172) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 8191201142220318539824) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1080976069815566412) (lf 3288473613) (lf 3288473613)) (node (lf 12416516248) (lf 1144034160576233562) (lf 12416516248) (lf 12416516248)) (node (lf 122610379350219) (lf 1153040261392826382) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445872513899808129212) (lf 990910677894496316) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50031738707987) (lf 112162400469046) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1022421579353014298) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1153049058022850582) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 1035927981061849222) (lf 139654889193596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 14765457531) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 1153040262600785952) (lf 16175177901) (lf 16175177901)) (lf 3539291))) (node (node (node (lf 1384581) (lf 1089656) (lf 1384581) (lf 1384581)) (node (lf 1080961228892078224) (lf 8412643151291691417676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1794259) (lf 1153025967607234572) (lf 1794259) (lf 1794259)) (node (lf 8389566549) (lf 1153043562209460272) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 125353386082388) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 9372081028500401651824) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 1153009475469443092) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 140752253861950) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832328845) (lf 131953878499386) (lf 14832328845) (lf 14832328845)) (node (lf 1026930679425286276) (lf 1022435873407041568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659625) (lf 7674584212968361459744) (lf 128108608659625) (lf 128108608659625)) (lf 3473719)) (node (node (lf 15637815465) (lf 8412643133699505373228) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 1022424880303865918) (lf 121510062301387) (lf 121510062301387)) (node (lf 1040495) (lf 999900283352629284) (lf 1040495) (lf 1040495)) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 8855274924974350483510) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 140752723771472) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856721) (lf 882806693175001126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 1144008872278605868) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9372026965513663807564) (lf 1499191) (lf 1499191)) (node (lf 16577667223) (lf 1153009475066789902) (lf 16577667223) (lf 16577667223)) (node (lf 66528440295513) (lf 120959568117830) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 1080990363332509798) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1022424877082640398) (lf 516151) (lf 516151)) (node (lf 1876195) (lf 8191327227616722354196) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 1044956073788506192) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 139651802185806) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 1022424878693253158) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1044936279357980704) (lf 811051) (lf 811051)) (lf 3342661))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 6936768500368374268044) (lf 9372026953419035902006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8191020978444014092300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 936849889374634032) (lf 958547) (lf 958547))) (node (node (lf 1171471) (lf 102260219002887) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 1080990361923141716) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 1044936278150021134) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675347516) (lf 7674701321951836094524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10268893333) (lf 102266124582956) (lf 10268893333) (lf 10268893333)) (node (lf 175926021685296) (lf 1044959918052671508) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229124) (lf 120958628315158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162391)) (node (node (lf 1026913085091496068) (lf 15301804132) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 140749300326448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389533805) (lf 8560145022098342395936) (lf 8389533805) (lf 8389533805)) (lf 3391829))) (node (node (node (lf 335889) (lf 688133) (lf 335889) (lf 335889)) (node (lf 401449) (lf 981886981401952314) (lf 401449) (lf 401449)) (node (lf 132505178579145) (lf 7010555458514021908492) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056403) (lf 8191210149419573297200) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 9371981942711529554020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 828744804740546580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 140752253845564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627475) (lf 125356540198966) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021443) (lf 1022435873004388378) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 972878684917268506) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522861)) (node (node (lf 7046766631) (lf 8043600165833586163756) (lf 7046766631) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 17181728952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484301) (lf 8560289137286418513952) (lf 16980484301) (lf 16980484301)) (lf 3440993))) (node (node (node (lf 1646737) (lf 16912449543) (lf 1646737) (lf 1646737)) (node (lf 417827) (lf 1026932871938080844) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 990910674673270796) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 936852088934760508) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 9060679764) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 1022405085738827788) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612367) (lf 6936768486617095995412) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249059068) (lf 8560181070686570725444) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894349) (lf 113263388508236) (lf 12684894349) (lf 12684894349)) (node (lf 12027628456416746422278) (lf 140752723378208) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132506789388457) (lf 7010510433512864399392) (lf 132506789388457) (lf 132506789388457)) (lf 3440955)) (node (node (lf 368683) (lf 1035922479140995116) (lf 368683) (lf 368683)) (node (lf 121510062301381) (lf 1022425980218163268) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 7969840206738331500580) (lf 16175194319) (lf 16175194319)) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 8855355989767643299894) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300559) (lf 140752723837016) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419314385) (lf 999900283486847014) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 918834388602028086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 8855464089352839921742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716423) (lf 828759097989267470) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264484952) (lf 999913478834339920) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100615582834835) (lf 126452897874022) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341883) (lf 1022399588717477908) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 999920078051590232) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 16107044948) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 124809335062566) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 7305757417884556427296) (lf 1941731) (lf 1941731)) (lf 3260743))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 8707709974640019669132) (lf 8043699252721969889338) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 6493974566855176880140) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1044936280431722544) (lf 811091) (lf 811091))) (node (node (lf 113259362508934) (lf 1080966174076698682) (lf 113259362508934) (lf 113259362508934)) (node (lf 9076626847213796245654) (lf 1144046255204073556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601361141784) (lf 1153024868229808142) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304224719069) (lf 1153025970828460092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805780629) (lf 119858310889516) (lf 10805780629) (lf 10805780629)) (node (lf 175925887369248) (lf 1022424877619511318) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003074083391570215076) (lf 1153024868766679062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326231)) (node (node (lf 3691323431) (lf 15436021862) (lf 3691323431) (lf 3691323431)) (node (lf 6107553867) (lf 124807187726396) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 8191237162221244547104) (lf 7315693645) (lf 7315693645)) (lf 3539285))) (node (node (node (lf 598057) (lf 14630821978) (lf 598057) (lf 598057)) (node (lf 7583703081) (lf 1026922977675739194) (lf 7583703081) (lf 7583703081)) (node (lf 8855378520966094717072) (lf 891813890684928012) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 1153030368069730352) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 981897977524863054) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276715) (lf 1144039658134372452) (lf 105015911276715) (lf 105015911276715)) (node (lf 139103053766861) (lf 6493974571253223391252) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304358953199) (lf 1153030369009254462) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14698373275) (lf 138550679928886) (lf 14698373275) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 1022408385615937568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 7969849208440028119066) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 11342766245) (lf 8043618180232095678508) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 1022425979681292348) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211047) (lf 828759099465662500) (lf 7584211047) (lf 7584211047)) (lf 3375461))) (node (node (node (lf 7379454317793767374980) (lf 819749699241558060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388643) (lf 8412697194487219961932) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 1153049057351761932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523817079) (lf 1044938479991849020) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 1024061) (lf 1022420478901846028) (lf 1024061) (lf 1024061)) (node (lf 6376071201) (lf 972878684514615316) (lf 6376071201) (lf 6376071201)) (node (lf 3187075) (lf 8560226106682844512324) (lf 3187075) (lf 3187075))) (node (node (lf 14832607381) (lf 126457528238156) (lf 14832607381) (lf 14832607381)) (node (lf 13893181639) (lf 1022420480512458788) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 7010555469509138186272) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3350935)) (node (node (lf 352291) (lf 8855419034664868462636) (lf 352291) (lf 352291)) (node (lf 121509793800333) (lf 1022439174357893188) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1153030367264423972) (lf 1974385) (lf 1974385)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p29421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fba83ad02320e1322601c803d19111f9614787e5100a1d92839c1fb05e63ee23a9c6750a1e170412a81f705fa14a410e87e3103a1d4a838c273053941be2d4862c9ee73dcc322475990721d62836c1d31741415e82b8060a0d7018482b80a8991308248304c3b80d601bc1324c2f987600e401e8c2f019a322261dc039007a30ea70bc5f50dd530ee06380c51875377601e803f1bba38842918e16a0d317cc2a94d8d807a00fc6b48d970a463632833cf710f011f163e288390fa61412832cfb307c5418e13e82baa0c30c1411f505f900a1f9237fc0430dfd1c4e40a871300c1410e8218060a0bb1f8c40e882e904b04ec03f4737904a1cda406c82d101a191282dc47b0e2b1c540304731904e1cc282cc0610146415e38e8710a0ab03bc08d5053827a049a828c83d0edb20743b6480f903a203c3224761905a1d82392c8250e49413e3d7871d904e1c72826c0e900fd412e057823ca0931c744138738a08f011439c811aa08b0d5423f47158e2a04443fd8734a0871c4c40a87b0a083098c03f503f83da099281ec913122a01fa81dc6ad0d620caa81cc0df00fd3cee79d8336a06f052403f46b59e7e19bc2c486b4a06b405426d85b308ee11d41059033840e00b2818c0e9032a01ec2314f49860a3d22817c28505060f2a816c77d0f161f3a815c6ad0d1617e43754f6f9ede1f12814c0e70329409e075807ea04b1e2c3be50238ede1fb640287ec9f7b166c7de87788daf1a9436b863d05a940863ea8506a03f3dc44144fb98d520c447dc501d81d6119480dc07d04dd406635886cb0c9a0b9280bc6850bce1b5280ac5ab0cb6136a809c55d0c0940462bd900f83da0b3a806c451086d402e1e28402a0130ebc03f4fe18d623ccc1758f3505060a147f04741904a1d027d2cfa500c13cce35885b1041a083c79950078a9e15fa386c70d0e9d40162f086d48ff31fe42cd50038bea1ba27efc68d0dd120ae358865f05060a147ef84dc8e0f1c1c4154fcb8d4e0ef42e18fca9fff176c7ff500184120c147ffc0b304793ff641c87c48db71a9436d4ffb8bda1b6a7b3c6b11ecd20de415882d0f051f6e34386d88f8f1a8c41b883b0e1a1c1c41487c71ff51c2638487da9ff7132c26485890c6e1ad2135c4e50811099e135807504cd3fe63e2870d0ffa181a257c695058512a6257865109510c862f786a50d0e0c8436b4ff787a20f340164ff58d4a1ad47f9cfa91fdd3fc61c4843d0866037c05d4fef8d4a1a142f386d68a9314442a44fed8a3217ec1c486910ab13f361e28fcc9fd71bc43754fe983ca077c29c47f38e1a1fcc2cd47f58b36093c3fa882d0eb53f9e2cd882910721fca7f2c5190a3a072a3e6c7090f99118627883bf0bda1a9431986370daa11842634fe3905a1f1a7f0c3d51fbf0f4c01643cb87960f1c016446188c21f1a7eec6611fb702741a8810700593f6618385d904713f5e12e86049fab146c28e802c8f5320143d44fd38c0a3f46415882d0ffd1bfe37f872501713f3e79c87fc9f9b176c7c54fcb90761c1c3e388370e1a20a435a8637098d3f2635286d69f8f09743034fc58ba616ca7e1c5170cf2174429c4fc18a2e17547c54fa99f5220da164c2c90b353efe2cd87cb1f7b20143fc4fbb816608fa7dcc27b05a93ede35186b49f6b0eb426046d58d4a1b527d9c7c510721e8a7d8c149059d3ebe22186069f5b080412c824e9f571f147d4c83910511d76402875c9f4f03dc08a41c9809e07227d2c7fb0e293e8e140866102060af27d0c34707153e7e01e81df033606da7cec2a505893e6e02781e103913e6607e80fb0cc1014e02b8053010a028a7cbc695024d3e56329865f094d123e243848f0cc13e4e01d814100fd3e460cd81b29f1f066c0da4dc7809e081c0e54dc39f1616cc35781609b8307840ef82389b7736ec6e083971b8d36e66dc8dc3071e37026dcc395073636e26ddc39f073636ea7c6c3a3074a100a7c5c6b1041216ca7c4c03904660ff405a4f8785460c927c2c04f03c601fa269c4d30b65127e1e485b28933127c24c86609f0701441d4807e9f03376c3008dc899df33bc3738cea9eff0ecc30f85809efb05140ca4799904a1e627bdc70d0d7b20a435e4f79841208fc0b782ea9eef1aac2e886790d953dd61d9807e8b0f161c35e88290e1a1dcc40582d50b2e19122c3c5870b16191416a8f73901e20743bb4f7190721dca7adcf5b0a093dbe41c87d288c31c1c41d445b88b601dc2304f319e6213727a7c50f0cea17047a74f6d8f8a11a41ae870d0f6a11fa7b5c0a1034a08fa7b4c46f09ad14de28b85369ecf0b9c174864d0b461b427b2c73b102a1ca27b1c6950cc13d8635783c909b53d7e35285ef06361b6a7aec6a50bda0efc36a863b098d1e2635585d707921b4432584da8e171c2c3c44f5b9e721f4a7acc6bb0b160b527abc6af08de13cc1e784d49eab1abc23784f3079e13727a9c83b0eeb20b43ba4f5184ea0b527a7c1ad0a593d3622085049e971a943e287c70e1a1c1c414883b0d6a161436a4f4984120ba27a3c27d06593d1625b869c9e87166c41d82c9905a1fd2163c2c900f20b1a7a0c66b0d393cfe3538469098d3cf612a85ef06360cdc36b8f3b8f023ce641c88369e6f171418086ba9e6b136c32f82ea9e67136c798c47508ee00b2797c68f0ddd15ee039807904dd15e62bc807d0af5) (ReplayFast.packedGroup 6 0x130288cc66f215a3eac79851178b123eda88ac15f1fc1444e1e490f6a223057c884510f8bb20c2c368510d8f721dda885c20905c944261e484e109b5441e2ed80b3081944163dc869ca087410c22651038b7a19b47db510189ca1b4287fc3091ecd43f604b80c09e9711a47a550fb871210ca87cc68b0bf21ba287bc5db0166102287ac5c506021ada878c677101d3d2e33786b51e96131c41d90f0a1e73ce426390f18b221b52877c7cd099143b67d486b6a1d7067c0d9506ba15a11048358832a1d30d7423f83e30f521eea873c1e50391439633790aca1c70d7c870c77f00c1437e2e886790d91437640a84368f3f1e7c40b43698ba60da429b50db901a20ea322c7cd0c8942de2e890b6a1b30d7485f50d7812a02ea86ac7071031434e07f813b024d43460a484c08afb07c42be50cf8cce157c34d50cd84120baa865c1f10b01408635a9020a1931ee43e450c78cca12dc35a88190d3943160eb8712a18742f426550c18abe3d462df8f50a17f3e7479850bd9f561ada85dc5c50d6d1ad67f187070d6942e608c87370e0942de33c8536a16b025405e50b38a4e42c623f90af8f7a1f9a856c5c31f6d42ae7d586b8a153037c05f50a78bfa3f7a850c4b70a0941f627285d70d9d41ae3848504a0ab175c27286c8a06b0ef42634ff183ce06ea7f5c1ef0af93eee1df84c69f3b11fc3d987c89f230efc4148ffd1e7d3de633484b70d313d762e18ff49eb312a42538473024d3d461ae852685b7080416d4f3d8bfa1ba221ac5a70869092612487e29e6b157c34c4f31877a3cfa41cc5fb1fe120b6018906a904f1abc81a481d8d623de22c3c6a30b0d206e3518f58902b012c85046b58d461ad2409c6af1e61204601e8f9090171a9479e48058d623cd2401c4f11eb91fee356907c8ff31aa47a847f7808a41523f8c13b1f391fae2ed8fba8fc31ab47f547db8d4a1f6a293c50f0a4d0d8601b836086bf00dc1af4363806e0d8a053c031014d028e01880a2814b00c405240a9806202a208dc04502350476022811c8233011408c40b9808602e20e1c04703850d9601b8364822300cc088437980920de21bdc04906f50dde024837686fb01241be46d98d4a1b622a3c5110a8d1d4641687508f4b20b43d247b7905a1eda3eec82d0fc11c5e41c8716868b20e41a24199907206623cfc8390fd51da641c876880231fec00847958ff61e52390c7fb0e411cae3fd872a8f3b1fec3cf4703902a1c0a3c9c8150f251cee40a873a8e672054399478b902a1e723b3c78b0ecd1d5e3c587568f7b1f743de47ab8fba1eaa3f1c8050ff11f4640288028f73207440d4763903a1d8a3d9c81d0f711e5e40e87e28eff1dfc3cb47a18efe1eca3c8c77f0f411e363e887f08e9b1f443a64701904e1c023a4c8270f211d0e41387428c8b204c32247199022191238bc80b0c89166e3fb859a868b1e341a241998e920662030c71900c11c4638b80608e1f1c4403047058e1e0182008c70500211c0e38180108e031c0400850a586ba16fc33983e9014208fc0d2852c9ff71a947fd42d58d520b5216dc6a905b50b5e35482d685b31aa416c46bb8d461aea36ec6a50db9132e35384ca898f1a9c26344c98d4e1322266c6a7099914a628785288a57143c295452d8a1e14b284bc051212d42660289098a0a701348294e178d5a385a834c51920d1422e228908aa0ef173483b50018bb640027a4c6b11e91400e35690029fbf1ab47ef4f97809a3e5a851c1df03913fa628b8fe89f4f00ec7d34fa180a23e827ecc2091fb13da63578f689f1f077c7c74f8981ca3e227bfc1f11efd072e02781ca839b013c0e641cf809e073a1c5c05107151bb635686ec8dd71ab437546e98d5a1ba2377c6ad0ddd3cbe3568f2e836b00f40da44d98d5e136226bc6af09ad0bb635882ec89bb1abc26e44d58d5e135226dc6af09b51e2626f87888d9b1aac36641a38a3a068a1a9c51b06a5030602580c08ab314642ac40bf809602fa05dc04b017502f602580bc816b00e405a411580760452093c04d024d14e628b85388a7b145c29e45578a32155a2aac5190aa9154e28c85528aa314642a841b3807a06ca0ddc03d037506de01e81b6837300f40dc436d807e0db21b5c03f06d50dc601f837086df00fc1b74373807e0dca172c6b105c90b9e35882e685d31ac417442eb8d620baa79bc6a31e6d14ee28b853a8a7f145c29f46d18d561b42367c6ab0d9d1b2e35586ca8d931aac3645089807a422280ac6af20293f960278fe498a7086410a8c52a14302ec04b80990b65282e12c82551415027e3308109013d427e2d6820f041a198484ec47108e600b284dcda91d9a140c769409f8b5a16ac04f8fd4a133106c84bc34d071542566f083331ad5424e2e081ad0439424602884a8a11f08241828165047942360a482c4a11717dc1e28438a113019c00e81b6a10f013402782c2a0ef17dc228862c8efb1df43c590769ef71a8c7bd47738a2217ac34481c10a8d1c3638687728d7b19b42de86a30d79421633685bd0d6f1a8c35b5083851e08743b2c7650eab20143aa5081877e3cfa6eec209047d1fbe3a081528ee30c5c139850f0bd61a240e08ddd053a156c3b885470f161fba83fc2011f711ae635186b89ea308047a8507d8646385a7bdcf7b0ee541ee41a870b066d1d4e0d68752a0f309d414750779086)) (q (ReplayFast.packedGroup 6 0x48968df883ca4471594910c529243a1a6a90fc5650a4d48763ee8818a43703a40ca52198aba149a90bc7d10c09485679c86d4a42719c4908c2f90d6d3cae2a28f2aa41f057c2379108a41b19bc7db410388b6119406f843c8203040c0808660a4170ddc396c7910e59482606580a50e3e1e2c2098376881b16742d38406880b10342d08404a40f0a0c10682eaa40b04ec0f182a90595478601880d10e0910c62a584310715468e0668031008a03bc38a51798b4616c42045009828a036c804460d8766119430b860d0b651cfe0d5836288771e4439f435f88f60d0c1af4435886a10ea889c5f90ddd286e18d8313062e286a792c5031e493f4e1af8f2d8efe1c8a78cc07d234531f60758464989f0fec23249f380f245e24f6c4e1222527a62ce85a70811220e7b888098f020ce208ec2590239158e3008f2c889701f403a8462837f15741b0411da14e43e42ff844b08b6480c1ec8e6f240a399c1d8846300ea030c07480df01ca361c6538c5b0322020c052871f0e361cec39280b9082e397c1c58495005634cc0e581bf0239112e2ff8c7d0ac62024061844b04da27a46e448098d1a1bb463e856313da0c3c7ef85dd1106111c2dc860710121c2c19e46ff81121bfa4f6c5ff08863724073826d03da3a82441c5ff0ac631f47ef85a90b3a220c6ea80e704da27a603c8194910717fc133888301ce05ec0bc826d03ce08fa441c5ff04ce084c441826d03da3662441c0e301ba313c78c8c968ac743e48538c7d1fbe17742d4859d0d1a1bb47378e631b0e110c2258447089213f47338e6d02f2316c736817b02ea05a411e8cf90ac604ac6998e41054a0c94829810105d5158e736856302f60bf4729456393e2220c4f4882d09ca158c4f989ed0cde16dc7e94c7d98fa334e73785011cc531f60c981910bfe099c1098c7d04da07b475885011d41332e1ca871298fb038c06e8ccb1e3631f46698443088e3c6604191e10171332e28084ff18ea332c78c8f130106028c38f871b0e761c9405c84eb082e3c1c24a8d490fee055468a816b1ac506fe12c85ff08b60f649018e11008e06fc9028e670762118c03a80c301d2037c0728d87194e316c0c8808300620294736871f07ee1c4c72d839b0b0239c2902c4ff2062361a901c0eb08c6480603e826c87fb16dc3388fb687e316842d8823885830fc41fe85b285730b0432982b8a3ff04cc8fec0ef0231471606c91c4a3f7041433051f9884a02f28fbc0ef022147d60cf81b69b6f14c40db4daf855a0a8433042b3856619826d5cdab1b6236dc1c684c09b5b14cc1b74dab9b660e646d5838d072636b41a3839d1b5e47ce1fb836aa3df03c408851e18e4e029a6dbd1e11b620e646d5839d1b5e0e3403983a11b6e0e4c6d6834723e647bc1fb8db2a3e747846d883991b560e4c6d68347073a36bc1d08db700f20e347d091df06d547c61c5856d08c547be232856d06d947b639c91eb8e62044222fc38b0ada117a8f4c0ef23cf044439791e58e6e1fda8edc08323b51c9e38e8726a3c701cc22e518ba316046a8f0c1491b15477e1c484510b01476e05c91db0e4d0556079815502361cec3a251dd8a5e0dba8edc71d0149476604780d901791b5e79c8f710dad475e32e864f057d475635486410fc61de441f86d68c8318e432091d39f923d4c16a51d1841243341828283047a08fc8e7c1e7036d3f4e7e98fb6a3133fdc8c451cd83d206d28e5c273051d47260738f7ca38f04b48d880f30e521cec08d5009807e40224f2c2fd05e227928e2c08f0169470e23784aaa38311fc3db8818a37f1ee434d4ed19da23b1c2808da2a37b16147e44f739ee61fe28ddc69d23731c5c40b458784f6161a3a8c751066d46de31e82d4854f0a9c1519068a36b03cc08c51b382820b3a8d8c089017146be39d811899e700cc01b803519e540ee1ce8c148f1b037481d88148ad71c443c6856aa35b04ec16651ab9b0a39942818e60a35319ac33b8ac0a34f427425551a580e60b3a8d1c07b059946863dc883c967702e40448b3aa33f08b40da519d86de100a8cdc0dd04c946662e286baa32f08248c89170a32b1ac413e8f62a327082417451918c9a0baa8c7c0db017d46362fd81c70ab1462e3988738a31317ec2d951878ec60a423a8c7510f05461613e82bca307076c7d251818cca1ae2173c27d06460b9a8bfc5bf228d45f63908734a2f709d416d517980e609b28bbc3bd07d11f0e7d287c2a2eb19fc36c47c38f8612fa8b9d09f05c945c62ec83070d95413e82780a6a2df170c35d516d8c761644263516b84e60a7a8b4c209060a0b928b3c84110661b6c36c85850c663eda8b2c68f06461baa8b1c5a905d945862ec86caa2bf09f4330515d8bf61a441c48550a2b70ed42c15159835a19d4294515785f21fe28aac5ef0db5454e33786b8a2a31a04407514f84fe072a8a6c0cd0151452e0d6828ea29311a4264514786ba14b28a2cff70b65450e84f82eaa2831a4433050fb8bf643ea89fc595098d44f6176817105c944ee047802ca27307041275023a0460a7289bc20f05d144d62ad8552a26719c435c51318cca19bc55e512f8e2e20a2896c07d225701e426051298b6208f216bc27b05ad449e2ad85389fbb1b943708fdd1f1544960a384c1224701dc0ca512184aa0cda88fc07308c9433618290cca23b04e4093511b80e6) (ReplayFast.packedGroup 6 0x2ea48d68e3105520ab470681d703a639449ac8de0a35b07448d68e30a09b006c00a83ab20994d6e2818d7ca6b3009c9abcdb702014d560e68e0ca6a711ec9a8c36b1c894d3e1a383a306d54d361fc845ca69705d4726534981a20f840525347810a02929a2c68d09f24c6a9a1c39106ed4d060f8807ea67f051c8fec0db032947b609591ed23f94cf60f182c4a6770eb403f53398106031405c42b785620adc3305337881e1094723933586860dda999c87d10f601fa998c1f1059d332e0248ccaa65f005400d807ea65b004c00c807ea65701cc03b84c0a6530ffc1b550e380920d0c871532783e215fa992c5fb0aa54c8e09891ee8123024404985b2882b105405c4dad875e36b2408c1df10214c8620980b88e2b00cc38a531f806604cc1ce8714814f020c1f080a6a09f00e4070807e88570e5c06583e10106413c226441f883e10ac2d9531d8762119298dc5fd0ddd4c6617883130ff14c5e33286b6a62b0c540fd86d6a14f13e4853531386960dc2988c4e702e23dda987c47b0e5e04423a6c217014d14c62988f9e8e23011c1ca85450e221d340e1530d8056009c1b7807b02294c2e03b807506de4c2601581b6a60f00d409780450742460a829c0ff20a54c1601180baa60707c40f48538a3d304ac8f446458c8a13327bac0eb1ee94c0601b83991f494bfe1d591f2a5fb0ccc1988ba69b8337040e552fb977e0cd45d24bf386622f0a5f8cbf30a062fc297cc0951fa94bde06391c6a5eb2d5c2818b54a4c711a493152f396fa2efc1468b26a5e318045b652ef964204cc5b752eb8ac22aba82dc06900ca13025c8c1e90fe12a9655285d90c920c2c36885ad1722416c0b7817916912e4655285d90c920c2c36892eb02f202ac0be8b63029a16b497392cb172208e2976c12b23f94bae2ec85ad0616416e975823c954b176418585ad154a416c975d2e1047d4b6638f81910e254b561d88c7ca0db052454ac3b1098129ee28c906d14f60d7454a8a918aba2a42836c5650abe2a3c1ae8ab6a0b71764324830b154a1b442d692e702de02ac0be822d20b62e445df828d16f9416e5938b918cb619740f682cf00ca04ec0848fd496f34b64600839718292cc65bc906d17152c963108578954b145c2ec864906161b44272851b06e216b4973823d047202ac0be92ed25662a9258fc13502622cc2552d2eb17422a9459292cb17a52a962d28129026a04b40988b31163e130424a83b1092218ac5524b2597220cd45924b91a5aa4bbc03e806700f207a47ea84c1174a2f145c880ed20b62f22977c5170a3a06da976c5171f3d4bae9658bbea0b7034c1cd804720b54ba606c808f01754b9e01e8039047d4b9606692e3810a028a970c5170a3a473a96fc14309814b7606b80c916314b6e5f0850317c52de60ed81d716f14b661cf839b17f14b5e1ff8370a5ab00cc01b8b2aa5a703741364aa58b4a16ac2198aa516694b4660a850318394b3e04780bc982749243024ba198262ed40ea8ba0982707740eb8b8e96e7304c5b78b7309fa2db2609d2cf181e13fc60952cf8a06140460d4b3782922cb61d384c096471cf408d4aa58a322cdc5978b251646180459684110a8a2a928d2c07523492ae603d807d059d29ee28b8519157a29e6559855d157129de53d8a790abe29da966c5170a3207c42bf807b059d4b2e28b851d253d4b267b8875ea58f2f1c5e283e115f94b162918b68a58704b408d52c18f2a1cf25a0c049008a2d0295fc13b257b193c32d85190a3612b4255842107154aee1da857ea5731b9c37d52b796e24ad6608850318314ace28b851d03d606da859c5bf06ba42ca958cc0308f6307a957cb6908f62dba956c42923b14aae28b851b06dd41d634483170ee6070483a52a9983e305c2818b76a54f0fdc1d5836ca54b0eac07283f908c94a8e5be85231789313e0728c4ea543039422e529f83d206da94ec6750a460a3a94dc1e103954a663789002a52f0ecc311929581d6118a949c30b252319e4368528f82ba0564016528d8bc219fc7e450078752401a945cf9f10224a262ea8536a00f07948035287868e0dba942c5f704d9127624e84a50cc13e5e0f181cc85673e5c15981269f4f04dc7d3528384963832940c283041a0b92873c55921ce154293fc53f03d614da93ec5d306ce14fa93dc5db047d487e333921ea4f3038c07584069fc3057c2708fe08c3b187430a85b29057197c41552778b6208341078812a4eb0c8c797523b86ba48ea939c1f1028a0b3a938c3c508a243ea90ad215102d49be1e484d4a4db1bc491f526b83d206ea934c027036d499e40b869c8c6343b436a462f8c62167431752659f6e3eac7dd52638f8a3eea930cf6f2141497e7db90d50d31497672b83311c9d496e27a86eea4b34924301482b89ba0f54415525788de129a92ac3890d22129a8afc6b122bd494e37886caa44317040d69220a4a315742ef8fd6a49f079c132524d9f92164c16a44798ec61ee4407829108f21a72925c69b24931ee4400524784ba0872922c27d05c93f5e2dd8fd6a487159430252418ada17cc313523f8bea3f7a8d0d1a11f9148f682f87caa477149c1f192398f561f9a91bc1eb037548d61d78372a46709cc38b523186aa0f8a917cfbb0f9a20cc35d522d862241cc915d067066d48a60fd82d4a44f066c0e45217a42e20fa3eec7dd0ffd))) (q (q (ReplayFast.packedGroup 6 0x16e67b801b08be016c09881331afa0904725405b80b614d4725405b88be016c67b805701da005401484bf02221cd43ca878f014e0f642978e4507324c041af8e471f0640246be80c701aa32847248425259d40260a28e30814f33dc02d845f005212fc0768057014e392498f80d510274d8c6be40a7814e117c67b805b005212fc3c78021016a0fc407681110e6a015c00d8015004e0ecc99790091c8a4c049ac91f10a7e160c30f86cb1c9a05e40b78d7d018e328496784291026139a8f8d26923e248229acc3b30baa4d4630b8582a4d31934325813902ca0422904cd7d030e031c86b8ca0a3e300840bc91f11af94026014836a8f1f015c07680c301ca4c7c724452f87fe393225fc47b1c8a39341d7932888bf33dc02d8c5520121e3c22f8e4b026612fc02b80ed071a0ecc9ac8714897f315480480ed19ee1e3c22f8e4b026604443978737097e4cbc090811b1a6112fe076813302221cd402d80570052030c98f93011c923914297858308b20db222fc05b00ae03b400d801500520ed48ee8e4508be34c409581110e5e1cdc934807f01861c541cb8e49022e12fa22fc3b500b6015c076801b002a04f403f80c308be1c541c7918b892a391a22fc0ff1aa6021400a83b5003604f403f805d026235f408b845f01b6392465084951c8e0d0c904478f99ee2e9c5d4878f025604cc69884971c951e3e62a900919ee03b400d801502221e3c06180cd01a235f472483b300fe04e48c58d308f1f315480480ed19ee016c02b80290e2a0e349ad83d90f1e0e649a8478f99ee3154804935b07b2016c07680570e2a0e34088872f0e6e00a47259351071a2e9c5d4838f072e391c7248493022e04046be878f1a614d6e07681110e6a1c8405280851aa603fc69880ed23160442804c05b19ee00cc02b801b005214d4725813308f6391472683af06d60f641fb8e4901a20e74387871d014a020c7188ca120124d6a02dc04500b634c224bc497020114d602f8e30897f4b0c6be4423828e1302120c3b5097d08de11b85a30481029e67b80a71a6214d46be8423027200a46d68e4508f6392c2a5c3b50981108e67b80a71a62152c02d85351afa04e4211805701da006c00a8715018601fc1d98e4926bb03449abd36318a9152e5d38ba90266152c725405b804e049402d473f80921c5229ac02926ba33dc0538d310262108c02b80ed0042006c00a80270a6a1cfc72483b300fe04f408f8e4b08f6016c38a91f1818e3e2605d8ca080b701240238e4700b6383229accf7084614d4724873f8e7e1f062818e4a8e7f029c6988ba71752152e013849726ad14d6061807300ee04c402b80ed01be32840218715086311ec2608e4a8847029c69887c11c8e1cfc722839906b3125472540a799ee03b401085351c8e0ea439f8e45014e0e641cb8e4b1c92045c6be843123f204ac1cc8e4b002a03b41cb8e490752045c6be84311f0649a439c8021004e2e9c5d4835918aa3e242a5841b084616cc11381b28a970ea401380290716152c8f8845d036a089c160435981060d62218c3971c9204ac06f80e51942315404183590e724b0a1acc0590e3a1cc405283590221045e0a380e9265d029e29a8e470e7e39141d48cf70256011401980570036009c08b843100e6030c38287130e6e1c7c3c78d7d209e03a406d8c551c9232840538213036510c609580450066015c00a802700523e0c934873d1f4a10c40db5269828e35f43c7c0ed258510c60a38d7d075203540638e49194210948f841178a6a391c39f8e4519ee04ac022811700ae03b401080151c9611ec93484310f1e3e0c0a5871526c24d8e0bc8e4ca6c3315406880c51c9247e68fc8ca08f1f11ec095804500ae03b406187148863009c0d9812b008a015c07684310e29117e039904f01d231541f08e4888630ea400a8029174e2ea40618f83028a35f406680d5018e31547248ca1044e109421882c108bd14d667b80290f8214d4725878f26b94d660688e488f1f04ac0768027068611ec0db851f06c64b043c7518b81da462a960c737023514d63e091eb0a694a260618f659eca01fa8f5c2971eca0b347184f65829238c23e0c38f0e7e391229accf7025600cc29a8e4b0e7e39141a183b5008a015c076801b002a04643e087390e7a15043a4879d1f4a0ddc061840f00fe051c6be857f019a035428f8c551c920d841ec92a08f83046421dc43b06f51cfe0148dac8a6b009c014935d0a6a147c0db405780ae38c22a7cf65023114d623d834323fe4b041b144bf828e413a156c4bf23d61f02155c5330afd07362318e4880b7153c0e64057858e14d46f081db1ca2017c5d48ba70a6a37840e98e0d05560a040108027002a006c0ed8e5100ae427433090070a5e391407682ad1a620a5c02d92890231015e29a8de103b6394402b805f82924cc202bce471c9603b41568d31052e016c08c87390e921c7429a8de103a6383415581db1ca20a0402b8e4506864d6402f847b0e7d015e02b8029174e2ea41d7836f06d614bc1ec8661020e354c72683ff268e31529afc3af06dd14d634a8534a6bb36b4722535999ee05049985289a512392a29acba9174e0a04239866103a20a5c1568d3100b603b47d88e4b0232009c0e881b70a6a3914944c7390e62016c076928919ee11ec088528983a246ca8d6c1b3251206da156c1d1174e) (ReplayFast.packedGroup 6 0x15142488e4f01763284044841701721cb41be4117820e47ea053c083022d016602c8d7d014e4d2c67b40a7820a392c09780a701da1054088872f0e6e048220ac00500fa00a423d9353165a3912090c1051c9604bc076811a822f031405240a79c92029c0978e4b020b44b400240a7814e33dc02c934b1af9036611385b2814f00cc022800500ae03640538fa5073e03f672880e183e238c2053c0d118aa204c02cc04500ae00a409680591aa6041c08280f919ee00cc0538e4901aa045c25f40d98e7a1fda053c0591aa603e467b812d01da4b0c39c873102220364002807900fa10c202dcb2d06d5016607692c30e7a1e7402d8ca1014e3924070805901fa4cdc06cc0d91c8903f60028075004202f2070c0a71c92011409680ed25861cf402d8ca1000a01f402b802901b2391401b8fa5071e0e6c7238e51084a0e2c2b9844a81b33934002807d005247ca053c045025a03b4961873d0e721c74002807d00ae00a406a8e4d014e39149948c55209e0daa053c037072e3e9202dc0c7238e103c07692c30e7a1cac39c871d025a0114002807500fa015c07d8e4f002a391c2468e4b0a064c047248e451c9a0fdc22e4015811201d403e845f1c9211741ec80a518aa0fec726400580ae03b4014805b01ee34c402280e11afa04b40028e49014e328406380d91c9600540728c55006203f472392c30e7a3e941c78e4525fe393207ec0e11afa016c07c8d5301b2392c0538ca101ee34c42468e4f01f70224063812d238e13ac0aa40d981c235f40538ca1018e0014724805b01ee34c4096804500ae03b40148e4d25fe036472240a7800a392402d80df014e31540be8e4c814f016c0028e49002a392c0538e4501ee34c40708d7d025a011402b80ed019a03669808b22802b006c00a8143076201fa053c0051c92016c1d58113265d00160708d7d00b603dc69880fd01f6015c0768029022e090462a8121006e391400280d90f82006c00a8143267500160908005082a3944014805b01f603f408b80e11afa035407b8d31025a03e46a980ed004e32842978e4708be104c394878b0e760de405381188a5f048401b8e4500520e8c1b58121006e3914076805700b603dc69880e11afa00a407d80fd022e09042978c54824300a402d80fb01fa045c0708d7d01aa03dc698812d008a015c076812089270e9c03f445f81124c8220ac02900b603ec07e811701c235f406a80f71a6204b4022805701da04840148037006a39146d68de0822f0e341cf83911ca2045c723424180620354096804502434b043824117974e2ea41cb839d1c8a392c8ee84930cc103869a5805a814f0a5c20a405b80ae03b400d801519ee016c72880a7022e392c1d0845f0242090409c80e11c9203a4826807f1c8a0e9423d873f1c8d038622f82410272045c7258cf71eca11ec72280e10092010c7238ca10746036c99740e199ee117c07f8d530482045c7258f650242016c72883a1014e00cc02b80290e1e1c74804807701c24d4c62a904f87b24d1a804ccf70042117c07f8d530482045c7258f6508f6391472680a700b639441d08057024200cc38287250272006c00a807f02f20e8c62a8e47010a4c847c44f6588be090409c812100b6394408b8e4b0742029c67b805701da006c00a87150222012402180070e6a391c650872101b601fc1d18e4526924d5a120c1171c9635f47b2845f01fe060c67b812100b6394408b8e4b0742029c02b80ed004203943c78e4508f61c54024804323f2391a090c0c308be006c00a812100fe04ec7184121848201ec0908e470186016c72881171c960e840538cf701da00841d58e4506864c3c3cc8377081e02f46508f83818e06546be42419c92035406893571af90486061845f0042048499783a506fe392405e824088bf045c72580a719ee03b4698845f1c8a11ec8f3445f9a62045c72580a719ee03b422f8d7d23ce3e0c55c8e309f073934014935307ee3d962818e48965b0fdc726445f9a62011402d8e51022e392c1d080a719ee015c076802908be47fc39c87370e620444726817918aa478472483ab07ee4d4a3cac79100c11e3e01483ab0a6b0fe41b544bfa3ca1c1222fc2971c62402416244158a8215149aa435f87b20292120c0cb1941045e08b8e47074e006c00a8f6500e62cb208bc0a700b6394467b803300ae045c72483b1048234c407f813d1aa64cbc06180df1996328439491b1082e1052120c1171c920ec400d8015251233dc02d8e51072a0124053803300ae0d7a08bc05b1ca20e5402481171afa029c67b803300ae03b406a87050e6e117c1208d3088bf045c6be8501082b1244727435f8e0a1cdc0768241a3d6046208bc0a700b6394467b8057003600540a381171c920e7c1208d31008a0d7c7238415209e01fc62a80c301b6478465087250826020c05c4415875a39149ae803300ae332c38f8e4d02f205a462a8d53010a4d221afc2411a62011402d8e51022e39241cf8147014e015c00d8015074e413c03f8c550186036c8f08ca10e4a020c24684151c9d09068c580ff1aa6016c72881171c92051c0538cf70066015c00d80150052090472283ad209e01fc62a80c3010a332c165c71f014a0f641b54241809203fc6a9839f0066015c9b18c55010a034482b9348814f33dc094812b1a62029c71841178762045a053c1250595)) (q (ReplayFast.packedGroup 6 0x1f8a9d8c0ff00ad4ebe1a483d6a75b09644e3464584e61a0c23483bd0c894eae2b090748a8f07042a34aed80ea01cc16644d9a4ee20ac17544d789ae136432f85b105d52b8e17e8e3095b32bb456c855f15c52b9e2b28ae6a75327040e0895e88030fd420085b2a74f1444344918b8382462a9d2c7d10c0d4e7e339835d273e38ce2348e32a14b417c3d490a4a44716d49114e33877a13326c5ce731c660cd46c551e18fd6079c8f0826d261603ac20253a38b6a159490f87dd0c094e8638b87dea73f48f4296539d86920dc29cdc1ed05994e661d6836ea72f17943025231a46214da9cad36726e60daa9c9c34906d54e462ad81a50a714e3e12a825914194e361988d92a717050c08a538980a20e1c016538783c6072a9c2c55d15d549462da855d24a21f748ac50dd8b5216b42d890dca707158456b4d019d46340423d8e90a70338e41998d90a6ff39e41988d90a6fb11a4266537ba69e14dc1d493748adf15bc0f385388a9b20442a68538a6f3160429c537786d64dd693f85810a6d4dce9b3807d075e06cc29c5371a48a16a47974d839c960cc46c1479f862e257a2a3c6810bbe15842a3879f0d354dbe2dd8220a6db3f5c924931ea6d71a9c234880ca6d349dc41582eca6cf14fc93f81b2a6cb1fcc3fe53638b9e18b29b0c29d049e1d743b7521784b2485a514c6871e723dc47e485931f7114d633f8687145111de2de866d0a5111d62f2853487a70f4c94784d709b211dc1ea802c8347071c0d143d388ea0f4c26a535d879202cc9adc5db08154d662e7928d841208e2912d22525194d5e2e587e10c8e1b2a9aac1f10b05485e2f085b5251a159490b535385e206b491492c920f14d2e17e825503ee424a99dd1650b5240ba811c3171ce51dce0e090230abe1dca8fbc8290b2647da99bc2092489404e12c9012a65319d493dc565263d473e2ed927b239e08f2861c3bd2185492e9258604a03317641049018a6431d5c41a50eda1da3f228abd213203e455a914c27505ee48a2975c56525d54c7e341869aa31314648c451438d62450a8b9c6b122e53d0e3528f42855b04cc15650e3871e438a388c1d70e2148be275922ea44319d491051df8752477a84fc6b1213d482617892089e5b0e5c79645358b6e14d298ac2f3262903f633f80fc848303cc12051a3825a468a320c58d0c8142fe23490bea1b319cc86c52c18bf24b028ffc5cb23fd10c6185843088bf032c22f474d819e1d32987c12f02354c060988110a3b703148ed50cf8d02433a1a2c5130689066628a8198a433174c90c51e181c64782155c1eb055514ce0f585329b6f07ac6db521f8b6a487a949c5d125254bfe0a08114a48317249205197860e465a8c6c6932319467e0f3919e8fef04ac3fb47e18bea1f823fdc68f0ff54a1e1d19286a59f0eb495551138d16444a84cc3a52131428e0cd90a29f430e8c7d04f8f807a3e3a960c68b21cd4a462b686fa9e8714447a18feea5130bc412c9208a4d30bfc916c25920f60ff2817c32324890f2e1e5902f02ae0baa83cc66b20f148662729292a0671bc47bb48278166145c1e48827081616cc0ac815d06ce40ca904c31324564c628ffc30b0de21b3a8fdc30b0d9d47e681288350d7147de7b882d4a3e70f2427084d8a3e34d3c2a851eda05a0b628f5c5850b16474a8f3c6930ab140de0f69036a3cb0db401280b4a3c3079c116826ea3bb079c0d951c78766188c0f78582a31720343b5829c85570ebc1554f2d81a20f841b28f2d0151155e3488556a16b01140978712a09f01f403b9284a09b037c21490b48a6714cc0db500981ba435a7e8c5a90b6210f27c4c71d014d3e0e2ce85a904713dd60f78f748137027404d85b284d303ac1344f658852037c22e4e178bee0f142e685b29b5b170c1de83e297531a3470b4b2d85fe421486a90ce90270bcc91647c182b6055c7ea479b81ba205239fc3bb07c51cde25b869d0c7611fa2a7cfd10c0d14d612c86048a5f0e941c544bfa36203cc2a744a58e4a1cdc05c800b023109462f28250892f17449484431a2d2176432686d0882b210c36d435988de136a090c5b52431041623784f509a903f6332863081c317cc2a8405b81de47b202cc12b23ed015e09d82a5024d003e1b5934f069210ca002c005001e03f200ac71d268d003e00a8e45020a392c0078e4700b234c4002807d0052128472784fd00b6392202ac5c90a71005600a800503d238c200ac005002a016469881051c9603dc67b847b001e391c02b805501da0ab46f08523001e391c02c8d31094a041472580f719ee11ec1aa855b133614ec2ce85c90aa6267c2b0899c80af016469880571ca20e841ac405781c20012007c0591a62001403e8029174e2ea40078393071e0e547258e451ca2477424b400f800a003c706801583c638c2007c00500ea00847c4800f081e016469880ff1aa6012402a80f719ee00cc0028057024235f406387130e3e1ca400a4121800a017603c80750329003e02c8d310092015407b8cf70066001403c807500ae017400783770f323e0c382405d800a01741be854501f9017602c8d3101fe354c044804900aa03dc67b8033000a01f402b80ed00521e6c3cc87010e0a0d0c06580c51c8a392429a8c5480ab016469880f719ee03fc6a9800500ea008402e80550266392c71881e3092a07c47068e471ca2) (ReplayFast.packedGroup 6 0xf429f42cd8dfa0b3450f898112f60c242e886791d8e274c12e89d306120b1c4eb4ec788d212dc33486830d3a411440c87c90f6e11fc1aa85370ab63b1c90393669d8f053426689390b224db250fc4b70cd23b1c50f8a8115124366341850f0d3a2064139936a9d8f19a449c897d15db0bf429449d785fa4f62166c6fd0612275c33c85d121b226ac37e830913ae111c37e85d10cf212dc822922322362bb498182cd00f6052476350d9896e43642348669208a4eac3e488191c661edc0a6847f240e46ea86cc4b7077a19a42dc8447246219a482286a10f4e462a4ebc4b7061219a496089d7145e27fc56286830b8e1a7440f905f035a451a4ebc44721b216e44eb8a2d04ba487c2b287971002182a86cc4470b7212dc334868324f61a744fe881f04ba436296ac5e50c0d4b0625b866925824b5440c93ab8cd21a74341895aa5ab11a43db847f06ba26d2960c4b708d219a436f92310cd21a743418956a463111c2dc83bd08d2207c40c88210f523f8c3db870907ce38cc240850b0142053408591d1831e060a8ddc35526cd1b7e33491d08c8b1b7c32289630dfa1b7c322830b096e46ec223896ea37746ec88d51d186ba42c490f51bba34a2ae471a8ec788ca3b1a5e7c6832375191637e830b0bb20824322902f0d7e2f3c25b91d1208a0b1c3c287c9223648c47a4830f0dce4b0419c5231829a05a46c48501229225ea8e8c209205e48c496a8f4923a20b1c37381792582362296ac209205e05a40b7823f047a079c0db82c72502362437392c18a0239f25e7c6fd0c8a1afc1858209205e19a425b92c112b61a0c34e88191fc626ac2348e33206a05342748f490d1a1b945e752c1896e1bf41858209205e111c163911a9edf3dbc798511b9cf239dc98e83b1223548c6104902f2582474416380af246239e2960c209205e05bc11e82c71cf24b5473b5231a63a39da36fc6fd0bb21b7c96086792462258a9d2c4eb210148c64b784b724614dde2ad915ca583258c4b78447096e4b042858335277a25aa960c7d920be487c4b55231a08a488e22385b90f4e1f5c400850b066a181c30585912317156c91850d98bca4e92822c6690f661ee4350869d0ab618ec82285369ff31a0c34e4fdd88d2436271acab921a1327e4b7896312d216e4719844704b217947fc46df8dfa0c2c55285d90d5a082481792e70c8a1afc36f8f49219a481c16386e70dc21b9414285b3179e256c4aa894f108e111c7fb845b193e25425e7c5d90412433414282711e920c3c185920725ce40bc5e789f3024e0454814818313e602bc055826d00fa019c26091a6979f17641048aa50d5a16cc185902f25ce3f6411e80af015620545e78069003e502c9bb9088979f1a0c16386691fee00b41a692c1179e26ac4de86a708d2462a64fc4eb1d3d2f3e12c93ab1c6a327c71e8417131d1b7e37e830b04121764322816f047e08f40f3902f13e609b4166807701d6130436f895b129e12dc2238e9a8dbf1bf418586450d7e082481785d902de08fc11e81e713e60b3413680770982018c0ab81a502b64b9c55286ad0cd21a0c36f8981244650a44be82e103623f7236fc6fd0616082481785d9047a27cc093823f03ce09b403b84c100c64b9c5528bcf0dc61b7c3729281234d50a618b84b71d0d2f3e85182090d5a16cc5e781b1005a0d241a692c126e92f3e8fa858322d20c3c370855304e62f3c4da93ab13652f3e341927b0ee626f2322c6fd061608248178aa50bb21ab494986d10862193437282eb0b664e74322894f058e3a441ae89568c8b16cc9ce814d058e19a4a148e9117962f3c1ae8645134d50a64c0897d284f09642f28c12a84b0f2420454238f6611fa3f2c5c521ea09540fb87e51061508628885e9077e1f8aa0fc12508e60422a0ec1bd20d1454628891508f5b1eb423f541b8abe2a4a2c3c2f50622161a890c3172241506612a894aa82f04ec8075415a69e14daa09c5ab0cc150462fd8550a81f156c7a847ad8ab60d5429b46ff8dfe1eb2a06c32b0579407e80f90f4a817013c0288558a81316c411d54078ab6501a2c3c6830b0d501e1aa853aa80b09544a2540384aa27fa9ffc68327fd50061de83e6a7ff09cc23c53fd83360afa9fdc19b03954fe63469256a7ef175429d53f5864645a29f9c5d30a6d4fc6019803709054fbe2b086810d354fb61338e4ca2c709f4191916324e94fae1919370a15f42bc29653e9a0e6443498f42d786220b5a9f3c5e90fe54f96015836726cd4f8e140802ca7ab19a49ea521f86ba487a83cc2f120f14f861b7840498ef3c3c1f08c76a7bf01ec9eec0790b051f963aa82208a5316ec0d68565244614a431e87e4a7b716d42b286028fbb1f7430151eda3da38ca915c2f3245648a29ecc2671c614ca62ef856126d9304e2da856518264ca289ac75d0fa2093c30281bd22694f5e100825924560b529eac5110d024daa9e9c5f90d16154a23cc66908f14f461d6836aa77b17949de53cf8b4216c411f53cd84ba204a9e5c03d007208da93dc66906ba49ec90e921ea79302c405680baa78f06f42a943dd87ba181a9e2c3c50811490e2da92429faf17942b28fd6a7870c4c4b953c18052058208bc11702c14efe19a832f1b654ef61ae93a2893f173424f53bba76e403a9dcc13b2661462e288918aa76f01e40398264a76b038c05a53b38b8e)))) (q (q (q (ReplayFast.packedGroup 6 0x48c432584d48f2b1e549a154578c8e1f82a2ac1c10eee1db414e5415a82a1552a29c13d0a9551462e586790a6d513e8ec904d081151062e49440a7f30ecc22e53b389ea4fe226bc30909ad0eee35481fb07764eca860c66921815136348838924aa414c258513f8d4e1b5441e913f1075512e28c8579185550463499410a463175c9185449a2ba072aa23c6f10ff5474e18f85ef0402474a407c80f0f92131aa22d25b0b4e0412a21c79b086d51062b68628a4df16a411e524d89c249ba8ded1bd1f6d0f5679c8f71249905760ae83d509b950fe2e7823ca7cf14449f3543d8b523ffa2a4c5e70a91445e7f18707222e4df29d1c355274550ee2558b3709614de67d38182a6bb13849ae51f985f247e27d5cfab22914dce0d9937326f102f606d80bca873057c866543789c647fa9f1c27f27c550d63638e76a86704142d38ec6a86348d41b983ab0c5550be33c8538a85b169ca07542b8d1a13d494c5429a62a1d3aa13c5cb0de21b22a11c67f10154dc69c08e86a27300fc01d8d009ecf13540b884dc8ddb1bb49b886ee8d9b07dc12a913889af057c2718f6709ae1b9c366864b0c9a4f72a07c46f09ea13729eec15f09c60bac2d884daa7b319fc98153bd82be3d529d5c4e31ead20de41b8a5ca72f3dc4914525b8d1a496a9b8c5f50df94db671a8e80a6a70e2487353038636487a7a1c5e71e8514de2f98536a5ab17647ec86210a711fd628885eb03821fd28f8c56d22b914de2b691f10a6d4b0691a83730756189a93dc7cd1e6149862e19156a493346c791847b1e0948ce0e08548a463137c368513f901e3f8c89f52238bee11443154fc78b763f1a90fc5ef1f914806349906890170bf4405475185fa4d2c12a87508b2f0c5433f86a504ea0bc42cb84790c831ddc41e924c8b2f165c32051f9a3f21fe28f0ced31d8611ec68651d1875e4aaa8e0c64b096146ee25584a908e20e2a6e0c23f033637028c5c1e104c9451e28883bf27cd446e1e484e10209443603b9200a217175c27283090d9d43660af8f329d8f13d47ef4de58ada18aa531c5cd08a24f1252ec301224128be33491c11ff128b622883c5080d27fe22883c521ed27861d5837293b743547fc49d9860e4cda294c3110a523fe24e8c5fd24e914a6411870b06710b5e29482d68f8b0c1c8854529a21a3fe2166c6fd059a175c272852913a219e424b8309096e1f144b749d189ca274425b89db13fe27644f08945142f095490449e18ab61a3c52e89e10abe06b453185f90aa6099c7cf82551bc927fe25b830913fe0bf44a249db896e274434785d709ca0c2c0598a2d13b6281617889ff9d9e38d473d49db896e29744ec855b0abe446c53149d189ca0b1c25b89db142e0bc473d830b13a22b1451789ff06224d4a4e8c4b7058e19a423489d112b5276e25b82c709ca0c249d588191d8e276c17e8e7a93b719a44ed89ff140a1a0c139850f26d5285e3348a5d142e436452a45298dfa13942949219092e0c2494484b7126e09741339146993f327c7fc4a5b8a964572294c6fd0a524a2452d50c9888613ac93093a4a08f43249d24a5b896e411c27289d90ac213944ec855b14b60c2c1338259228f399471a8e3a94b7139452d82671282097417e8e4c94b71a3c2eb84e5016628b452d911b8bf22ec42a992871f3e4f3c2055047896e13942b289d8979f051c0ca4a2d864610c24ecc9d9157238d49aa8f20943f0c2450ac209205d14a6944852893b3411c75149d197962f3a294c669096e14a44e88a1f14592746a1389a68a531bf42eb82c709ca19a44ec86d105de0c241859147142a14a44e849d98dfa139436082c7228e12dc7518e7b05fa446c50a8ec713b1451e23486a7096e19a47fc8bcb193d446e2b290479d5a3f5e2a583b527b93b1e800820923c1327e40b850b8d0648ca166c50b059a26025e7c6a904f62f3a166d28905992ec62fc8550943f16d42b286a1103e1f4428ac259272d142e285851493fb0eb41b94515859a14544d549d786260bc444193188b371dd498c4515896e1bf433485150cf217443e24513829e0544289451588d21aa44da89fd04020d742cd84eb08fe17ac4c887bb143e26f2289c4690cd20c4413d86831ff2206440b87b726d61da49f884810a26145414e829f008e275a50fd05f281e45724ebc7010256411a3e2d319208a1dda2cdc3bd08d2143c2df835d2846166a285c2cd0a16191437e89a70cf217443e2450b8cd216e425b8447077a1b7c924850a92fb19e42e8853e8f8b111c25b85b90dbe411440046df84b24b52322c4b70cd2487c2b286df20be18ec40f86988a171aa410082590bca181c3ff82c90c721a72166c645059a258c32282cd0a1625ba3cbc44109d61f12285c4b70c8a0b3437e85b9088e142c4ef825d25aa20043cb921f14a619e42e890448a1712dc32282cd0dfa19a43538469077a099c22385b9126e327c12e81f70bca053430388010ffe201c3d987a505921c2424083e71762142c08580a10d8e47423e2c7c51e610b3637e8309059a1a3c81782e70646168c0a6937109d2275c50f897d1301287e13e90870612287a4bec97b22921f2c3e8897d1fae24e24ebc27d210e053418489d7143f19e44e9917293af12dc27489d7135627f67ee89b493af12dc2dc84470a0a1f643ea905f0fa23f8c90f8e3313fa095496a49d3807e) (ReplayFast.packedGroup 6 0x459ea38838921f646340928ff6a2231b6c36c8593236d419623d8d08a0bb42f4840504b88a20f142fb908b08664f249438a2c9f5711a41ae84829e9b15744df4e978b6a0d741de8f31088e419273ac5e10db52f667d5920c97833d4482e86b6977b11a42759264906f20dc87a4ad1875207ac2c14acd85ea1ae23f7c5b72419152602480470a911cbe3f7872e957b1a042db856124bd2ade9db902895632ac455e855f156d29e69758a7888eb20c43e88474955315842ae8adc95473cc491e917e94eb13847ab44f78bfa10ca26ac3cf09ee1352532cfcb22ce1b643e6863b28e9292e2e7904a822f026c08b4a2f81ce09ba501c3b32681279e335869a87830f041e1801093a7110c7e3492f8cfe1b52406c2730cee2032491cf3926050dfe1bf84348c5f18ac31785cb0ded06860d081c88f3703743cd9285017d235e1d6803f0096037481b4823832e1c42410ce6719f211ec72d48198cd61d8c3dc91cb272251e23dbc3331d1d1d8637b8628890b11a423f447988f2121483987610ab60bbc33483090616279c3db91cb0ece208ca4147b7834a06b47e18a608ec30bbc3349073263e208c3858309061644844f344798dee12141778297058e11e43518bd527fe20bc8a944df905e1ee4a4144798dee12141778297058e41cc5358305142209cc3418bd917aa11e43c29120890b19a414b82c720e6121437b8bd91d022f5425b9483193e208417f846708d21c24535892f12662b44888815f15363d5426c8aad09d23d32242c297058e137c46b86fb2906206440f905f096e09cc8398683090a125c271876114b21e5c9ea8a4b23e229923b0d073052e0b1c26f88d70df61a0c13994831032207c82f84850ec20bf42e5867913a6145c40b8769096e0f6435586690f6e11a43cb93d528be28bc0a68355240e42dc9b392910412433449194af15511ede24b84e30cf2280c96a829721460c5ca0a8acd20e11d8624b84e30cf2172ca4188230e1620643b082730cd21a0c5e08bbd23964f6c0d28a5925aa448450144858f6e12dc1ec866914ea0d742428e7513fa39e253aca61122624544028ac9096e19a43cb93d528be2a8c56b814d26a512161ae848522fd235ea41881904e619a48398683052e3abc7408bd505fa4dac2718a0314b245c432694ac8f130bf474044df852e0b1c139866920e61a0ca4188191fc6137c52188d711b62014542936b27aa4e942878bd5152629d4a598a8c89bf520c4108709103212dc139866920e61a0c14b84e50bae1b443268ea31cf62f2c17e936b296a1e2426f83c91eae13a4246944f0a0a3a5ca4c8cb2a96b2964a568a02a96747c437d50d9878a11442014805900a138c86c401180221d1c0a954b19e6e0c0c0d69467a8ce20baa57c285228952b61969168a95711dc82e9102a8b31f642825455a0ae4b929ebc7d10ef141fe0778714a0e741cca3991a8a0e70c44a39827b053e1a0c17893d720fe515455f877715761db43dc829d28b24c7a80fd01f20e552a61de87e2a94f3f0c4088552a92719947fc88190eea1c1c7dc858b0d6d512e28b944aa7bb0c249ee51478d4e451a9f2c5d327c9127e357849ea42f0c6c90b4de58b9237928a0c6af228145fe339917e8a931a142a44a2d8b9a28b27a8c6731ea1068e13f81a2a2b317048ac53578de24d5a80cc3072031432e1da90ca900b138c184815f05d61934a498804a94b011c85c51058cd64412a51c5cd0c5148762e0855f22b2487486754a182621c52a4fc5bf0e7d515613d945520fd51463489450a93b191c94c549b876211728fdc5d923f52ec63458bb0a933104c4cb50978fa64282082c1051eae425aa47d48f2205525e2e889d28e7f0d7439f4827a7961abc2708826a92b15b429d50c18abe430490e8f78a91f157ca47473f88821cfaa49c5a10da152463e89490a4b3177c2b09258a923178c2218602a91f43547bc4f958d5a1a3433084b11f2a04f40808126a91b0d542ad90b6a91727042b089c6a7b712dc234866926d64f6a92cd2591ef14f6e38b88190f6a1eb63d68f78853f0bc414f4acd83822b32294c20105a9144e2f1844327b50b5e16686fa853f144c13d86830622520c40b8769053e20643ba84b70cd214a416b82d5025a08140aa4513a906206425b86690d0609ec289945ea8e31a44a385489a0ba3edaa43c2f1051d51ce1789472a90b0d1c1b64f458cd23d12a41c4b70cd23fe2a40c5f7086d51fe31f9034a8fb18dc81a547b888e16e43034de58be637928dec819102e1c1c79c91bca28b17dc8a24485851a1212a3cc66b263d19063dc864094df110c2238a6ea8ef13bc7fd54158be65052a3ac4ed206951ce13d868323a551c61c484b08ae303e49c545558be615521c0c5710d2217cc1c08550a8df25948ae896ca8db11bc926542da85a3b1aa35c20904c943b68f590ec9ef708047bd51418a324502a34c5f30d2215b42a853538bf6481c3489352a8c7006ca3154418b9e18a27bdcf7b05a950f62f99440904f50f441353c78bf21a2c9e34533840e14caa33c763051d51969c4855893d316744f4840b0756118aa31c0650229518628885eb1f7d44062eb9100a8bf3f8c23484cd0b2a4daa897c50f225e440aa2ec38306a51536323854ca82b17242b69414a30f461c417545b898212b2a2cc55b24631a44a0e514188de450226fc3c909be)) (q (ReplayFast.packedGroup 6 0x53ce5528a090a2e14740dc81ad170d53c628b85190a361b1c1fd903702f2536c1b8835d175a2da4a76c33517b94a8e3b08ae50ab6167c2d28629154a16b432e8517140e2b7ca7692a329e21b1c0b782eb14c205e417992fb156a38d425b8be2a9e3145c3b0859f154a281c32486d10612285c53054ed8a2e1d8455294d58a3a06e2951c5a50b3e156c57287610c522a9428b8a0725462dec57c821916fe1b1c5c352a3954a145c50392a315f6085457f86c716114a8e10b821b29aa2e9a586c76115ca169428b859f0a3201dc03a857f161a53b431584591376145c28d807706da14745528075036a469495154ed80ee146428b80750afe14743b08aa5036a2b942d285ab0b3e038c075862729da28249559279206e534436394ef0a462c0c10d8bdca9df2e0c57c83e1170153b628b89ba961b01dc28c851700ea15fc3b08aa515ca53c4a768a0729de16942cf8b0ca9e301dc28c851700ea15fc3b08aa515ca16942cf8a0f29e22c363158b0d176953c603b85190a2e01d42bf94eea9db01dc28c851700ea15fca7694ef81ce03ac5ba80770a32145c03a857f26564b42a76c66700ee146428b80750afe1d845528ae50b4a167c3158bb508b22c344f5925513f54afe5b0821516c92c3628b851d00ea03940da8b0c8ec31bdc95f876118554afe96692bea9d70bc453554e981c608bc81f54e795fe2f741f08be0a5634ac459c54e595ee2d8410b8b5c965b1a0459654e3876a4d9aa70c2ed0619537e09c8194a9bb2ecc5c3821716111f9618087e4a083145c28e803d03ce41040da54cb8a32147494d541ba1ea441441747618ec24afe37b8bd6a06f506c54c4a09941e157c5044ae1861e0ce23b0c55b0b3e2b942d2876115c21bdc81b8ae50ab6167c2d28627257e0bfc5f552bfa9962e342918c03207b0eac955503795ca156c2cf85a50dee189c0f685170a32147456b9037181a15140e58ba2a06f145c48a891301d607b41d2903d206e4afaa6dcabb0abe2b02a6cd07b21091f063e082ea95c3145c28c8ae115d6157c57851d78a32147494d91d6a58b4b145ae54d7a5b62d929c2d38515c12c365c58217161902b62d5859f0159405628e851b20295226a44852695cb1bec57254d58d8e2eca9c1c59f0c9205dc0bc86d095cb145c28c857915ca4e0c61554cf971a2ee410b8b0ea70714649c15015a51e40529c1d3830aca157457453838a2e14649c18adea99b18045dc52fba5f62d8aa65c5170a3a08ac978c1e703692df65ba92f116c12b965be8a6715ca1be428b8adb0a3a2a9450681b905fa06b41848b7e95cb145c28c8ae496fb145c28c8b7d15cb15e45724b7da99a1be428b8adb0a3a2a9450681b9035a2df2572c51715b61464a658ae4a99b533ca6654d384ea19d40fd81ad21261d9414754d1970e148c5fe545588120dc25e0cb6916062d44066813128a9002e2de8131019a1c4c7d2882d0e3e1cd45e080a300164c02a67c51715b6146457289c50abe533c5529010a99b145c56d851915ca53342bc89c50abe145c56d85ad0b3e4b2c5c581ad141a08ec0c08c22a99f1bd4a2554cda99a145c56d851915ca27142af857917d1533617982f5141a2a9457752f981fe4be2a65c9c50abe30aaa64c5fb0712479aa63d32b298b0ec423154c387664d9a81cc3b1207153062e29316a4cf00ac0e3838a875f0964736400f875e003a491c923102d43ce33f84ed0cd212dc87992669ec7461c35b4f0ba7c63d8a668cf1519a2104c78554bf8d1a11bca5954bd8bfa0f1421e54bba02e25b2806c5f700a2012c1e2900c9e6b1a0479a492f8bda24baa48c5bd202e1574a48883ea97317e4345940aa96f17dc2d0841d0c4d48961d383b1086546fe33285b70bc219fc8df9225065e492a912c6650cfe48928dfc5b70cca46fc98b54b58d0e0c6483854af8d02430226bc96f09ae52baa59c04d00a212c2a57c9c909de4ef44c854998d2a09fc3305435a86a3a7226bc96f293213a419184d7133e21ac434895b138e19bc0af84d9060a20de41b8944a93325bc0af944ca9270cd41998ebe89270144249548f824e516aa2fc3c507f20d1c21b5453935a13b44e6544f8bb21b42a26d40f0b4e496aa17c46f28993b3e37d91fa9a173b04685847b1d9d504e18a92288e1b4c64386934aa3231764183820923221b42898d1310d7144de05d90d7226d4ffe2778992a7b715b4a1753d58d5e504c26e50f18bf2071c8f34fe788d243c2056c0ad08150fae28785bd1fce42121f2c3eb0b120f929e4d31927ae14529c8c2f123a54d9e28c85170afd4d4e2db86b6a2231f3442087cf204a44429a0c1eb0369449e141820d05d91fd633888368c6307dc12a87f48c0b1b148938604849b1a143184249849a0922934c31724d14c7e2ff86faa3ef190c31d863705ea0c54876d1eb21da47dc35b4839878a20e2568cad10ab13e3e7c7855915a2154a770c5011dc14bae14f895ea08f411ca41528592d20a7c4aa527785ea524a171c2e324ed439e2f990e68e7f16fc39f8f50a4bf1a04a4752559ea2417c40f84b71ef218ec85952398806060420341e183c209b226fc4df220548368ae925528a651c28dfc67f237e20ba110d20d0a12034c0668220a41b035c0688220a36f401c25650f39ffa43ca8c6d007057d1f6e18c87daa2230c548884fa99f521b6a39fd2390e7d) (ReplayFast.packedGroup 6 0x2c0e37384fa8e4f30aca668c16845f145c94341378cda16f4a4440dd8e4e028a03bc077165614641178b9717f62cfc09b80f709422fdc024839317fa05ac0bf817502fa2d445ee8b69160604d401880cd01ba4b94093871f0e26140c5fc8c03178a4b2c1548f7f16612fbe327865b1783013402884ac975b019c0349366972f08bc2488b3e96f313e437b4b3f967e2ff403b8b2b02d605d45a88b7916d12e06025913a96f303cc03b8b2b02fe05f45ee8b03010a0374972871b0e820bc40a94b1781ee3f522bec61f0af108be5fe857d00ee2cac3a58bff00ee2cac5fd84ff045d025602580948e97050c54a457d97f22ffc03b8b2b0a0208be0ba8b6881bb084c10d821917024bc45d640bf810a033c0514077978a01dc05f8b6901ba2ff45d6817129d9070e11d830c817f300406e407781ba145c28e80771606467c0b68b7880ef03749658b81051a2f7403b80cd02ce2da203bc07701ba02fc38e81c30146020c58b904d17fe403c0a4814517f613fc5b441c380ee084c0e140dd817e1c745a880dd160608bc2be8bac845f033c11792e28afb15f48e48b688afb2d4406e8b0300ee02fc38e92e5042608bc5d681c383da03ac13786251805037606e92a7051a070a06ed2cb17020a345ee80dd29d22eb206ec0dd162e09141238b9717de0a8c7bc40dd96d200e403b810b0cb6197428e851b0096023c016810902764ab45ff84ff152a2fea03bc74b172e03745d68245162e4ba403b8f970e962e5c06e8bad03aa011c2be8033160608bc5e0407781ba2eb43a58b971f2e2da45fc8245162e435c03b80730a0613045fd4f9781ba2eb405f8f970e3a4104581817917f9410611792e316a230060b48bfc845f145c28e8213042e47345c040dd817e3e5c38e80dd162e08bc581808318022da4051821325e24aba600c0dd162e08bc5818083017e1d2c5cb8f97008e15f45fc871d006604c49518b81014e074c3898729088202e2117c1ed01c6300411782649803147428b8c0081bb4b2c5c080dd208216ac2cf822f0302100c8e240dd80661d2c5cb92cb1702074c2be8047255e0a345ee80dd04262f040b88bfc81bb037481f52af970241040bd8bfca0830a345ee4f9797f2145c28e80d701a203545d68b0316d205dc600d19f16f32f741468b808e97078c7f2457d871a15f205fc739017e53547bc457d8a2e14642be40bf817e0b1a2bed32716f102fe5cb94c3054a02fc5f7864f0b4a1bbc18d826a817f02fc099849117f502fe1528bef052e1d2c019857d1f2e410460080bf032e070e9658b80817f092c0e18b170a8a02fc2178bf6a08315f41528bef0276011c0f8824b162e090c05d8bad0026023c9968b03071a4b1c3874f9783aa075c5d692af180115f609d804d0a2e146403b8f9703a607540eb8b81175a3004820857c9f2f030c03b80470a2e14643878f97264e3002a61c2970e72530aa6ac2a9052e530e9768b3ea923011c0eb870ea58f03440628bf9162e012c7ba4f979f2e0e5424a8bf6a58b039ca6f52af8a2e14645928c02a54f05dc5ee52a3a5e2084c0514bf397e62efa92ac1e529852fc62af855d13892b96277949084d709ac18b8ae484d709ac4b04bc38a2e535207ccbf116cd025601d851d0a36025407c802c95cb2b94135832d178546e68dc8b6aa07740ec1d0839f181d40ee81d8c1ca443145c28d92a6a3732d7c2a28b74a1830f641b84b8b971630aa7cbc39b07422fea7bcc5190a3a3e5a5d1cb03160e11ec5794b8b974615146064ae584d60b1a503d2af16411f066158c030a462e323b0d2c516e914362d6865d0f8109ae572850d206e14341358a070ec22b5e1da854b00f24d9a3b0c51b04d61434503851715ca187c9af8761154a14749a085ad0cba2b2436384e515ae05d40b594d705d6536c7bc90c102fa2e2a860c9fb05e629427bcc9eb05e6290a5c5c67306ba4954a778bad042a283a56bd2cd25e52b269668bcc940f2ed43b08255154a145c5078a0713f6199c92a89eb09ca308a286c26b0ec22a9457285ab0a2e167c32492f10a1a18843128ad7141e281c4fd866724aa12dc56489ea95af2e2c28b8ad7035a2b7a56bc517035a2ad425b8c1d1c6a2f4a564cc1d22024b3c91c450d84d61d842cf86490d9213942864a93876a2a32286c7610b3e192436484e30a36145c1b8859f0ec219243658aa50a320c248d48c030a1a2ad45608abb159227ea286c5190a1a0d7454c89eb15262b2634092208a1b143428b851915ae2b7c5648a610d021a9c234827523723de281bc5a50b3e18a43168b0d97ae07c4a614a8d83de4d9a135c76125462b941359383151a1894586903723ae2d8c2d585170b3e146495a8495259e302420189a5139a26ec4e189870a86430281bd00f02924ada586d383154a4bc42d6865d0a2e14640b7818102fa0bac9798e3529ae536c17e8a08951b167c32486cb03021b22135c761154a4a8c5868ae504d6189481f8bd684d71d8428b851b151a0dc42d5859f04d52a362d585170b3e146420392c7206e2a32963c761154a4a8c58692c704c9536e50382f314c14b1e95181ed258d4bc628b851d25e14a8e2ad876115ca16942cf8629254653c4a6d851929e61d82a6dc6c70a322a9450485170a36139481b94db06e20d745d68b0304322f72a78c59f0ec216942ad8ae50c5618a495194f10a32))) (q (q (ReplayFast.packedGroup 6 0x4822449c8932796173c12992e704124824461488196d6220444989270b9e0bbc5b58039007a19fc5c088c3041208ec18d930304a63cea5c0c67f05de2df613a91d291030c2c44048b580de01b4167803b007e340445a492396d6230445e867f0cce248c34d488191220c6c177867f260620ec3ba87f9061222025b6c4b31e812dae5b5885896bf17245af4b6b86362da44148f39243e19fc4374b6985fe454a5afc03d007e52525abc1c129692d566758d130a06345a5a9c89315fa22225a8cf3b0db52d260228bc49687172429d4b41808a42e259fc63b200924be277892e921315844844b318b9214fa597c5b70d752cae2e190c2964335a41468d88963b1a348e148bd917a2bf4461474f8a1e1fcc3a79092962f43543504b078ce642ca55ec4b715792bf633c94968efb1df49144651809e013432f8651058513c642a84f110c10e8e1d19484954f0a040844aa189d20472546c5bf247503265d980c91639223633f866f237a1a6a3d0c4210e99030e06181930f4205cc0be8b708f43030c0c987a102ca05bc5b847a18186064c32d865d0a2e147408487a1111a2c8458880c916c2467c5ae8a8d03020a345b24a8d83262dc2446c65b0cba042406185170a3a05e40bb888d01922ecc8cf8b3316a22f92446c179163a1e8601c851d0a362e02061c7a1111a030a523c47b00b52236327865b148e12b2061c88d01a2064c0618b6d1efa2f1a3d0c88d01a2064c06187a116da3df444680d1178e1e860618bcf0762223406780c50326030c5888b610f4210a4231862516ed1e863d0864f0cb612c2523c3a5257922360c98af7111a051457e488d83262bdc0618194887710ec3fb47a1884a1d3628c851b0a5d1c8e1d987a0845f07740ed822f174915f628b85190af90ffe0669323036b45f49a34089872a3e9203bc077259e01dc8e885190a3a06d40e88089183a075c0e58b9c86bf145c28e8ba1233e2cc2044c1b51656075c03b874d244202241af850317350d7e0da81d11fc908be9658b7a836b01dc28b928715422c5c523822f160e022403b874d2442303c06a903b0e4622341ec92ab036a2d5c96c9346836b01dc3a69221207608bc58b8b071542291c391888d07b2022460780d50a2e147403e816b163e1c3c38e80a9042606d45c2821b02e24b6a117c0890326022455080770e9a488481d822f0e462cac09a85170a362a9c019870f0e3a0dc403b874d244208bc0448503026a00fc327865b07b20ffc582835f014e2c640258a8c954f02242818aa100ee1d34910903b045e1c8c09a85170a364b5c1b88aa7148e2c141ec8015802a1c3a523c0350062291a391c8d70e462d02595c08900ee1d3491092d0962f01dc3a685170a364b5a57cc0f10e292a9e597816b16a92a865e4808900ee1d349108503178d2a3697c84ac845f08bc03b435f811201dc3a69221019a4bd459f80850062145c28d8ccb0e3e0d7a523caf925962bf24f8c04d162d1d3603b903d0e9927be09a812d1685235e02480471731223659580768e9b4ad404446ff8c4a1bf205bc6c70df9025603d91fc811302dc04480770a2e146c588935f207a2dd437f8b5d03b600d45b6839f111a4b3c5b789ef16c2035c04a90b511ad025604a8b490e3e2dc428b851b25ae0dc457b83d9010a1d324f7cb6d0a2e146c4f780d115ee4b5c5b849ef8dfe2d74a658b5f111a4b3c5b7809516ea2db41cf81db006a012c01f851d0a3627bc57b808f005a03b407b8b3d025e529414b8b6302824e6a4f7cb5f008e2d245ba8b6d073e2d740ed80350a2e146c04289ef0e1e1c741afc35f06e127be9678b6f025e235e7d38b3c911b2dd45b6839f16424ba457b80d1111a27bc0998b6311ae2dba4f7c6ff16ba532c5af804716ea076c01a85170a361c3c38e9009169243049a3488d96da4ba457b80d116422dd41cf86ff16ba076c01a804b007e16942d6859f16fa18aca72823b111a27bc97c8b3d0256145c28d90c1105927be4468af716422d24971871f0e2604cc9678b6e8dff4b2c5b142fb83e23e4a052c5a50a2e167c28c8579151a18b2044c0770112029405bc077255601ec89140a58a32103c7d08b6b08262da2044c0770a2e0294044928716d5022603b903d00ee145c28d935f167e02dc2d285ab0b5a197428b8519045e10dc605808916560f640b280b302ee4e0c5a98bdf05d627bc37f8aa712da0bec4f849ef954227bc17d8a468dff0e7c065855d0dfe1132044c22f18162cac59f839f0196022259fc517250e3012052c077014a2da481e8baf02e605d459f4bafa3a240f460a8395165e2ebc8e48bc6975f00cc60a8043016e2ebc96e81dd259e303c09987130e3e145c28d837118220f641ff80a716092f16095907e8f43145c28c87a096d340f45b647a18c463faa391c2a91ef1029603b839116d22dc48e8843f0196145c28d92ab06e20f641ff8af70106029439187a1089a17fc8868b7c96d32da403b4b9785f61ada5b4c43f0722032c28b851b16d20dc4044cb3f02d205ec0ba92cf0a2e146c1ec92ab26be01ec03e8b970112476c5794b978b5a40a47ff40898066010c28b851d036a2e5c5a68aff17c62fa45bf8089014a04cc0ed9056972f0a348ed8af896d316ac0bc817702e62f945998b2b21ee145c28e81b916a30a345c34b3f8b56145c2cf851b28a92cae28b851b06e1) (ReplayFast.packedGroup 6 0x217e323864b09592166278801f00d20f242eb919c86b3215442f84ef10b213c4028884d0ce20f242e9942506b2218c221886b28d2219c80b883b0e0e43d44f6884490c7057c0b6884b05f23b2242fc8590ce242b44148f39125e21ca42cc87310aa19fc497883d0f7221e45b684f100a2013423784ad0ca61a5442393dd28e6212a278c4fb10be13c442c885490bf13ec48388eb09d62166028804b19a12146798923d1ea10ac61588660909346940ca4825854a0b1a251c13b093636bc09384a302011ede27784eb13611e560038a02802b00c400a43778e561e7405c800d06ed187684c861c8973012425c87948ee31a5427d84a68e9f0ae48a782bc8ad303349a34567872e0e7c77b45278f721db43419479053a156c9e34477848e09147134475994a32741218cc485b71c3455a42af85e6220c91441058f6e3662038c035230501be2c486ba80db1764035c237047a06740db403f866a32a41228e12807b4a6c15f403b800e013441240398cde42f49be402f88ea0ff2004c1711cd9001e00382590011005e33891f8801732ac1228e14800f001c434400980de01b4167806b000e09b408286fd1c81001e00382db10f5001e01e803f00122d0c037806d059e1d3c00380090016246c00b81cb122216f43b888a700262304189915680271a3c191906280170bfc2fa801700de2d7c34590690aa224440e4908510523dc498c88c1064649d413e84a105790026037806d059e1d3c003855b00160024488400b8ce2005c01e803f00de17245af853f0396246c323864d20ea229c15d830f064647e44604009800e0bfc15788910b9e42144148f7126323224460400785fe19c403780711092147c2de9085106220bc41a905f0ec61ee4385803b0ab615fc34d915908ee149c350863d03560e64148847b0ace187c0038339067e01b40358013017606541238c8c800f00bc00380390a063182003c0cd0016001c00480a322fa4c022b3d085106a1c2c01c802f18d243e4815830f0672468c0058d3b0092128474c403b90920bfc842882f0f721d8c418905f0ce201b4035803b007200bc009803d007e02ec0ca8d8d0ace37c46338e931a0a32dc8ac86a10356010c1cc800a8acf00ec01c802f007e15a42b388511e9e33ec62e8cad02620334021808320b121462b38569007600f4291929d19e23264617863d04f204c40218f41096e1c52424c03d007e21245a18862909319c417f855b10b212dc58b91528e9f041443a466784ea4c649649486855f00f41098255035a30ec6ef410580de041403682cf055e1d3c74045259ca6316c10d8de6855f04144428afd0d6601b40358039007a01bc03886f10b0609b41678237055e22445a9888b04b2159471f42af820a01bc44286f100d609b412a806d059e2b8a082c309055e0414333884909c61492424c07115fa01bc2bf806d059e1acc45e88c1114a25b2292c1050a49199e082830900da01c426088b50cce149644290a700de01b416785248ccf50cc4424105855e221403680710d8e130433381052765199e363806d00e21304184885111690abe333830910921b1c360806d00e2130445a888500de2bf4378858327a617e44289141055e496a428c8850de221bc16688969093221485388850bf20c24037806d059e3b1c424852595fa218c10086a9007a00fc287885f10a24c642f883bf0ef23a546f985250fc5199e184888515fa005c03780710392199c34593d30b060c943f04667861201bc4428afd0d6601c42bf86670b961bc42fa862904a6482445e88c1113625b42af9074914b157c7594667861201bc03682cf1186199c45f89c5114a0a7c479466780e22bf4037857f118e199c75948c7a5122302333c6671211230e037830900da0b3c03886c7098222d489c8897a51223ca449c6752295221616d8afd1226221444b88c3035a224a461c2db110a225c57e891306121c34463489385b6221444b8255187600f417e8de0910b0b6c442826b00d600e401e806f0bb20c2c9e593cf04a609b43098f8b2412231a444c6c71b25221616d8afd122601b401e806f059e1d3c6f98e81035a0c2c44b4881a93e3ecc9d246678aca157c48b459b8b9617d431442dd877e3efc9d242db8b36199c16d86670b3601ac03782dd04da220401e8fd92846222a333c59b00d601bc16e826d11022bf45b5803d242e4a2445e8fd9284622222cdc06f05ba01c44408afd0b062714488831b0cce246c2cd8e7522ba13bc472459b91022bf4488806b00de0b74136803d107e1d542cd88c11fb24d2c448459b8b3620ea333c5b5063617bc8098fcf1fdd0b6e33f888115fa0b7401d8039121a22fc2878667063e09d45be921f05de20ec3ba82db11e605349b5818b09c62402440cb6b05ba249412c8881110a01b403782cf1c81221616e806b00de09b2440c2dd0da61bd23a7c03b007a37cc1468d0685bb22041098c3b04aa0c6c0fb85ef16d61a9401e82fd2846221434289270d562bf42e589111236170438681ad0a3217cc3a788c11bc2378c1dc82dd0b652216440942316d64c0c41f87552696249c57e8910910317bc5b588811126172c461888527964b9c12981f50412230445e89230cfe156c2af831b260625b441f875d2462093a442c8910cfe4c0c41e87b91e8212dc44248c39186224413a867f2721230e44093cb04a6)) (q (ReplayFast.packedGroup 6 0x34aa6b9c581297201fa6b4cf170a063c826b2c2170151321e0218c869913085c6444d2b826604ac6954cd9825a04d466c40898092022268bc5cd21b12fde1cb834317ed1cb637386f6880f167c2d5840688bf104c22f872d1169344e11693b49917011c0218c8a9a2334440ee81d51c41344670581d71c7d34160eb8d72990711a48794c5388d22f7a539c9c5088e110c5394b178d2212b2538c5fb0d620b9458e8653281528f633282ff162e4c5a158c48b0561105e20b8376924b28f49448a708fc7320c2098d108a4b149462989248faf110427585050fae1f543dc8fe328fa1a7231bc6a9040217949b286de8c6b163489f45f18b8a07dc35183bf0be218d43f187cb10623eec31b90f48c6b18fc31a926499f70eac23246038b721f443d483e3291a180a303c6711eb90b263538447077a181c3ff8fe328fe0b22115c1e7045609ba678c227017306740d94001808a129405c80010e09334607283ab26991836334860c86770c4c178833a998b140c68a4cb79b323aa42818ea0995b013402782b8994b013c0f2807e993f3b0c4f08ecc993b19cc7b68e3299333c9478d4c8d84363226291894098ef35546b186011ac90b6e4fd82db14a1318628084ff1e25317627784ed131516262c48637098d30ee25b9104985f24443e44acd8cca2b3260ec27505e20b52607c38506a51f762f592328f573dbc850452d88d20ef41ae917f154614b43f384fd0f560f8a296c35d216245fa090cbf10fba04821eec5e103f6097418a82f3262a14b48ea87fd07b9219643291eb1052484a602c07b223d300e33a867715650d2e1a5836e980302140a94bff83da07a411b4bfd8b9617d4378862697f703149714bf98062033c7d2490181a24d1a2eec2f90bb9230e271910e901f11bc7aa84f31202230a2c6c5910b1a203a5fbd34907c23f4a5cbc15f172d2f7e5ee84ed21dd2036342867f137d1b765ee84ed24f51b6e2768bdd0db21b6c3e6916c8b2b1a1c5ee87cd09da1a9423484c70b22165436e880d10752f76276884122a90eee1dd87ca93c7297c8ac89e2973b0c24273452d83f6178412e942926dd0a26287828d05124e8429647f987464c4c4fe84a681bb13a427580dd0ff217e487c911324ea0c3c5c08965173a005c4ca4b9d8d1e130c94c8993059a26225c0c4e9012f146404b47f989d2037434784eb131e17f479e931b24ea0c3c4b687f90de2005c4e047f98d1e3cf426189bf059a26723d6c31305ea48b206ec0dd09da270a306c4b70f5915ce0ef93fa81bb15cc27684eb132d020e99c808301b915ce27484ed04d6025a05ac091016907160e2857324010cee19d90670ff10f461d98464812f1a4c2fd940b29920e248ae81c703ca240432b8ae307a243ec21e83b301be025c40a860d0ba64d42480d15d299207940e383890d2617eca058b81094e51c4092813d14062e7421e487b8cea06b4480887b06664e5c3af40b189ca02c48bc4bcf8d4e52a25e3c1e905892f1617a83151f92177441d4293806a00cc1494bbd86323fba5d7cf9927152e9623493f085271ecc3b193f10c860a4a4f8c0f302a502fe06781d520ae02fa003c00713e12e7600390388a1b001c2864b9b800e4052249c00709252e660038f0a972f001c9b44b85800e4452171c00705c52e060039166900b001c4024b7d800e45125b6c00728c9136600384d896d7001c9f14b5f800e4e221e9c00707a50f2e00383ca96a7001c7f04b43800e4a3a591c0071ee920ae003882a963b001c8c44afd800e450a576c007234d2b96003917295c7001c84e4a7b800e427a04fc007013d29960038fda9453001c7994a03800e3fda4f4c0071fa9249e0038f84805b001c016407f800e01fa492cc6d042e37ea491c5f50659027604e83d69237142c40b4659800e19641428283041245122c9c58b0b263ea47db4917833608b40d94913800e0ec481349118d4e3f9a424c1451091243609f902887d71a8c1f5490989da2992483c67129612216337905c90fb19bc5de466d8cda22122d7c5af10f9240617b94d291e717145cb48e581b63df2463c51d2931230e279942e918319cc7d548bf8cde445a43ac67910e922f62df939e916b0e3c99a48a786025302452c4f51639166e378859a913711c4a2e42818502507a44bc4f5297d22463358c9e91171a0492c48278ba6209a442c6a3225d220e2d389e890fb168c86e47738d121dca39bc6690e6d21ee13a94868a6f172429b4875a5aa45c2437c66b15d921a62dd92468a1719ac28545878cca161a432c3191451216601b90e2903729ec03b46d187c215a21bbc12b01de0ddc59145dd8e0e1dd413a881a86b321f4025805106b20db421a84e91eae21644398861109a0194034867f0bba21e41e4885d09821b4425b86690aae31dc85f45dd9f96405c36a88670bba218e348940a90b30d64028804b078a10dc2fd900d1eae21f421a84e910d6216441f901710cd21660318051009e019c3e8886110ce2174234901710763f8c263858904da096428a8e5d0a8a383a2c1c309092d155e0318019061602d21e4c06500a2013403486470c96516a1b6c59d0b4210da1acc87d06b2007c034885510ca0f24426836d08822174278c35d1df90f261ac886510aa216443c83c910d62b944338051009e019c03485830aad0f261ac84f10792007c03485cd2339) (ReplayFast.packedGroup 6 0xf642a5840f029237b2243cd331aaa316c67c84871cc513de1a1838f06f512263fb811b01e6336a23bcc751a92372473184891ac510963cc837a884712c432b881487a713ac93140b7816e182c04885ff07624cac23283f707b2130409e81490252531c207842325be313c6f683d922ba17fc158842507a634d478d93f287a739c46a78ddb1a3a034c62c40b7812205ec0c085ff012202dc63f83d302fe11dc01984910ac612547a880d702623d442808e6309ee3c721e9c0910302182c0488c7f02e205ec1e9460b812218062ff80b68a7b522c4e541bf80921c3c03087490f220d0c0df837a89ef07743008f0719961c7c12e83331d424b9477393b118ed040624485ff01e64b0c39c871d0ad20f6498e845b01be103c080448981e64b0c39c871d04ba4b921e9cf5118ee0f4c707812d01e6046c39c871d1f264b921e9ce0f025a03cc1e9811a890f1fdc1e9c4471efd0ebe07992c286d30f1427b42b1885238820b6c46f1ec1040697b8ca681230ebc0488e350a3217fc28b85791a6a2f4a048c5ff01221abc23786fb112e511427a8f6907a63a440af88c70649024689285ff0df604049a2868d056202440b6932b0bfe1bec3568e910dfa38d418486c515ce045c4418e14812317fc37d810105620da41da854b1fae01e40328143029216040c285f90122444a200cb6b0579024624385ff0df64d1499586ad1d221bf4247830906161b1487580b5012249f45cc8ae7088624ec4b293cd12a10da671a8b20820317fc37d82b10dce1b9474886fd0d8a0404356830b26561a345d78309022e061405a80911c6a17fc1b483b50a963f5c03c806527ca160441c8e6108022b8c24490f10649100622186ad17323a7c71b84eb1c264a144cc436986164cac5d78309022e061405a83690801040634686ad027a0402200c30b1c6a17fc7bc853d1d263e3c545860a86d30da489584008a7b2ed435042b18bfe0ec437d86ad0d1a130499594c700f2050c0a38c05029213e42fe83c51d221bf4184830b0d8a045c40a85b3030a52f467892a50712477c29e8d35151639aa080c1010562049a3dbc7b718ba265a32cc65d0cb13e663539420852719dc14943dd8b720f72742c68f1d0933660988cd89137172c9ed43cd879a226a7cbc5e52269181633c8604802b033400a4abd8cd22af27b1c6711ec518c618b863096db1a445b643cb8b620f2a7c9c25d1cc53e160a1854a9f0311a45834f7fa09215a27bcd399250e11c42584f1b8c8e4702082c1051c81388606f94c49be338846f84e918d821bf262cc7f700661ce439e871d04be09748a68c589bdb32e48ed8c68951709744a08e911d5a148c6f641b581a206d22b1cf1b0ac639ba543ca87151534866908d8e952316d42dd894095172a445454f75836214fa2a7c5b70a9e4d4a01cc3bd00713dbe1cd83951df130ce06380cd1865377e03a82c499eb377c67a4f6d8c92197432d809e9c1f353c69986011a9136361468de69a2b36347204c7f98b631fc3008c7488ef33e468e86011a29094612c825088eb11dc23a8e0f1ca93d467c08d869e9f17fc37e4539879e0f1427344018ba614e49f98cf108013d3612e893c9e7713442734f17880605f420344038b3e16ac201440b8b3e16ac2054e0f8496383a759c65d0cb63aca6efce31051a377a643c045190d33866708f169c7f38ec1998e8896432c847494df19be2377c0ed8e3e96432c8474e4e939d263712799c5d526e911de23b84749e4f0f149ad4e759cea363a792cc491b1d3c862cf85ad047d3c4e7cf82be9e17089411885b29cff39fc19a8e3e9dfb167c2d6823c9def16848944cd78b3a49ba543c5650ac22a1a649ccd719251a8669a8dd28d3f1a7c31986a09de706740dc423384662ec2746d32f265a058221bca03086d3a1619191848467123488940d9846603626f4c5a128110cee12c833a99c30e6c1ca8ef298933a141988e7696432c8471d4ae79b1e2b9c71b4b218c023122573c3331d092b565908ce095532aa45738ad495f304c457c4cfd9bd233f41468e769c4f07a416740278046009a694c05b1a5130d60198037006230d2618d1ad23ea389a06bcc3101ad321e0248c869927324c6704c4986663a32618c0d31861035e61880d7019e312270cc02527812ed62ff85791a6a3c5c2808f2696f71d84a72894095f701dc11b8afb174e2ed46468b7a9a6b3bdc4db85611365159e1c8856685333a1469a82991c313bde2b28f4c804f009c0b04eb3821227a274ac233044e06bc50185b29d2736143008dd2990b01146424e759cee0cd471b4e619276097471d4caf818e32ba596c995131e264c596898c99af04c466b4d65815e01fa1b2c39b0a460d946b24df183ba07647108df09cbb026c0164e278a3a1982710c1d1251634426c0c215128134866bd86011b2d34160ad802c990b011c0218c84999f37b40ed8eac99330bfc4dc4c81819603546404c6181b6537a1b2c3650e3d1e4e6308c9886cb1e4c1b24c7b999e029c63d4c93826204ac6904c679a0a365a62fcd5518b61b4472d4c5998ce022462f4c319862033406a8c58986330fc0688d80985b30c46168c929c2b111c2218976985b03440658c2c992731240628c929863033406a80c71861335e0968cd68c1739a42808e608c13182c2c286089c2709744a34d8d9d020cd46cc4d2b8262))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cec0b78406808701dc1aa85ab0b3e2dd2000c04300ee00dc382872500022cea58ccb111632140c58d4c159ffe139a603c51d1b09070e2d6859f2596070a5f0cc0700ed279617f89e493df2d9409a8be2825f27bc0974b3d967a2f2258fcb1f25dd281e03b8355140d2e0e6108c110a022dc25bac6c701ad2c165828c15170632345f04b6f96ba2d9457b8c8d16e92cf609a8b62825f2dbc0978b3c9ec301a403184649ea708b49274f518b96494a6bdcc591af51f063e094cf12813cae18d831314852b6e2098ada8d5f0964a0244d38d5e134a794d1930dce465a0b6c16d09f53c8e66b82371dee3f040db4f1f8bee16cc20e862c9e3710a48544e159c2a0af230dc6b128d6186c2d94f19a8ae509a401c41d1005008601180190042082c5be4f15874a3c0a788c3ab08b93c0e1fd92a0980f0e3c1cc8c069dff2ea427d4efb8bea17dc27d4ef58d2a0afa774c42d0ab114ce11b853304793b8e7c6838a9da302e47e281ba99370e2458b4a8199362a02765c67f23421a72648c64b0ee109161228c9080db3ddc0364e6b872239aa51ac6831469399627e8ea088031a54200445f9cc6397c6538e5b08be3552695c5a320dd0e761ce839f1d4d0fd61fa93ae95fb12ac66a865f15f9336632f84ac946b1a0451a4c9b8486326a65dce231c86091465d474f8d2a1d3a650ced11942399264bd2b301b108d666c8c96845308a411a85b282130a140844aed895201445764cd58c8e192c2554c979a56325c0978cd49d273b2c7498f1107363bea5a0c0ef16813b2e1ce8397073e3c0a749c39907423bfa748c367081935be673828d1add39ae20983769aa3140c6a84c77988231dc6be4c9b848e326a6a8cd51191e367422f8d9e953b2a9454e474d8e9a101a6d2c4eb1b49328627f84fd1b412a7610485d919ae3bdc2d94a81a5063282035c5db00d522265408441153920264448d8887ab19fc13a831507aa2022734c06700ca0b3c65646a983f61aa49f34e659d96140c6d24c2f985e4202730cbb112d9105618f84150a5139763358ff88a7f174433c934f0a7d2b6e1c89042957f012c0288726952f0b0c15e8ab9124d1a8655f8a97193a2b6a2f5c5110bd62f3a1c2c69328224c941c286a08d9b0c5c2f586cc9c7f09540fb821c892b144424a4b23a7ae1b7a0f0c1e103de4f4a56cc9f316452aa65548ad884a3080418982509c6f1aa413a86771ee538be0d880549c430d3404e452784e6149a595c671165538569c382c29c2709cc18b93a69c1f0c1c8c94db39b6636526f6d4b7290136ce6d98e7c9bbf32b42004c9799b234ac6744c339866031464b4ddb833a36da597cb2f2261101e03b8355080d016e18b805a9bb3267c49e899d24a2266a6eac99f12ce24f49e689529ba7301490d4dd183d20ae26e7cf19180a377c2324d8583d206ca62ec2ff18b935c69df8e55066236120dfce15037d1e4e5ff82ce8aef15dc3c98d708aef1e4c6e742f385e64b8a2bac5770aea01fa6e5c3ab272537260748f7c9b8b172c3674db3866a38f2160c019003a02cc10882c087a303ac31183d09af7168c2d4862a9ae3376427e8dc895ab2b54689cd13045a008c8ee4bd397a636226b4d4931ca60cc472c4d6381c63c2c05a43718baa3dd2001c37306e201f49844001894a00043828729000646ba6a7c49700d934766748cdb851a35c2626ce691cca13fc6c24c3d987a336c6264ce19ad2374a090c5df0241336e2a28c4699970eac1d2835284bf171412f4c7f9dd23b8c2818db28d3719fc90a869a98ef085c6b54c7592ce25ac1ae896298d34a1c2d74c5d85e225ca606cc5d181a13fc2808f0e98bb372c6e884fd1b89116622c845700fd316603d91e2989f081c0164c0d9e2a140c78f4c0b9baa3c8c27f8f2897a7362c1978d7a9773140c7514bb585fa2842401c61110052ebe4e6897512c20a7c4d24b5b8a023bb25a3c5a10b4e18b2590c5f708a2510c83b4ae78d22439a545c5eb15d1220e71f8d92814b16942cf80a50c4d20e603b83550166102a31ac4ed0c69190633f831504ea19047a0463588d218d2401c6190b6503fe0138e1901fe39721cac39507363bd23a4c3b5076218aa393c5f70879159e2b38ce08dcb01dc1cd838f1815105681284148d8b012c02884348d43071c016460b9e1a3cac717460184c2098c03f4589935613ac4c845638d76162435c44958d4a1a1486d901680df47dc18a84ed0db6444441d84c70e0e01ba243c5cd244511de7b88461862614a2224c4691f3a4e92211c4610d7220a47fe8f391005102618a94131ea61b6a1e3c3190b290ac641d86da84bf16f44a0422f89da26aa0dfc98108822642080c1010811040e2bd932b20361302048c0910bfe27cc88684c082030f1c9f040b788de3d9a048c0910c0202da06bd23909cd02de04880b701ae1c9c1d885ff189e05ec081817116b62c3c5bb8101168d040e05b80d70e4e02440bd85ff076201dc01b92cf0b4a16ac248849502fe040c1ec8bb918562ddc59c8c0d01a608bc7b78131037d035e2ff80b70a32432c5eb40b7812205ec04881710c1602440c080b7076a4b7c2a58129029204f41588477088e36642438d3b008a035c23b844904ba097c4168c68856317fc05b83b50a9601e42c08691027a3f5c99594c7263a477c2fd85d30ac60ac421145638bfe531c995931d016e) (ReplayFast.packedGroup 6 0x27e05286c70dee08ec55b818102e216ac000865b1ece169413486fd00ee0d5428b8b7b061a49d428c851d039e07cc2cf85a50c560004327865b0cba195428b864909ce412c1ec84592152027c09e812f07fd08ee55b818102e216ac000865b1ece167c13480a50d8e1bf403b83550c9e16b432a85170c92084c11d8c311f3e37c458d807706aa139c89683d9090e2cf43a686e511ae20b45d186f2956f06042cf82690002029436385ad162a08ec37b85a5061a49d41634365954a3052134c365014a15f400085ab0cb63d9c02140a5800216942cf80a504d22c343148b3917863bf407283fb263a2f6a134c26903022f245eb426980022c34052cc29182e14045bb4001800202941348a078c4a1bfc55284e5203909a65eb8001014a1c8c13480f90dfe2dbc50340f98b3e192407c4a078002029413487230dfe281c557d2e1161d281e00080a50dfe09a4286816f16b909a6052800102fe06040b8864f0caa505c78d8f6c814b02940bd817900024b847908ab6814b000413480a5140e167c32486cb0a1a2abc7d391d716c61b9c1944aaf800209a455292f1014a4bcc503c26900022a949dd4761a34a0992134ca07014a1434000876104d21cb45b14aa99e4227945df4a0780020294286876104d21cb4327865d0f830b1ca0b94cb058509a62d285170b3e146428e862717d630ac55492a905ea123494d8b8b12d9029600085a50b3e09a455286c7014a4aa42a58627020509a61348c1b17ad1d8628b851915262c94954426982e20604000817f04d11bce57b8af515e6064c57c4269a99607b432785a50cba19542cf92cd058e505c7b682c30e5a189c96940f9954a09a43654001800203e40be817f02ea1bcc97d8aa50ec11bce000817f02ea0d9696692fa81f300040ba800100ee0d542d285ab0b5a167c28e80f902fa05ac11e83650e964b7c78b807d076a1d2427381b3281e1bcc3e0436581f24bec00080f902fa14341b285ad0b3e08f43b0c517259627ba1b2c5ad0b3e05f411e816b0a2e14749a0836524aa02fe4f280be86cb167c28b85190af21694316872d0e4a2d9c5b0832f16c9070e2d6859f047201dc1aa85170ec103e60bf80018002449400080f91c6a4bea07cc0f900021b1c71a8bd681f30004327865b0cba195432480f902d205e4248933f013d03e600080f90922070c5e18efd01562e320e1c001140e167c2d281c30c561d241b280f90a1a16b428b8239169a2de47814a078dfa0d9607c92fb01f214340008365180e3bf4055816f09223aca1b2c59f0b5a2e9a0e1c0f90002145c28c83b5264e4bea07cc00101f2070c07c800106ca06040b88bf286cb06043e081c3a25a2cd207ccad7000316b428b859f0a3a070c0008179047a21240dc92f28003070c97d836503864b3407c87a1154a301c2728517058e469455c845d1eca103c000816f13dd00065f08b1f00ee0d5428b85190a3a00049c38a070e4b4bf45898baa80030a5c15282a301862e840008aaf162103e60e18365154a2f9c96684e50b3e16943158c070a3214745bf92b9238a4e1c07c8b190496091c5c7436583864bec57f81c30b5a167c580816f0e4a08f4603836516512c0657f81c317ce060c2d2859f0e5a1bdc37e862b07f6496c2734aff83864b3495992f283872f9c6138b4f0f422f840c0817b16362c7c0b886c700ee00dc2d6865d0a2e1cb41768be909ce0f640e18bf31f3e344446b870f0e3a2c045f0807716964e04593847b15fd2fce2d6859f04762fca5a7c6c70b4a167c31586fc96032c049a38b4e984f2f9c363857d18372fa40214bf38b5a197439694e097d31694396925b0ded2f9e2d2859f17ce18a45ed4be78a32145c81b857897c74b2c97d4b7f8b3e169431585ad047a01dc1aa851715f62dec19a8b7e97b701dc1aa92b114f2512a558c1ed0c9e196c32e86550c921fc48cd809e94f3145c28c8a7915612f2658a87c096bb2d7428b851d233e02ac759941725e5029603d80a50af52dfe203807706aa145c28c94e716fe2fa45438a889563145c28c8ab096172c2c5f34ba784722d725c4c5170a3a467c0b98b87051a2cca585c0770a2e309c5858c8d17112e5620384e6928316b428b859f047653744a04b7f80ee2dfc2918be896c72fcc5b14b8d82de3aca5bac50d13c92dbe965817d161f3c8403b851717d630ac5878c8d17192ce65f58b39051a2e325aec9e517d52d662d6859f047201dc1aa851717ca2ecc6118b8729a236025a6cafb13ca2afa59dc51d0a36139c5a18182966b01dc1aa864f0cb6195428b864918612bfe57c8b628f8316b42cf823b00ee0d5428b87c0825f13fc5e4407197c204bc0618c19170e308c5a280710e7a4c3a3b0cb5d0ec24afc4a049ef95f62afc19a8b2884d307b43128268817f01dc01b8be3169a27bc57f8b7f174e2e541cc8217008e02fa594cf2100ee145c5b74b1580ee0d54327865b0caa145c32481e918612afe03b851715fe2dfc6448be886cb05bc28b8afb03262c541b285ab0a3a146c2738f3b16862afc034806308b92c560b7851715f6064c58a836587b20cd41b24b158a3a146c2738f6116850d9603b8be316522bfc5bf8be908f60d92589d2fd066a2f6a557c19300022c4c19a8b14940f281c3b091b9155d0ffe03b8b3518362d641ff8b0a9637064c5b080cf15ed0ffe23d83fe8e4b)) (q (ReplayFast.packedGroup 6 0x82418290cd02de50fa30dc5cf06f516ce4b3907312a516b6180888481930324a5645ab94562aec31889fa8b4b17ec7cb459fa7d605c48b145938d0645aa2c7c2592805026604c83628b1b258c4a7829f130514de33c86930a6d15f64b989cb25d6268a269c2bf02963292000c00109a5008600080208a5b0004401451d80023b4228dc0010c3514660008f1e8453000411445178002358a160c00105810ade00082b68a1b000459044b980023c2a07fc00101fd036600080d88947000474a40b5800202d224fc00109451276000861c893300046d7448f80022e62243c0010f35045e000811688b300047ca442580022df220fc0011f99026e000809a882b000424f440b8002385a203c001083d100e000849c8567000415944018002457a1ffc00123290fd6000878c87db000440a43eb80023e8a1eac00109310e6e000848e86f700047c543658002370a1b1c0010b650d86000866086bf4a144d6430786860dea164c20103ee24da144c2ff0b260faa135c31512d109a6656840084770bc41ea41e180ea07820e7c5ef0829070e6f6843483730c1c79441738c462b62097c0a11865020e062808280df0bd403740f985e21902003c5e5000d03262e78658818719fc51a409381260fd205fc3ed1b9502b61c884b8814b16e4164409f8cea0a2203bc077227d023e9408a7080ef163c2c640718ce614b2021c0d5195d001e1898fac80030004034806509822fbc000c04300022e6c0388007028e16942cf84c120521d22038cad70002308c003814700ee0d542d285ab0a2e130453c83b10806304405f881b088e110456289c5153e320c91284f904d5010e003800100ee0d540218403081605cc061808e8087000400380c91846010c0b9890d000201c2021c0010192308c03b8c191666027c23d80a5015a2c241f08c1100861894038c07125962f32056c001013e001c2d2859f02ca05dc056862b16b22f0c0558eb301af04e490d40c980022b22061c00101f1023e0008c2300ee0d54205840307b2306400385ab0b3e146428d8b33013e11ec0998d171dc630240218625039e032404780bc815b001c000817717122f92003c001000e2dc201bc5231215001e0038bad00a21b9402680c3009e01040008077006e2d145cf8c09184604b40eb83430a8a10943824071800201dc1aa94d11281001e0008b710326001c03b932b225a538c038807f09260ec46048c11170601241a18491168a04b4056804900ee0004611839b006e11041f088b516121e6438281dd03b60d7c5d98917170d02b60008c2316e2064c59a80770736000401b835529a22e1c1b081db21c101c600081491799001e03b83550002070c1ec8517025e4adc61280d70a3a2dc460c8193026a13fc61087a1181201240e7847b166620e405689e9000e03b40dc8070839f000403b8a7910b218940ee8bb28387000409792b700ee193c32d8b71183213fc61087a1039e08ec55281c300ee000495b8b71183213fc61087a118120d0c0248135032630941cd803706aa29e43128bb303ba01843bf836329a2301c5e6423b8002145c5b88c1909fe01dc11d84b706ba2b7488c8b9b158d08ee03b8001025e4adc5b88c1909fe30843d08c090686012409a8193184a0e6c01b8a790c4a2ecc0ee80610f221dfc1b187c30abe0dea0e7c001256e2dc460c84ff18421e8403b864f0cb602940e1c47b095a3e9c599412f81ae000461140d78002035c07cc57d1849035e00092b6817f146428b8a8715122fc454740a58a2e146453b409f8a32145c2bc800100ee30646118b3308f629e2021cc2500030004032806909822fbc000c5170b3e146432480010086027c0be817f02ea029455286cb25e22c945948a07154a2c2c03b85170a022c12052c001008605d404f80a50e961bfc0e140a5808605f405f409f808605d4021809f02fa035a04fc09f008600042cf86491f0a05fc365857d16e5027e0218175014a010c04f80d782fe2f8c2d6859f047a145c4f740a5813e02fc2be80a4817f1974324865b0002193c021816b27aa2e52052c09f0b5a167c021817f047a147428b93410a3215e4286816b0b4a18b492a874b017d027e0be80438086027c0528aa525e205ec8e492f2814b027c02180a502f614348e492e11551027e021809f01ae2a945e1884925e5035e04f85ad0a2e167c052823d01ae2f0c57d8b75157d035e04f85ad0b3e029411e804324e62dd45df40a582f2010a04fc17b0087000404f8043014a2a9497892f301f2073a052c001013e04bc02180a50dfe101c59d40a5814a2aba021c5ab0002196c7b3809f01ae2f5c503804281af035c04f812f0c9e19740b88ab10f81035e04f823b01ae281c5eb40d7954a16ac000865b1ece01dc1aa859f01ad08ee04f80010c9e196ca0b943a838730a45bb84ff183d04be04f80010c9e196c32e859f0c9206040b793d5025e070c11d862507f61b2c273423b813e000409780e316e644b413241cfa01e05245b941c38a2e14748cf901125e504be32e86490cb60004327816f27aa027c28b851d233e06042d68aa50fd6139a052ca930e462dca04fc5ad0a2e167c134809f014a08f45e189ee814b027c97d809f0002193c32d85ad0cba19240b793d5014a0d945e140a5813e09a40e182c70cb60004327809f28760a94392409f813e147411d85170371) (ReplayFast.packedGroup 6 0x9340c785031cc608a405a81828453000c6aa80f719f203c420c84b31cb620841cc82ac80070a241e580f7049a063c0c680f719f2093472985031cc636341f784d101ee33e425982291a6647a441083f72622000a114c24d045103de07b847d1aa903de73685031cc605f462d840d049a0d940c78d15028203dc69980f308be0b4460087450e8e1cec390811925ca0a5c5e3852488bf394c62e84e51eee278472d82f118e9106612683cb0832355422f8d688833106467c847d82d639b222fc41919f203dc69980f3083233e41268e531cda4c3c0be873918b60bce38e874305e503de07b8056883312dc1e5840d23d22094699440d849a35a21e5c24d0777063c68a42f3819a0bca126c3cb08be316c06682ef07de13a42598bb719f212e425b882108fa39b428184b502e2398c6aa83f71e360eac4c1836b269e0dcc65383411cbe1034207841908b650f44df824d09c60c2418589ad12e2251c1dd93a4849b260c27389cb285a170c12689cc8973268425c91e91a6512e61f784bb1cda05c46aa9323097212840248e5e8973117c62d80cd00620d9439a8fa503a2390409d82ce88bf0604736440da41646c2202c1491c810fe609691b487e70ec41d683a708bd0fbe27f8e6e816b334495285f701690f2e0bf8e6c82c70e5469980f301de058c6aa439587de0f5467c8e6d07960e521f7cc61194e04e472c83ef1c82092c99e8e1087df396472082a9049638421eac1751cd90f2e1468e411722379a1cdc16f1aa90e560bd8e5282c7058c67c436783b6075c6f38e110546428a1b2c12d026239046998cf901ee4bfa144c16f1cd908a69d88d68816b0fe41d5939307f20eac1b98bbb01ca0fe41d580b504523ddc5dd80e507f20eac05a82291ca6173c1bd8c5c816b02d42e491e4833f481c3588a03097217f4196412f86ce008c1048305240e0a142ed83cb06ca107c940900116a602cc097819f00ae4b140c683ef05122c0c2488cb68537331468c428986ce008c1048305240e0a142ed83cb06ca02cc5a9841f025e4a04800819f258a06341f983ef09ca0ee41879009029a1fac0cd81b100560a6c1ca87b7073626644d8898b135e269c33b85ed05110e6e26587cd10662f744e78b6913490e5602b8a1520a60e2e1838e9f0a063a92183c50109fe3a6a14dd001258a02cc182818d09ca0a1402b841f07b236649628c8b186a30b437b805704262854093807b025227cc3108c671b764f4c030882d07161e446228c3d060e311a0cfc30506ce0f2c20f80230412481c14285db06ca04bc80080b3033e0fbc0c691c920621894757419f860a0d9c1e5841f0412176c09787eb03624004059819f031a040403d9028833f067c1828367240e08243f5819b16a60f2c20f814d250206c42728169072a36641879001060a2c0c37b8a150536268c4c4899905fe36921cac30506ce481c0b483cb09ca2d4c1cd841f0729067e1828b5306ce0f2c20f80230412481c14285db06ca04bc059818f031a0fbc0cf83d5072b38d42bb839509f50f56059818f060a0634272839b8dee0e5650a82c6833f063c059830506ce481c800820907962d4c20f812f031a1394940830f029a1fac0cd81b1033e2c0c37b8a1504a60a6c4d1899b05fe536214dc39512be26544d789b904e613ac2878d391c3e0a6c617439584a60e5431093d3165a0e6c1ea89a7193213ac73e43d589be16f443e89ac873725744ab925f12b10e561ca879912b50e5617f926929b226d20cfc30506ce0f2c20f80230412481c14285db06ca04bc0c780b3031a1fac0cd81b1033e139433d8ef507de063c35894ad1fbe0e6c65b412f860a481c80086b1201208243f5819b0362067c05983d9050a084c7d3816302d604540a0930d271601ec0948405252a4a5c31291fb0cf6302c1ea8c65190a0e546338db9025e20b21cac031019a02a438e8ead1c3a0e54a4843cb8b4e0c141b39207200208243f581b10056079c5a980b3079643dc206816926160dbc9cc87f3209e18523f9c5f504d9185627d826d0c2615da1e5d001060a08243f581e701d61854136436786ce0a16142815721990d9e05983050412473c1e58fc10fd640040f385db0fe63d24866827d12460d9a3f9c0b3060a08248e783cb1f821fac80081e70bb6055c0ad8367005a18547484367879627cc136811501ce49e40c183671a091f0ea4e8f50834317ec7f683631fd20682372c30f0dc91f060e0825503ee4d822d6c5c50b591e8679887c90f662a8c14688c08c1f183c25c479b81c63d4a179c2f318011e662db895512a2254c2758bd88a5f1084297478d98fa0ecc1d28bb0843b171485d932104391dfe02690908ecb17d493a474d85fa4d2c3b2889285c31ac4104836305c220748518e210ab11c968668f471e9105b68f984e102d918163aa87d10c09162e17a9081110a1f3c2c590251f711aa61df85c50d5220a447940558ada41a440880548e470c24379c6fb1eed0e16a08805107091b960a68c528cc30bd41008fb9204a20d456644458c721fca060c1330976076c38a84450326142204cd0fd0132030232ec5f30ada529a32dc2f52156131a32cc889088e110c53646558572286a181c6711e6e0c0c8c3464f8c02173c104830526b208f40f58d648c0b21a40d286048c93082c627435f86be2662320c1db1bf5041619381048c3b))) (q (q (ReplayFast.packedGroup 6 0x3514020834300c2518c68740618722032c0958b4900c22b6c33787911eba0de2045c2e5006e17fc08c806500a2013c020801b003e012c0268069023621e42e581c3055e0454844836f19e60db46a28ee71c523b7c6878dfd1dba032c1c880ef0256065c0e983430e2a01843878adb0e021e441ed835d07be022c1bc8f4312290db643c81c306b30c6c14c42e580a2046401b804b02360b94125836c85cb3b9c2098ede8387172c157806700d252e42bf8bfc806f00dc27485da806f0464033806903860b941ac8545297200dc47485cb17fa0abc2bf403786b200dc43c4545926600dc475436d8096046c028804f1c56104c716435983860a6444b94b910c2219c4398681218e2172172c1c30d8a13e414cc06500c6019c03493328387046414c830f201a012c02881c30ab652041e782e506b224a447b8903223223421acd1750cfe185441e883b0f723f8c34c8359096e23347e588ec86b3234c4828f3111f10b96025805103860db4027806700d20abc7f6857e85330c3c08c8299006e239c46e917510763f8c1728dc50612165c45842e589ca138c4658f3111bd00de08c85cb055e4224034801f06de006c03281150096046c028804f0082013401b80cb08261f8c6a38e2b1df237fc09580ef072e074c38a847b09823c2201bc657006d0abe00e801f1eee437c33c830b09ca4e5201bc01f00d20dbc8448f011c020144783804b0236013c03380690afe3c74172803685330464157829885cb104c2a28e2c855f0464025811b00ca014403382cf1d42104c74c4299861e239c47491750cfe20f441d87b90e0e440c47089e72482238c41d870711d2239c3328051009e156c856860b119613840bbc8df0c6e23a208cc1770d66046437b424184fa421a08cc5db04821b9c08c8855009e01340048299062e185a120c4f90bb505de43988790bb605dc12086f100ca01a426082e50d5613a41e4862314361554363830b00ca01a42608c7f0d92063c45c82af110d0b96031805106121b6417285af06b11b66028804d0ca63362120c5db02ee1bc42748065009e0134033830f04820c24167855504fa3bd22aac06900a2013c00f86c911fa19fc36c883d0f72279c1e4855b220215541b588f1216e433c47746c98d921cd633f86d9187620f2364c479115909060bb806500d213043788051009e013403382cf064e3bd434a8cd882ef05dc37d86c920b60194031806700d235cca5c801f06d642dc39a84e3032a090239ac2cd10b9188e00c801f0ca20a220bbc6fb0bae139436494b920b6188c844806700ca0b3c031801b00d2045408080b304de09648d5817719e91b2603280630036007c03380690df652e46b98919098223d436484e50bae188c167811506de3402364c8cf003e01a447a836b295e42dc48746578be6218a1acc35909c613ea311c01d00ce19e431146378d6a2372311d29326e5185e028804b1d06104c65546158cca19a447c45ed80a2013425984a88bb7014402685d380ca01a426084a88b4f3fb427d457180a2013c2f991e681ef17fc031806704b203da21ac9b109c6273a219c5e31f5d0e3e2758fba83431a243ee4147831215c40c64105931625dc4c48f811319025e04b9471027a296a04bd15d0a96122c32b915d076a17ec04b80730292050c0a38105086616841f68434820b192c8ae86910bf6203c2a081a124e247c430f86170c460dcc374838f0d961b245ce8104871f139c68d8f051e1a35341c783430875068632b864b22ba4f7c60283c50ba60682292c267271e000a26fc56d27a512e673e8e770a023622247ce5d17a2246a23ec6a7077a07dca30445f803e0094014802b042208a2212c6e90c8e41521e5ca13143a289c28783ca883320a4206cf7126311016189801687770f141dd41e183c209b21f9ce4f1c9613fc6be43ef81663c9a1eac04b00a21b14a5e8f608797111c1de86368777176c1b1439b8b72111c591931884a3020c128439585fe53aa1c6c469077a43a21b3c9ed26ba0eac059844b252a209c035436586361b6a17bc4ed0f9620fc59f84c685e70efc2218636855b099c00142898d2a2f04247424d92e225b449b921d12d509062bc8d3519c108a635585cb084900e62e1803882c7100c257411b997204660328067059d03de1368002816b0bf417f89488113011c8624003811233e40018d8702c60e5469987f70e7239b40b4871d0e8605ec0bc8d551ca6316c6008e4105ee23945fd8ca68113000c1ea8d86801332b442340038232398c2808e6d1cde046c0018e6700be39c41268d33016a35540b58cf9001203dc62d80cd00620d9424687f71cbe1cf404483671ad1046e736818f1a2a02d40b88d548233000c733818f001241b468a4009816a00246aa40f79cda0e6c05ac14d0006399c1b280b501ee05241268d3301e613047da8b370762396c72f83f30236398c1a191d90e7a103c3ce934281ef02d47368181077502d672080031cce02d47d38d3301e6316c736836502fe0a24729807d071a0ec41da80f71cc639c408c824103b6075c14b8de7244e384205ac22918b605340018e6706ca33e4078824d1a663904144838d0762398c62f82410e3e1cec05a81188513000c8688e66849b000c733813d098212441d88cd28453000c73383ad080a130207bc2f30e7102d60e88297211a3902001c00301ee) (ReplayFast.packedGroup 6 0x13e027899f002e0474944825912ce287c8b193eb04ce059c36380911899005e27a8016809f1a3494c942b002f266427c8989002e013c21f84430882267c4bc85f50b962ff437884e50c5a47fc75781ef0ec1013e27c898909d2268400b804f0e12141428484bb03260a72027c4f91312005c3bd88070182267c2f18fc7127a287c027429d877e2684335885b0f9a3eec265863b0c8611b40a6829b12ce0bc4206875f102e41e414889e703b6528214dc30905cd0306a23804fa632259a00bc68d10b6268c33882ff1342013c4cc9181002e20bc4148833268a1bb43b187b91ffa1c244c484e91f7618ec321846d13ce1a7414880c1051d013e4d1868d09ea1bb400bc30f0646005c4b3404d8d06012c417876d0f723d1402785c30099013e4148f39064220bc0278987062e149a004c00906cd067e004819e825f00240974229801208a214cc0090c9109b6004864e819300240644249801210da120c00915f905ce0048172845b00242ba40ff801203fa108c0090c01074e00484a2838700245cb41c18012244a0d9c0090f29061600482fa82ef00245c2416d8012201208dc00909b104660048b6a81f700245a140f7801220aa065c009163901fe0048ae480d300245714067801229ea032c00914c9018e0048a2880b30024501402d801200b2028c00900fd013e18b82ff04e61a0c4bf81c1053a1dac3839180809b09cc17f83171ec647a42c9404b85fe4602020c00905c6105201bc01f1dd6140c772401f89fe3b8200cc0191a95007614d8cee803334bc2818d48801717d41b140098032012c004800b09ca138c00e801f28e623dc00480190096002c27284e3003a007c18e947313061b74481401f80120064025800b09ca138c01b8f61003a1b4c18c801f117223b418484ed0aaa23da00fc0090032012c00584e509c6007418c801f115e1b7445d401f8012012c01b800b09ca3d84032806909820c2400c84e3003a0c643698051009a007c2aa84e90951007e2ca8902803b228444f88a300370c6c36e400b8032012c00580650036007c0348115003a2284020889d23220c242c1887f06de0bf42608d0a808300242cb88a8803b007400480190da60104168832680830024343804b0016010445c91911016221a020c01900ce019402582c50036045400f80690082160c1b784c11a01010600e801900121b4c194401d8016012c00c801d00ce01941628e88803b00241878319062a43fc44e40198016012c03280372436013c00480410d0a179c21f801910c213b42f680588033002c0258065006e486c027800900821aac21f84e9202e2104384801909ca1414259885d10c2213400e86dc80330024027804b0016019401b921b00821b4c27d8427083a006c08a8187030a0c2400c8556808300242f386d300ca006c2718115030e0614177830b0aae47cc0b6910909d24034328830f00822d42027c037009e219a02ccf5b0da9012e0258878809f018c028804f00d2479c2b88058811341445ab40598bf6118a025c009009639a4187808905ea016443940898096002c004884b10e609f486694231089016633882750cfe43b2025c0090636002402586d30dee046c0338065059e002c026867105fe1ae441488351e721c2c02c8321115101668ba8d591a7603ec19c404184b20954447401d80a2013442f830f0632188c42340198d5600dc0318019003a019c2eb845109ca0d8c10882c104da0c2c6a7400b8bb613a40a680090da60194031804f00ce01a40058e8d10c2169c433901710761f1c7f1887909960c241e483bd22022132005c4e9029a00240af884b062a45ec812884322ea21ca004c2990112002c00486ad006e018c025806700d2119423183d507b2103c2fe86e704da0b04435884b04b20c4c62b91db1945002601b8065152a019403382cf0de20144026868d0efe12b4373846710f20024425858710e5002e0448041297200dc032804f0096019c06586250de20b1407b89211156016449482731c160c5c3358b93274e002c23386e70dc252ca07bc0cb006e1894356806300a2013403480f72002082422e852d0ba503de02088470fea2112065c063006e01a423184f907a9022e2df838c81130a64031803700d2429c22e846301121394270843f00ca01a42608051009a1a3491f84ad09d2119c430808b02ee237447387d52141022e7dd8ffd0fa6022a053c239030237a2044d0a7011221e401b806300d2118c2fa845d2972019c8fd90df0afe0994a514089806e10fc0318069214e225c3468463200613a443080890faa022e42e90a110e5022635a885c80c306b47044059924207044554037823200dc07b886a80831a3c1918240806f046401b804117520d62020c119006e2ea404586a305ca00dc08c8051009e012c02088eb201a520446d83b90b8624b433290ad02362fd471482491061010601b81191dce014476f83910096046c065804f1c5201346a2808b05ca17fc020801d00ce018492094631a1e00cc0958059089a2b6c3d781d503a61c740018dfd014e06cc1168c6e80b3014476f804d1a8a0e44025811b0196105c77880590e5246c46b089091dde134430388fe80b3170c0268d45025600cc0278e290e66022402c8671111a3fd448f4061803e01a48448dfd00c20dbc76e4061809e38a40e9803500a23b7c025811b009a)) (q (ReplayFast.packedGroup 6 0x3ec0c3818309ca1afc05581050d2a12a4255800f15da0d3c8039327040e3fb41eb8362801f14dc34a8281001e46ea082c0ab030a0c2c27d8281020a041c113853f0b5d041e2ec81b10471041627d8373264e0f342d381c7005903ee4248ab9234a0614076830b0bb203eca1f823902de513c9498c0d0a62169c99340fb8bb21aac04d8849157246940c280ed041238640b0832b0232041c07d8679051103fe6388c79186e291c61c40fba64e1a4c8db82c281db0c2c2ec88c309c6191c3258679030e30349938159000212b41c3829881874ee406140d983e200ea061c1670032188430f86f100d60c2c2ec80c302da230c27189ed0c8e192c326867928620cac15d8f9f200e0fc411c835309b6081c07d40c382ce0064310861f0de20c2c00e80c318c204e41958195015e3bdc06c84390f6e3a2c71e82471969036627d84a12901030e35585d900323e9c00e80ff02ce188430f86f100d60c2c0c3818309ca1afc05780ab018601e2007c5d9001e49fc1b88b3119e208a2065cce709fa33aa061c4fb0246126c116828928620f3203cc38b1b22363c27e8d9480db39d49b8850317a500760b386210c3e1bc4035830b0d5609f43928a9d0c3a059474e8ea30a06364a00cc06b02ce032400c807b15720ed41d98195196d0066064830b1b8a138c7bb8079109238d40f88185264e00ec03691c70aee0064a2389d90546169a00cc079109238d41858f7703e203240c29327007601b48e3857721361aac2ec848722c2198c3258dc509c641f42ad82970186060c0a680271c32026c01680ed193615dc2748019046a13ec77f801d25da1ce438e873102220a3417880cb22921f2c82f896b154614ac23d8c7a819728fc529873f1489030e99380ab044a05bc68981a301962a9c77f8f8716d901b6064830b22c2192c2ec907d1eee4b046e286ab26c601b422e816f154e030c1f88239181e0a62061cddb020a036203cc0c9018601e2064c30b00ea098c057806c81870c2c8b0864d0c8e37142718f770bb2511c40e87250c3a09b47cf81eb02d2471c15f857f027a169c2bb40798bb21aac03c8363061645843258dc509c63ddc83e80c9020a0844061817d02de032a082d3630472106c7cf81eb23ce15fa065c2610422344c2bf81a30196047c55340c98bb21aac03c830b1b8a138c83e8f7722c2156c9fc862d0422030c0be8179061641f427191610cc6193432381231eee0af40a5832b0966013c08280c9274a11243e7835918e9030e3268647047e030c789407986164584331864d0c96191c6e284e30bb241f47bb92c10ab61aac2d882090416081c03c8261238e183c108857f01860afc15e9007065616bc1a987c3005a13a40898b17050212cc0a680c1061e3ddc064846922921f243e787b3204a11fc8bd8c7481933ddc082897b0e7e269a061c13901fe4de203cc30b22c2376c6e28379046d01ae06186d302ce0c2c196832501921394059921922020ca409786470c96286c1af89ed26ba442422b8625250e05640358079291d0d7e27d87b71dd9032619280c30da60cb40b3830b0bb21aac1af816d041252b439280c9250210c4326815b02de2a7411f82630c42184c130851b275e46b21afc0c30da6286c196835f058e3a221afc0c30da60d7c2d989a086bf138c06186d314360d7c06186dd0b190c9606186d3065a40641638a1b1d1d030e0b380c3286e05b45d740c382ce0c2c2ec80c30de24d5c2fa91ff1ea240cc3e1907d0c9a0db4192437982f234521b6c1b90c36207430e815b04c206dc01590a707ad030e1c6921906da27345d78391134a030c1bc4391850a082443a81b1836208a21c6cbaf025e0e4454c8acf15820e340648aaa8723258423c89a4871b1e5c44084b715bd0de65188479159d0db633c889b21465052061c479096e030c51087d714490d9e25b94af01ba3f721acd02526310d0e33484b7063617bc765432989ca27fa193c4b71d510b5e1ae905f0f5245fc7b583e480131354004429fa24a2124751416782ce0c2c4cf89ab02da138c19341678616130c4cf8167138a12dc16b832912de0a7c4ad868f13021e5c16689911eee3cf44da84e91fb90ca64cf816706161394193c96f138a12dc50242d786160b5c37d907c85af267c4c0801b1391059e4e2899f0986059c0a682d7232d059e4cf832702ce465a193c4c305ad059e4cf8327096e0c2c2ec86ab0d9e41f47bb901902d205bc3508323153a0b1c4f9910d02cd0c9e36986fb20321b948cb4101864e480c90c80b309ca17648868100864f02cc272830b1ffe353c225917886431e1433c881885f721bc4cd42e7877a111c30142e58bea186a171c5e313a5025e1c48096858b037c1f641c1827a0702160c01109950abe3dd881f0c190a762ff86fb134219ac14e893d05fa21bc12e899b0cf21744157804f12a637549948819061226743c28e31220215bc19b833f02064074517830f26fe140c62442af809e0b1a14ec5ff0df6268433585e504b24a244b3812f143e25e44a9947b0a8e0c5c4008527133907be2ff82592512000c4b389f3221a442c814900f02cf130463e8cb681831a343f0830f253213e4a1586f10b9617d44d0804f12a60b1c13980c112ce442c1848dc51eee3a044cd82fd0ee624f44ce82e10371030633586f105e23a04185893d27d2204c2ad82530b35) (ReplayFast.packedGroup 6 0x3aaa00ec37f024a1a5418585d90d56139427186bf0f6e00742018361091611c41db829906c6024c04e9378803b0a847d38e7d0d7e048c34a86ab00f2340c2458fb5051a0d8485b91f51bdd0006007806b02ce0c2c2ec800122c241f431380c90c8e193400f801d057a316471a8cd50842217a00fc30b22c203242ec862720fa007c853949b08ba0e9442f401fa8821aac2ec862706164584326864b0c8e37147bb832b041220747cf82bf240238d424e84ac8003003c035816706161aac3788023000201f403a82610c5e117400f832b153a098414281d326b1007e37882610c5e176403e802300ea11741858261004208e41038fc306e6007c0e280648043077c6e8401f97fe08dc0ef82b8803b191c3268a968003059c035800f003a1bc4010801f0002443c0b7872500521bc4887816f0e4a05f40bc88c30156008c00e82970616176435592e9004e00dc34a80590c561e6c28b8fc3273a10b401e809b1aa2368204dc2351ade030c244809b0e7a33746768c81260d030e6938d251a3e0b4c63a409b948e0a346b6403d99d2336c6d14037852e1bc400e80231186009c14b830b0bb21aac34a84ab09520a041c18aed0cbe4d3c14c8e2f02c60d8c7cf841b194200dc6b784fd1a3900de5aa8dcd1a5a291c6df402789f61edc6e68d2d19d6291c254934f1b7d000605780230de20c2c2ec86470c9a1afc01b802905860af454b803d2366061c66a802700023d5c1128d7a804f009ca2484fa806f05b44ec80370c35007e00e86f10616007c0b689d90e4a186c0b7944f006f335442f842d1605007e00e86f10bb200a400f80370c56094c18d920912e900de01480ab015e008c37886ab0c4a00dc10382270136191c3268a9718b2016466a409ba21e030c0e5809a81871a4c070915d1e29026e7e189e10caa480455c92a100cb02ac34a81051c2900de355830b0bb20d8c11c80bf216e00dc13f819b095d00de18585d9036e08e2014c6f10655007e0c780ab015e008c00e86f10bb21aac01b802909d21edc00f869515da12a4103841b06c500de46184e30c8e193463f8a971eae3162014c18f0156007437885d90d5600a47758d4309f61a5420780590c5631fc243816f19864bdc6af4029831e02ac00e86f1052e0c2c2ec86ab026a140c34a802909f6103c02c862b090e31fc0b78037018e330202cc4210a5a12b41038068806f35046ae84bf198100a601b8ebb0c4a0cd472b402180d61a540b3800f0de201ac014803d0616008435f84e30046007414b85d904261aac0218183029a045c4ec861b153a100418782a3054e0d4404e82530c4a121c233840f07224e7402c84e900ca030c2648bdf0f9246a44e689bb13861ee479a40658412019419e85030136030e4d889990e6a26b204dc4c917be1f2c4d289bb05ae261a032c7830f023f8c79c84c9133212dc7af8ace80b30164a29806509fe13f425b8d290195019603285011b7a32542158c4a80cb331c0418c7280b33a4c61a8c2d046a03fc5aa806500b2020c66640659bae35e469681d71681016628180831991010e0a08792807b47246e4862e80531bc418580210d7e008c2ec86ab00520cac15c803d0d2614dc07081c707d61764185803d1f3e08fc1058b5e807b371c6e040298de20c2c01086bf0bb209f4392861b103a1a5413e8401057e066c032402186161764a2792930c8e193401082bd057e0cac7cf8ddc8043212401040238de20c2c27280b3220204bc323864d06560af44248bff004346cc0c6401d803a130454a83ad0042139488340219c6a1aac2ec801d09821d248968487075a0e049958493152a1a5489286f1052e0c2c3a7832b02da0a14104827d0e4a186c0ad82bf007a066c015823f103a0f5c08a840f1926008200ec695224a44b437882970616176435581290292050c00e802b0046081c13f802904d20d8c15f8625090e066c19587eb047e05b440e93d107ae103c010848d15aa3aac2808cfc8043321c6798ccf0ace2b540218cb31a6e1294382401d8286052403d9125265644b4378830b0bb20064059801d08ba4574010828500b2186a010c32b0e9d0076055806901661a54995912d0bb21aac3158517003a0cac3a78269070e038200ec16d050a1c9407680591c41006634a86ab031a060c27186bf0136045c03483fe801f01ac0b3830b0bb21aac00c86f10c3e1884007912d224a152c09e81430d2a0524014801d153a353c01081828053081c13f93fd0471007605580b30d2a4cac89686ab00d2007401480c30c9a230c076934f16be0d3495d8c97166103b625884fb0b5e08a2061c30b0bb21aac1b082bf0cf236dc803943107e20d4a00ec269005a0a14195400f82ce006403580c301da041c0b3806b00321bc430f8621018603b4007801d00431884378830b0bb21aac27186bf02de045ca1f82370d260cac0f58dc70571003e3928695001e0ea4256865f2819003e08384e509c61c9418585d90d56003c27d802101f61a54299832b079a377a07dc10702fa03ea083c6950616513c949811281f702ac0578695061603ec1b98107289e044e326918d10bd041e34a84e302f213ec2698105879a046207dc0af252608b40bc814a801f1a541858cd5095212ac880910f069e197c2398299057e50fc803817d001d03b6310861f0de20c2c2ec86ab10922ae48d2818501da)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc104828502da00042ff86ab002213a40dc814d02b605a40b78a9d047e094c3c681e7005245a404791f5275e42dc2ad80370f96008401540378bfe1f440df86088057196479240298bf20dec34582e121463ba2008c5d90012005c00785f90d16287c142816d000217fc18586ab0dde004454e8fd9015605bc851920716d900462fc868b025e082414281e113e602bc0738115047e060c8518fed05c1003e00480170616287c163812f04120a1400085ff0bb20044007928d047e05e40b781b91c1e067c88689f308b6130403c4011802e0c2c0048a1f025e00042ff85d923f64a4c21891910dce008c0084027980a3032011d10d13e631f481484c11819003e00480170616287c163812f041200042ff86ab001e1f14175816902de2a7488689f318fa130403c85ff257232da007c009050a193432f8283001e008c0ad802d00120c2c355816f153a05a42ec86cb002e00042ff812f143e0b1c88689f318fa3ccc260834906f61b8c03c40238bb2005c00085ff001204bc9bd8a1f03721162007c0170012287c185800123ea079c02e800e802f00042ff8ecf002e002400085ff02de1bec8cb4021a292132c1de8978802f002400085ff06161aac54e89f3221a08242ec823f03ce014407380eb0df6403c9958cb68023423c007c5ff0af20b1c69a8e7f1b2d002600085ff0616003c00b800909ca138c4cc80111eee0b340104011801e0024271899909ca0004008802195060e6c52b401189c613940088a53073629fa008c4e509c619149448a3e80130c2c00b800f000247eca2792930c96198c01080090022135401184b7004e19142b2869f103e1f442898976804f17fc22d8a6f1d3a38d478740238bfe116c539898300463b241788a5e804716d42ff835d09e23b24090934f246a0bc473040118bfe0b345418a57158e111c178835d1d92278476040098616513c3258017000217fc0048010804300740004017801e005c00085ff1d9e13942718a850736296200fc1db15f1007614e81ee801f0004944800e802300042ff830b0bb21394059921902024f141f7844f06de38640c4818b027e486a007c00f000217fc0088a4f12f2139490c81010bca096452693a307dd004600b800f0022130c00085ff003a007c27c8100803f130c2ff8a41059a43248538924803b00042ff811d003a0b34520401d800217fc2ec86ab09ca02cc90c81010bfa4f141f783bb250e0b147e84011800217fc76784e51485003e00b8001077a16e400e84470022294436f87ff0f4a0f8c1ae800f14c10046000801d098617fc185801f00220b344b84011888e16e452788b3116e19ac36f88010f724fbc4b6801109d203748898a13061e149a008c5b9088e1b7c3ff8fe304b217941de80a5206a132c0ff820308d611b4008401f8b720f647bb811d09d2007c5278a4d0bca0964609804f0795007e2238f311d2e3ff484b8a5e803b00042dc8213088e179412c82010dbe02943ff87fd09d61e943ac8251280100668a483c1098d005e00c8017003a295c52780010da617fc00f8a4109ca3b3a00fc4ed0bc20ef474b82f705ce297a00ec017003200042f0830b0bb209d400e84ed003e0ef42dc844705ee1ea43e882e707ce51ec60180a104a608f40fa8bcf0c7e18e403b401f80021b4c2ff8ecf09ca260a00ec99900021b4c2ff830b05e2003c76786fb158e13944c1844706ba327a00bc0170033138c00086d30bfe3b3a00bc001242e005c3698001001e4a24526401780021b4c0078c83242e165c529400f800217fc18586f28003059c0358001001e17dc2fa830b0c26371427187b709f6005ca0b8eb0802f17dc2fa830b0c26371427184fb22c2098432586470bee17cc00b84ab0962072c1d39266801f17dc2f985f50616335c7c18573001e1a5400b910f118605bc27d872506560b0c15c865f2875005e34a85f50c96193477a82c328760cac0b68efa801f0c2c66b80af0b523ffc7c185f70bea048c0ca800f09c605bc3db84fb0e4a005c2fb85f50c22526c78a8c9122c1005e195830b002e44b40f4806c802f048c1678db2801f0c2c66b80af024606542f98f830ae617dc2fa944f0c9a389c34a82bb065605b43db84fb1b65000603581670616176400780010d2a0494091801d01ae005c6e2944f252647fc3128a951f4e192c3268019016602bc0559431003e081c11c81af03360b3c02882bb074a114c195816d0ee1007e01683cd08ba01f40db801e802f059c035800f0002007400b94410d7e048c54a859b09c6139406b81250d2a0c2c2ec86ab1f4e0064055816f0e4a0cac010806909320acc9008023044e07cc00f40238d560d8c11490990ee10086015820704fe38bc1b182391f3e0f5c0e982cf0575006618585d9287e081c00c401f846e08e41f880af0156081c14c805100d2332a00bc4e309ca00040b3806b001e00740918695061617641308625038208448b08f7725820e942298fa7282e192c3b884a7143e005c19391e105e225c200ec123024a17643558bfd0c56189c13084872052084400e84910942126c1db8fa7003e138c35f84fb118e092200fc30b0bb21aac949818d01664e7428b401d824640a435585d9090e0c2c1bf801d181a505c0a380b3003e05b419580211e4a14046c9402186560084795831b1d3e11044cb40219dca2d6c6da401f8f6e) (ReplayFast.packedGroup 6 0x1edc01a851f000213940358e0724d63aaa035c1ad1295019e3e6883300ce0e5409782ff1769019e84289ce80cb1d7c3da881720f211fc291869e807b1a9c16e402f807a00d401586f70a4a04bc5338a6b14d21594017402b8df600aa01ec03d25121c34506403d806e19dc032800115de16d413a82d1072a00dc234851f0a1e0bcc55683130402118412c8e3727921de433e85a5270900de28f84c3007a00dc528867500cb16f417c827506263dea01bc037098601aa01bc12f006b2694004c9871102019c01a8285060a08240008987077a11a4004855b0a3e019413e90cd029a056c71987cb006e429455685cf070a4e1457740658cea261c234835d0012019c01a806d08fe120c1828209000216fc1de86a700ca159434b809f00e2417c852917f0b9e0a2c3368aee80cb019c0008af10cea261c0048067006a01b45d2821312560192038c6750a1e20c438c916f04e628ea036c305041200041ae85bf077a11a42ad86750a1e1a9c3dd87b50f66417c3d490a51ffa20bc8bf91770b3a173c71981a50142053411b90cd240e09c4329827d0e2e3e6c2a9806d0aba1a2451b406da1ca2baa01ac98700ce000401a8a6b0012231410988c900c900de1ae86750f961f243e6905f0f6620cc8bf8483051a45ba01ac067001219d4036852100ee20a401a800124222a6a01ac07710521ed43d1800900da148c0d58521006a09d403382130cea147c1de807500e211a48bb88c1006e11fc1f180d1051a0e8403e870f0e3a4b8c051808723d901f6000893080ef00240368523034e148401a80670426147c7fe8077077a01f447d808900e20be403a8b2b206a20c40a7815108d6022a044c07d11f60024033806d00ee3dc429181a70a4200d413a82130cea147c28786a701121c5c235846d098a01c41de827505f201d416c8831040a022e3d4870307c60fa438f80d10145022647d83bd1ffa130c31d803d00ea1334418814f02a21ea41f183e9073e034404792e280fb01f4004806700da01dc7fe8e3302a2053c13a86750a1e1a9c23487171e620ef429181a70a4200d41098089011611fc1cf87bb0f661ea4417917700ea03449718931011f1c7c3c58703068a10442a1837c8113002413a806d0a42148c03380771ffa3cc433a850f0d4e11a438b807d077a1a5c27e83e30f5220c403a8af080fb00040334077800219d42878a7d08d2148c2908a9b05f21adc41787b308fe09d435384690e2e1a5c54c406d840201b2038c4c3007901b603680670a3e130c3ef882900e245fc01e807585f245ba038c07100022a6a038c2f90d7901b613a80671ee201c40008a9b05f201b416a40718a3e130c2df807500e200f601e8ac280eb09d433a82f928ce45ba036c2d11e55019e033806d13d61c34521406d8a3e019c16d80090ab6016444089f522ba2822033c9870986019c035c9fb003a2b0c79b88310eaa4d2a033c5bf00120164035806700e21e8423486750a1e1a9c146828711821ed438b8a0f0abe1a0c06e89dc80d7143c71988bd193a1f243d9806b1181019e02c80090b7e01c41ae84690b7e0ef433a850f00ce0fa43d387b3118211fc035c28b12221a5c5074067829a225444c806514220c241ae85bf077a19d428f850f0142019c04583e309661e9c3d187b31ffa2304798810b051613a40c189110cfa09043fc888118c2020c65e4067810a06ac1688675073e0344051871f0e361c4c3a0810f006e1efc3b3829104f2054a032c35d0b7e0ef433a82ff0d6e00e4418882f20be1ea43d9917f07d236b401b81ab010a0e7c068905880b316fc0d68070801301640048065000200bc54d40658ea627aa02cc00900b219d41de84471519016600484c30a3e00f40178ac2801300244d2404f860a4d6201ec01d00020b6a004c03d009e00f402c88d511b211a433a8009153616f49329103295604dc81086b5105e06ac1ad87d50f66141424080d5021e410a004c8d511b211a433a800113d617040d6915900121f7c3f387e906b60d5c7fe87090f7a1d5c9d284c7090216641e1810f021a141c28280d5089a410c3d887af0e061c7413b81992692075410f405988d2013c02c800113d645643ef905f103e2a6433a850f0d4e142c79a80dd144101660278a9b220620bc3dc869f1531013e25b8a98807b11a433a83bd10a22c1c27e8a8c806f11a41ae88c1026611fa015c0010a49007600e899f005626944cc830909da00dc000831b17ba1f3401e8679220225e481a846707fd00f67af883f0eaa00f44fc934b156500f6a11893c806f0c240158999000200dc56089f90a6a202a01bc001006e28aca1189d4806f00042e5803d09da00da01ec31713f60bf43a8912106422ad201bc68304e6000435380370c8e1a448808979077a00f402794231ebe02244fb404f862e27ec3e08aba807b16142f785aa806f0c5c01b85850b2217bc2d589fb0cba1d4455a40378d060c5c139803713f61d443e08ab50cba2aea01bc66b28463d7c34d883d0ab61db45ab94b5283a27da015c01d061200044cf86f1288e0b1c3c4893c80531b1c00140238bc20ef417382f680431bec292401785be019a008c6f10599003e332941a801319cc857847e800300042ff8009025e005c007868b0bf200448fd929308624ae40118fd91f3e2b449e940118bb2002400b800f0bf20dec1858a1f058e)) (q (ReplayFast.packedGroup 6 0x20f43b187b91e82279c25d855b03ba01ac7e181a5051e0a5413c885b294101ae199873500020344199833500d6259c39a897480d709d42948777204a1d8c421907922ea01ac4dd402d81ca00b452b8a5301ce296406d80010b961bc42fa89df014a06b44cc8df3096e38d470240e78002508c4ef402d800200b4073801d06862802073c02d284626b2016c0e713621a3c1919447143e09f4184829b267640bc9f5928102b6055c2c782670dc63bcc01680e9157246949aa90d701da38541c3855081db1aac24f92050d7e11d2074ce851f4e33d2073c9a712aa09cc000874d127d039650b8001127d038600086ae81bf099c357800281b7295c5298a5510de00044ef40d784ce163c00140358ac200d2068c16d0039030e18a877c816716ec177860480172d1c69585cb0015021e03089cb016627342ff80c301a213a404340d18166273403089cb0b6e3edc065c8291e723d7a043d45327fe11bc1e78f67010d02ce2ff80610dfa02cc22180be816701844e583fd10621f442db86de80c301844c180b3073625c2059c0b30002251c17e825d00c2260c22385ff0612099c724845b180a374c54a84f907e502ce000894705fa01844c185ff139a1bec1ee80b3003d018600084e5128e17fc030826704ba0bf47268091189a063c184833b12e101864a3825d00c2032417e80cb0d823932065c0c90bfe251c12e806125724404184897106263952064c5ff04cd01864a390df000626dc7f88060818f0c249f640c58002251a061c66f134102fe8538992817b429c51140b3861225c2058ce7d0dce39ca057ca81197502b65e98d8b06620ccc71840aba43a26d2053c03b0585023e18d808e814b48dc7f88628813f00bc56f409d8a922472004c00915bd026e07b90cc812b0cbc6d140938c4a08aa047c31312e9022e9408f2281133aa47328eb0810f0bfc37a801e80171ab40054081863a09ec343886480fb0c344f2801e80ef2e043db40758b42029a034d15d1fda07941c4809709520ad42fd843d03921a447ac807326090176353863480af00bc4dd405189da13bc4b48f5712c9012662e82fd0067000449b40258dee1a34376401f803e015c0438da8803f4db4769801f1a7e01a468680ef004a32fc0198ecd21363b5c0b481791ab631b498787390e7a1c74395890108824ce2019c02526da3b4c00f8d3f00d23434024803300ee10fc9b68ed300d234348f0847b0756334476b83f708ba327c0748f771e76060a019c025197e007c69f80691a1a103c019805106ee3b12028c02526da3b4c00f8d3f00d2343421080499db213fc6d48ed701d201748f44033a6da3b4c0348d0d003e012469f4025a6da3b4c0128ed909fa3b3406f84ff1b52007c69f80691a1a03bc0958033008a4c3c39c873d0e6201d47d2805123c20442028c3ab00a101d69b68ed3003e34fc0348d0d01de04ac25a8110804b4db476980691a1a007c69f8025009312d48f44025a6da01f476280891d9a426c76b816901b6356c012840f02f231b404a807526da3b4c0348d0d003e34fc02880ef025600cc02280850e2a022c1a080ac804b036c9b68ed3003e34fc0348d0d017a4764012808118da012404a808b00a30744740814500a1022e01990b50595022606f842926da01a4686801f1a7e3b5c8f491e107ee3c4203ed36d00d2343400f8d3f085e01f484d80df074a117476b83f723c247a203ec42f231d01d69b6801f1a7e01a4686812b1d8647841f0807480ef007c69f806923d23432034c07d1b5201a40448d5b1dae007c69f8ed3025a01140be8c6d00620334042909b00ee0ebc0aa87390e7a130c38e8fa50ad24b941ec821304b6139c7298f7707a23b6c7f88640811305ac76b40699dae36a400f8d3f02d6356c0798069091a3b1425984e9025a0ebc39c873d02fa1c743a1879d18da02142b492e502aa054c1ec85c7098607ec2738f7713fa3b0c45a84f70da23e64a2c40699b5201a476c401f803e3b6402b8da9011204f402b8da9003e3b642808a951d99021e066808718d901a628084ff1d9a1d2c769405da3c202fc1d583f719f611749a7872680af2124740401f9d02007c9028e2500ba015c75f405d80ba1fc202bc057049632fa02bcc61003d012676191e117ed007e740808f02763e9c68684911da612847628393009236a4045909b01ca3b5c0d983fb02de3b6c6ad80f1003e000c19981dd1d7e528402b878f23c1007e09d80e503663b6c68680691a26478400f8dfa811f124484d93792762434c8268ebf055232fc1258e248117035406680c71d9a31b49568cbe80ef0e641d0839300ee13fc7618edb1d8a3b641fb83a3084214bc1e8943d08b5022627f8ed2810f2fb406a80d3018e3b347298cbf010e47141128231080e4762043c0d51d9a0fec76b407d82ea3b5a03bc39307323b141a38ec280eb06d48f7407183ba034c5a4406983da0eac075803a80cf031401881311f12524201bd0651d6900d62ef924a805f147c01a802f00ce114401b86ab09ca102c68b80b118d100de28f8035005e019c0348037072a19dc4e785bd0d6e20a47b8931912e901a622883c50b9a1ac4205904b00d214342d780b10ded01a6358840b041e083403484510b9a4a1c1c184a1201628b4016817d02de0422036cef30815019e4cb806d006e130c3db803500ce4202036c4c309f6) (ReplayFast.packedGroup 6 0x2682000c0110012139400580190002018478c801b061e4e948169228800300049d287cb0eaa1f4400e82e31389007627286f121be442c9a58a5e8003000437885f52216109427c8a4880030bf42728001138a0974063897080371bc405f40198016004400d89cd0a8219dc17e846909da036c061901704f209dc41f883d10761fb41498fe3013a006200dc0110012002c27282fd0036027c276802b081200a404f800106ca20fc41d905f1fc64e9400e402b89da0bf456981ad005610244b6402b89ca000401986ab22160c2437d8ed51bf201b427d402986123b5488586fb0be600cc1c084fb09ca345c53192e928be0dba00eca4926ee278a00dc0010b06437c37d801b009219dc574896d04ea017200dc0010c7a19f402a8ae912da13b40e7401180121394008800b000200cc567802d0b06437c52b86fb01860124565401180661b4c005802d00d60322004c0090066002c4d64009803a004400d830901a2171c1de8469006600a4191800b0012514c3918537098e11f457440298d2a09f403f8679001601644db401b8036034200ec0d10036007406885c7077a02940fd80290056002c004402ba8a200aa014c6a700162ba42888a8b1f7a4c62011c6811e890076068801100160ef4234806124da13a426387cf204a1a3c00087e1061e02aa008c0d108d2000400884ed28ea1f34420800b00b20f1c4ab9017004627140288a328023034402c800b0b8e0ef43538011003a26dc17e86f1003e002c2e383bd0d4e0004019805121be2e7401480bd143228cc0fd803c805326fc2e38630803b002c0008adf147201443188ae88023002c4e280d10bfe111c00e802900220182014c25d0bfe0004017895705fa204c530830904ce38c46e78e48803b00740684011888e00cc3d580111541007612e84470bfe0bf4163800100ae00a480e801c805300a471840579d3a015c71d40db89da1252068c00b130501ae33c803322024154567800100661bc4500806b1389032601984e50b06295a060c0f10e5e044204acd830666025205cc5fd077502ce09881331b6102960058a6880a319e42e88050806700cc00580610de200040b684e3128e25c486f870d136d00ce019800b139900ce9d5803302da000405284ef1ff620ec3ba80ab8016251c91489708067265c019899280c301844e240a582da023c18784e32889024e4c9920d137d02460bb943902be133c07b406b83f6097498c85e501661de201ec5110bd200f2028c65d0a9a5052024c6910cb900d625b8484803b50d4750400b803a002c02484e309ca00d4028806b00223aa4892932b1b32429c0c9949b1d4214040df8eb10b9617d45d4862d17fa124424683f51f0a34ec74c8cb91cd6341a035c0c1133d00d602484e509c6002c000801d0cd617fc048893d01a207bc4bc806b05fa16ec01a86c70d7e1b0c2238e31133a50d4075856f04dd02462ff84b7059a3aa4892809102063452035c2fb127901260058049012601ac25b80010192096471c4093800224f4437899b0b064a244b3406b80d601242ff800b000200748928091225a040c056849703761b9c548915b1b660294a638093012e3762052ce750a023482049c0910bfe10fc54a94c71116050c04b894304ba33d2035c00b1d5d012600580491d5d014625b806b133d012602880490016000400e86f1133e12dc04986f1128a1aac8968a95298e0ec460285fd09f20f1404b851d137a16047e180aa80a301240058001003a3abc378899f128a12dc17e80a5224a3a7402888830a021b9c75540a58de20004049c6af1c7101260058001003a024c75786f1128a15ec08182fd2052012474e409384a6002c000801d02e603ac02b82670b961bc42fa94271e32191c326830f23161b3c37482ef061201ac83483371d5209343c2849124561ee415f8e5d126901ae25b80c080af03ac0b990df092e024c7e140499772014201ac6810069002e00e82c70d1e469455c80011c6a01ac02494470de217d43f0903f0546166c005818500ae117427290df264e156494392490181015e0f891a5207e172c1638ab90d561464210907708be02e48f3836b12fa4c9a024c06b1c6a007442491a515720004808804900ae038400186c7235613e42314057a02238d442491a51572007c37380a501a212dc02b83331d7103467a6899e814b392c6be850309f20732024c001058e007417782f105fa012449e816d059a4cea035ce35003a0b1c3478849234a000494c86af207e313400184e30b3e1b1c16683f305e2259a028c8091b310076028801d0066000417e894a803b01ac0b68309003a12dc0529125109239e2052c01d096e015a035c03312ea01444eb40579b1238d46d140558cf2437c02a86fa8067508c028823b0066000405240518002014402b806b126e02960b6893f190624f202bd42300a30004359894b00ae174433c805113861a0403589750b0610d427289a5130e11a40fb85c70bd60aba028c18f00a200044a582fd00ae19e4052869100a9029600086fb1392007c00190550122404480e8cb680d74824028c00100a2506202bc001129626ec43d897502da015c01640518666094c335806b09da13fc27780f91d9617842f380a5005a138c0b68050814b0294391816d135247c43db40a592de25b4a379291287901ae33f83350666064c335873522ea))) (q (q (ReplayFast.packedGroup 6 0x501c34f401583c6449c176938728d63792009c6e704fa45a4742801309223e9c4088ea31cf23a1c67f8deb00aa06040bd81712702043c0d483d918c636446ab86250c4200541ce8e9a808300fc37385f509f2019a01fc06d00c212dc005806b08d21a9c3fd807d058e2f54448400b801600fc27a8764807f01b40308669096e002c2fa807d0d063fe440b876909ea496c020830f00a241c40de802b27a6203c26f855b00de1cfc01e400ba23601742fa86ad007e11bc34684f524b6229492b806d00c2039c25b800b056e0a94072803313ae137c7528e79060e426405b403f88de13d40ae932b017601840368669225a17d4763805d224a01d40728fb10cce48244eb84b9142e0694129803f0c32526c0248239012e371a03ad32b225a0184028805d00da19a427a80b71f6216c41e7805700de526c333920908823a740d2825300e901be03f806f13121fbc41787b90bfe023c04689971326027455e9483131e2544191902a80df26244c9899100fe12dc04984e900de006c4cb406f80ee023c03f876512a2276c0374093932612dc03f899100ee023c429884f011a265c2fa82ff00de20bc41488330f661ee47fe870929061414283895101aa0644191827d22d2496c49d898b0b8a00d479f91191e8228f41cb8599208618f40ee80ee80ef01dc03f408f92ca101403f408d803601fa03bc66f1311006e369801b00de20a479c808d1ebe01dc4069302811b006c037882f0f7202344cc8955290626b2046c06f10523ce41b2401b803601bc414808d04fa3ce4237815f2872032c2e28f5f1e721a9427484dd0bde07dc98183b90889023600d846f00de20a479c808d1eaa483c04783190fb62ef4a3b84e9009a024a047c8291e722544497895c811b057c00d406f85fe44ca00dc01b018220ea00dc2ff011a01bc04786d314361b6c00d408f8da601dc047408d86360bfc7f7947701b6454c4148f7101ea02344b240f588de13cc7aa920d029a45ec4b640db933a203c4c440c185fe1c1c8a98967062a1772037c06f05fe266413589a91fe6454a037c2ff09da0304037883b2975023e369808f01b602344b440db85fe030415840638196252c03182ff01ea16dc2e189451272251c33286b9105e20a43d98ffd127a4e9401a893b06aa036c9748a2c81eb24f407a894505fe032c4a580630d7620c43e887ed10fa24ec2fe84f901ee24d407c894322ba156c28a40f9928a177c35786df034251ec21f837506d224e207bc0cb129649d43d6893681eb03d4065894b00c60bfc2fa86bb105e1ee44a3893d10fa520c49d893509f249d48ab893681eb032c4a58063061e4d1449d84eb05fe251c8c08f911279032e17f80cb01ea24e2065c0cb127629d449f84ed019624ec53a893f01ee03e44a186851e9624f207cd15d23e2156c4a291bf128d03de12f85ef05fe03f44a340cb8da60bfc0658423127d032e4a580f7127251b4274893d05fe032c8a940f792960bfc07ac5c30d7620a479c93d9128d018e49f8063126e11bc27a924d12720c4c930406382be018c191944c80c724d40af9269128a17d407b8063082a03d207bc93509c203d6026802c81e7098c525408b84120ba40b78169011602b2078d34500cd03be33581a92105023617a85ef011a2f1441486330d71036e27c908a811b080418f85ef0dad019e92d806700fa01fc036806b208e0182033d25b01e6019c06d895d12a225344aa86650119036e06d80ef096e19844b340db81b603be4b88993135a162c4d040db8d0649dc4b490c712cd03067f187070ac502361df865b08d2254a033d25b01e6019c04680c101321f344198b6881830b1c4a982ff2045023633882d105de0c1435c8831105e20a441987550ec63ff438480991342254c42d8989133224f425d84bd077e131c26582730606472c0d485c501ea030438a808d0441026625b8993274a26b2033d25b058e019c097830500aa39ec744829f2719019e07d80f101ee03bc16386ad07b2173407c809901fe32c474382471c72036c31093b71d363a9c814839f26fe36440bf8171030233fc8938c6300ce3e6c70d40ff805a19c4163848d225a44949958265015a0bbc0b886b9224e20bc57387b91ff21a74340895881f70b1c92d805501f33a8c14f912d2656099444140f7800203ba079c0ef09d20002078c09d01df1a343754087810e2712045c30517fe022a06fc09d064609f48b480de805b2574016894681db43d4180825520f5013e8e58337034a094c02740eb80d613ac03f40ab813e007a012c0ab05590006000802481d3000429c40b5800202d2073c0010af903960008c5c81c300044f240db80021bfa068c0010a7903260008f3a818f000439640c580021bb2061c001275902fe000879e817b00049e140ab8002282a052c00110ed027e00086f6813b000437e408180021be203fc001132901f6000895e80db00044e5406b800226ba030c00113450176000897280b300044e0405780020c3202ac00109cd01460008984809300044a4403d800226e2019c0010cf500be00089c6805b000418b89cb04aa0c0483d9198805700049d4402980023d3a00ec00100f9006e00089af136225a404089548033006400d8c57042a314200dc21b0432378a00ccdf51c86085c6354011856a049a005c695056a12aa004c9cf0003002c06280010016) (ReplayFast.packedGroup 6 0x1bc00380151e6e20bc3dc88291e720bfc011892f000200e427a89a4807313a403782d11ffa001c2e2885b1332215c8a3922f002f0efc0fe81f908da11ac160400180de001c00a8f3710523ce4497882f0f72008c3388017000200c618780ec802f00c44d24013a77a001c00a8f37105e1ee44148f390046004c27484f9202e2692009c007002a3cdc41787b900461a0400784b3106a1c2c17f80390026005c026895313a2027c02a8c0b1efa3aba01cc039058e21244e8809f0aed00e604480790002063c5704007800e01b433f9303107a1ee4003806d0cfe3d1403040118bfe0042006c5ff001900260798008806f0b940044035809e0022019d1f1001100c691f8008805f15b4004402b8bea0022013c5f3001100962e780088043173400440198b92002200bc4550011004e22880088023027485386d300121794003808700de1994221825905fe153a005c305012100264cf802f0cde0bfc35c8419005e0bfc004814d001600444b784f5005e19bc009811a8023002c01789ab165e20a404e8010802700bc06f8305106e256a008c4691ffa0e3c853806e801700bc33780810d72007c4148f390026002c0408011060a0d9406b400b94aa299c276800a8027135c017866f0d7220a479c8f5f13910046182802080173d7c53340098012135c017896f165e20a441a8f390e163d7c4e484f50016037c4ad400b805e29740af809b1289002601789ab007225bc4c08b2f117e20a43ad8ffd22924df4274800b00120ee42fe934513a2107c034895b00c61b344de400d860a1492005c4d70b11002611789c8800b02b41638005001602b40048073028200349409245266e36142d185a900220cbc66f828d1acd00463588d7d048e0fb4647400d801602b40048149012a0504094807300f60a5c0088005002e35f46918ce3003e00341098c7700261a3c04f400d808a310406792ed148e1ce439e8d9d0e3a028c054800d07b24d3c6cf839317f210ec0ee81d90a82369c1558d6a802f002c17f80bc801302b40048017059e2ffc0704017801600146be80ad1572469449382431ae90026002800b266e00246be831b04aa018c003400980160bfc18d8007800e0022008c005001602b409d801105fe0cbc61f82cf03d22ffc6b3821b00910046056813b00221e4c00a4011800a09546be4005815a0b1c0568011052e002c199833102764cc472892051c1a31540668031000a0b3c0f49095032e005c9c58095026a13fc388925d0942391a00bc00b015a00449028017234a435c0c14017866202ba008c00b06620ccc62a8d31025a03340188331003e0ccc05680111c96017c7d882c7000239440f481e3052e123484a8e0d1046391a008c331003e0ccc259850307e6392472680171aa6006472883a10021006630f809c802f0ccc198816b19ee016c23d8e4507ee0322008c12d008a03340188333066202140088721260e3e940298de103ae084c4088e0c80231cf43a383f9062227c2005c00b015a004419a801f002e2ffc7d88eb9046e084c00c8c6b0062027455c91a5008617fc2e7943f007634240ce8d3d253e147c0128ebd0c3e14cc75b8eb5006e3cb2012c13501a607741d08071096e15aa00cc047008a388c9028d3c802f002c0088335003e02b41638ab9234a027c3478013003200560318048802720440f490eb014d00467218d7101ca022c05a400b9b3602d405682c7052e469455c800b19ca35fc62180cf006236ac5ff8fb1007602cc69282571681002e6bf80ad0282010c16780e1234a078c89b82451aed001e00580c300221f4401785e500da001c921803c800f002c061809d00060094008875d005e17942ea80130ab603449e985f9205607840de830f01c6001c127805d03ea459485190608027002c04e802500221f4401785150b720144005802f025e4a2402e4011801600bc008844300de027485340118f0e1dbc005801309d2005c06f80c300660044035815f02360c1400a4011817e01f4274800b09d601bc015801100b21a248384011a41a0e247f6809700d211cc254801101d20f1488e8026805706f47f6802a80671a3427481c3263603aa00bc7792632017200ac0b5017e0cda009c7d900c2141425b806c80170184036801300ba002c03586a708d212dc33480e7017a080400a8035002e00cc13a8c1d24121ddc12991511bca016200bc01300ba080405e806d0cd212dc005806b08d2307450b87771ee2012403285cf208a00f200ac46901ba1444340805d01ca38da009c00b00c21a3403586ad0026192c32f80170eca0c8c03684e922d212dc02480b5006a00fc71a849f234a2ae41618015102200f41a58367035a01447018df70b9a44f42d89238807f1d9424d8e84802f002c035806108d21a9c03e801700da0b1c02084b7091d005e03e80130c96002c035806108d21a3435386ad09d213ac062806f00da0b1c00b84b70816224402a8bca8027018433b800b00d611a4353801309d213ac3b2806f00fa483470980588027002c035806108d21a9c03684b7002601f41638041091d004e005806b00c201b425b8035007e1a340528765064609f420091690066012405a8013234a2ae400a4035887e1eac1e9805108a201ba00ac5c904fa1a342fa8015058640fc06c862a802b172425b867708d2204400a814d09921f243d987b9006a)) (q (ReplayFast.packedGroup 4 0x4c00b8975005625c4003867105fe003400a82c900ae000445380ed04aa1f944148835061e08740508ffd0e1606b419f896b031e00bc019925b0466001400e8099277639e2006c013001a259a00ec01312cd00463b187b9051e18f47a0400d802625c4003867105fe454c25b882f0f661d8c3dc8f410e6e1a7c31e83550ab60a3c94e81a527ee25aa001c011263e001c17f801f0006004400b800c8007001c009802300521ab4003801307fa20c43e885b705fe007400f85e504b210cca3d800300de258c11180b88047006c4ba40178036001a009c275000e0bfc89984771051000600089bf004600ac01c8971002600b400380151e6e20a47fe883105fe031c00b934500dd005e274887110da001c00b803b89ea26b200bc5c5245e005c7cc4039804600ac0168007002a3cdc41485c503f613e427a806f228e26b2016c007002a3cdc4148f710ce200b44b89229203e0c3c797895c805b49d40164023800e005479b88291ee23ce433885c5139a504c7fa901712e20c3c27481c328a5004e8b2802c8003000400380151e6e20bc3dc87630f6619c417f899d1e8a12dc39b863d0d3e0d54483828f0ab626cc0d280190a75000600a8001003a001c79b882f0f7220a47b886710046027c015896724520c3c9a2925b00de1aa44cc40018026) (q (ReplayFast.packedGroup 3 0x342e1812f1305003618b8001000a001c338800305fe1adc41788350ec61c2c01a4001800600340008027000e005479b88291ffa20c43aa934b136e268400d8033139a01bc01693a50075003600380151e6e20bc3dc87b310621d542e2800305fe00340009423269638fc4dd81a5003200bc29d89a506aa1cda006c00d00de005434680030056004c06284e924b6001c79b882f0f721ecc2e2867100060bfc00b84b70b5a1cdc0088a3d001e0d5429181a50ab6008429d89a6802f001c2f88998801f001c79b88291ffa19c4007906b0c760e3c4bd400d801a0052009c0070ce200c2006c0070ce200c49a240058006) (ReplayFast.packedGroup 2 0x8005000e0bfc001800f000a09f49fa80008007000c0008025000a082410986b1000e0bfc163800d002200ac01b83b9060a04bc005801f00120fb40268ca912aa253c02585c3106220d43d4870b01e20c3c058833909d6140404183e680230004002800705fe003e18280aa801b25740008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29421 : (runProg 6 (evenMask 217) (s29421,get4 s29421 0) p29421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h26 h28 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5169 u124 124),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1969,Z6622,Z1969,Z1969⟩,⟨Z2878,(R Z7556 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z175,Z4134,Z175,Z175⟩,⟨(R u121 Z1277 121),Z5683,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z6886,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z7696 u28 28) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4634,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1515 32),Z5994,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u48 Z2463 48),(R (R Z7124 u28 28) u46 46),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3319,(R Z7807 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4998 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u107 Z1799 107),Z6370,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2717 u124 124),Z7428,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,Z5453,Z1100,Z1100⟩,⟨Z2008,(R Z6690 u46 46),Z2008,Z2008⟩,⟨Z2903,(R Z7586 u28 28),Z2903,Z2903⟩⟩,⟨⟨Z228,(R Z4332 u106 106),Z228,Z228⟩,⟨Z1370,Z5741,Z1370,Z1370⟩,⟨(R u107 Z2233 107),Z6972,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7722 u28 28) u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4704,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u23 Z1571 23),Z6110,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2573,(R Z7191 u28 28),Z2573,Z2573⟩,⟨Z3376,(R Z7844 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z6442,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7447,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z1128,(R Z5529 u124 124),Z1128,Z1128⟩,⟨(R u48 Z2032 48),Z6783,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2927 57),(R (R Z7642 u28 28) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4410 u124 124),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1392,(R (R Z5787 u106 106) u124 124),Z1392,Z1392⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7003,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3197,(R Z7744 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4915 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨Z2613,Z7259,Z2613,Z2613⟩,Z3441⟩,⟨⟨(R u23 Z935 23),(R (R Z5049 u15 15) u79 79),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u53 Z1888 53),(R Z6495 u28 28),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z7466,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4092 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1221,Z5576,Z1221,Z1221⟩,⟨(R Z2080 u112 112),(R Z6833 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7674 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4532,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1485,Z5862,Z1485,Z1485⟩,⟨(R u78 Z2383 78),(R Z7071 u28 28),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3244,Z7782,Z3244,Z3244⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4965 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1735,Z6302,Z1735,Z1735⟩,⟨Z2671,(R Z7369 u64 64),Z2671,Z2671⟩,Z3564⟩,⟨⟨(R u68 Z1002 68),Z5111,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6546,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7502,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),Z5186,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6638 u46 46),Z1974,Z1974⟩,⟨(R Z2884 u64 64),(R (R Z7563 u46 46) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4166,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u26 Z1294 26),Z5694,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u107 Z2217 107),Z6932,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3014 57),(R (R Z7701 u28 28) u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z436,Z4674,Z436,Z436⟩,⟨(R u78 Z1536 78),(R Z6014 u46 46),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7128,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u107 Z1808 107),Z6390,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2724 53),(R Z7434 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R (R Z5470 u106 106) u124 124),Z1110,Z1110⟩,⟨Z2012,(R Z6706 u64 64),Z2012,Z2012⟩,⟨Z2907,(R Z7604 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z254 u14 14),(R Z4360 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1375,Z5746,Z1375,Z1375⟩,⟨(R u107 Z2237 107),(R Z6982 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7726 u28 28) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R Z4724 u124 124),Z546,Z546⟩,⟨(R (R Z1602 u79 79) u96 96),Z6130,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2582,Z7196,Z2582,Z2582⟩,⟨Z3385,(R (R Z7850 u46 46) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5031 u15 15) u79 79),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1854 68),Z6456,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z7452 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1141 23),(R Z5539 u124 124),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u48 Z2047 48),Z6787,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2932 121),Z7646,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4419,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5827,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R Z2318 u46 46),Z7024,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3205,(R Z7755 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4919 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),Z6234,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z7282 u64 64),Z2639,Z2639⟩,Z3477⟩,⟨⟨(R Z964 u87 87),(R (R Z5053 u15 15) u79 79),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1905 117),(R Z6514 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2780 117),(R Z7478 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4106 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u87 87),(R Z5585 u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2089 57),(R (R Z6838 u28 28) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),(R Z7682 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4548,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1497,(R Z5867 u124 124),Z1497,Z1497⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,⟨Z3258,(R Z7787 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4971 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1750,Z6318,Z1750,Z1750⟩,⟨Z2681,(R Z7400 u28 28),Z2681,Z2681⟩,Z3572⟩,⟨⟨(R u68 Z1010 68),Z5127,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),Z6562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7516 u28 28),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u87 87),Z5192,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1982,(R Z6658 u46 46),Z1982,Z1982⟩,⟨Z2893,(R Z7577 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z207 65),(R Z4178 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5699 u124 124),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u107 Z2222 107),Z6937,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R (R Z7708 u28 28) u46 46),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4682 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1554 32),Z6042,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5008 u15 15) u79 79),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1825 4),(R Z6406 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z7439 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,Z5487,Z1118,Z1118⟩,⟨Z2022,Z6725,Z2022,Z2022⟩,⟨Z2911,(R Z7633 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z269 78),Z4380,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1379,(R Z5775 u106 106),Z1379,Z1379⟩,⟨(R u107 Z2241 107),(R Z6987 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7731 u28 28) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4731,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1609 32),Z6150,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2601,Z7228,Z2601,Z2601⟩,Z3413⟩,⟨⟨Z897,(R (R Z5035 u15 15) u79 79),Z897,Z897⟩,⟨(R u68 Z1862 68),(R Z6477 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z7456,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4078 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1153 23),(R Z5550 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2059,Z6797,Z2059,Z2059⟩,⟨(R u121 Z2937 121),Z7650,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4504 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5837,Z1447,Z1447⟩,⟨Z2325,(R Z7031 u46 46),Z2325,Z2325⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩,⟨⟨Z619,(R (R Z4955 u15 15) u79 79),Z619,Z619⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z7297,Z2660,Z2660⟩,Z3528⟩,⟨⟨Z970,Z5088,Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z6521 u28 28),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),(R Z7483 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,Z5659,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6860,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7687 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4572 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5872 u124 124),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2415,(R Z7084 u28 28),Z2415,Z2415⟩,⟨Z3292,(R Z7795 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z688 78),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1763 u106 106),(R Z6334 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,Z7406,Z2698,Z2698⟩,Z3579⟩,⟨⟨(R u68 Z1016 68),Z5143,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6578,Z1954,Z1954⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7520 u28 28),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R Z5428 u124 124),Z1090,Z1090⟩,⟨Z1996,(R Z6674 u46 46),Z1996,Z1996⟩,⟨Z2899,(R Z7582 u28 28),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z214 65),Z4187,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1358,(R Z5706 u124 124),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z6948 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R (R Z7717 u28 28) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4696,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1560 32),Z6078,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R Z7839 u46 46) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z833,(R (R (R Z5013 u15 15) u79 79) u106 106),Z833,Z833⟩,⟨(R u4 Z1833 4),Z6422,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z7443 u28 28) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1124,(R Z5507 u124 124),Z1124,Z1124⟩,⟨Z2027,Z6761,Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z7638 u28 28),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4384 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1388,(R (R Z5780 u106 106) u124 124),Z1388,Z1388⟩,⟨(R u48 Z2255 48),(R (R Z6991 u28 28) u64 64),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7736,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4909 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z6166 u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2608,(R Z7245 u28 28),Z2608,Z2608⟩,Z3424⟩,⟨⟨(R Z915 u90 90),(R (R Z5045 u15 15) u79 79),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z6490 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z7461,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5565,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2072,Z6823,Z2072,Z2072⟩,⟨(R u121 Z2941 121),(R Z7659 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4511,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,Z5858,Z1472,Z1472⟩,⟨Z2345,Z7048,Z2345,Z2345⟩,⟨(R Z3234 u64 64),(R Z7767 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4961 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1723,Z6282,Z1723,Z1723⟩,⟨Z2665,(R (R Z7352 u28 28) u64 64),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R u4 Z982 4),Z5096,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R (R Z6531 u28 28) u64 64),Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z7487 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4116 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5667 u106 106),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2140,Z6875,Z2140,Z2140⟩,⟨(R u121 Z2977 121),(R Z7692 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4584 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u26 Z1507 26),Z5974,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u107 Z2444 107),(R Z7117 u64 64),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7802 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1788,Z6350,Z1788,Z1788⟩,⟨(R Z2713 u124 124),Z7420,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3594⟩,⟨⟨(R u53 Z1030 53),(R (R Z5154 u106 106) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z7527 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5171,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1971,(R Z6626 u64 64),Z1971,Z1971⟩,⟨(R Z2880 u64 64),(R Z7557 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4147,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z5684 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z6900 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3003 57),(R Z7698 u28 28),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4640 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u26 Z1518 26),Z5998,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 Z2472 48),(R Z7125 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3321,Z7810,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u107 Z1802 107),Z6378,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2718 u124 124),Z7429,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R Z5461 u124 124),Z1104,Z1104⟩,⟨Z2009,(R Z6694 u46 46),Z2009,Z2009⟩,⟨Z2904,Z7588,Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),Z4340,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1372,Z5742,Z1372,Z1372⟩,⟨(R u107 Z2234 107),Z6973,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7723 u28 28) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4708,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1592,Z6118,Z1592,Z1592⟩,⟨Z2576,Z7192,Z2576,Z2576⟩,⟨Z3380,(R (R Z7845 u46 46) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z859,(R (R (R Z5019 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨(R u68 Z1848 68),(R Z6446 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7448,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u23 Z1134 23),Z5531,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u48 Z2038 48),Z6784,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2928 57),Z7643,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨Z1393,(R Z5788 u106 106),Z1393,Z1393⟩,⟨Z2295,Z7004,Z2295,Z2295⟩,⟨Z3198,(R Z7747 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4916 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,Z7260,Z2621,Z2621⟩,Z3443⟩,⟨⟨Z941,(R (R Z5050 u15 15) u79 79),Z941,Z941⟩,⟨(R u53 Z1891 53),(R Z6498 u28 28),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),Z7472,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4098 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1224,Z5577,Z1224,Z1224⟩,⟨(R Z2081 u112 112),(R Z6834 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2946,(R Z7677 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4536,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1487,Z5864,Z1487,Z1487⟩,⟨(R u78 Z2384 78),Z7072,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3245,(R Z7783 u46 46),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4967 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1736,(R Z6306 u28 28),Z1736,Z1736⟩,⟨Z2673,(R Z7387 u64 64),Z2673,Z2673⟩,Z3566⟩,⟨⟨(R u68 Z1004 68),(R Z5112 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z6550,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z7503,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),Z5188,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,Z6646,Z1975,Z1975⟩,⟨(R Z2885 u64 64),(R Z7567 u28 28),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z187 1),Z4174,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u26 Z1296 26),(R Z5695 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2219 107),Z6933,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3036 121),(R Z7702 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z440,Z4676,Z440,Z440⟩,⟨(R u78 Z1546 78),Z6018,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7133 u46 46),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3339,(R Z7827 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5004 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z7435 u28 28),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R Z5472 u106 106),Z1113,Z1113⟩,⟨Z2013,(R Z6710 u64 64),Z2013,Z2013⟩,⟨Z2908,(R Z7617 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z262 78),Z4364,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1376,(R Z5751 u124 124),Z1376,Z1376⟩,⟨(R u107 Z2238 107),(R Z6983 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7727 u28 28) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4727 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6138,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2584,Z7197,Z2584,Z2584⟩,⟨Z3386,(R (R Z7851 u46 46) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5032 u15 15) u79 79),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1857 68),Z6458,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7453,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1146 23),Z5541,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u48 Z2050 48),Z6788,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2933 121),Z7647,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4472,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5829 u124 124),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R Z2319 u46 46),(R Z7026 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3206,Z7756,Z3206,Z3206⟩⟩,⟨⟨Z595,(R (R Z4920 u15 15) u79 79),Z595,Z595⟩,⟨(R u65 Z1694 65),(R Z6250 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z7286 u64 64),Z2645,Z2645⟩,Z3500⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5054 u15 15) u79 79) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),(R (R Z6517 u28 28) u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),(R Z7479 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4108 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5586,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2100 57),Z6839,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7683 u46 46),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4552,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1498,Z5868,Z1498,Z1498⟩,⟨(R u48 Z2403 48),Z7079,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3259,Z7788,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4973 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1760 u106 106),Z6322,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2692,Z7401,Z2692,Z2692⟩,Z3574⟩,⟨⟨(R u68 Z1012 68),Z5137,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1950 u46 46),(R Z6566 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7517 u28 28),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5421 u106 106),Z1076,Z1076⟩,⟨Z1984,Z6662,Z1984,Z1984⟩,⟨Z2894,(R Z7578 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z208 65),Z4182,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1313 26),Z5701,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2223 107),Z6940,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3040 121),(R Z7710 u28 28),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4690,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6054,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7160,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7836 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1827 4),(R Z6407 u28 28),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z7440 u28 28) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1121,(R Z5500 u124 124),Z1121,Z1121⟩,⟨Z2024,(R Z6730 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2914 57),(R Z7634 u28 28),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4381 u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1381,(R (R Z5776 u106 106) u124 124),Z1381,Z1381⟩,⟨Z2242,(R (R Z6988 u28 28) u46 46),Z2242,Z2242⟩,⟨Z3158,(R (R Z7732 u28 28) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),Z4732,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1614 32),(R Z6154 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,(R Z7237 u64 64),Z2602,Z2602⟩,Z3415⟩,⟨⟨(R Z911 u90 90),(R (R Z5042 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1863 68),(R Z6478 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z7457 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4079 u15 15) u79 79),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨Z2062,(R Z6805 u64 64),Z2062,Z2062⟩,⟨(R u121 Z2938 121),(R Z7651 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4508,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1450,(R Z5854 u124 124),Z1450,Z1450⟩,⟨Z2336,(R Z7035 u64 64),Z2336,Z2336⟩,⟨Z3211,(R Z7762 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4956 u15 15) u79 79) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨Z2661,Z7333,Z2661,Z2661⟩,Z3530⟩,⟨⟨(R u4 Z973 4),Z5090,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R Z6526 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),(R Z7484 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5660 u124 124),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6869,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2954 57),(R Z7688 u28 28),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4574 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1502 32),Z5958,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u107 Z2438 107),Z7087,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7797,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4977 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1764 u106 106),Z6338,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2699,(R Z7412 u28 28),Z2699,Z2699⟩,Z3589⟩,⟨⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1955,Z6582,Z1955,Z1955⟩,⟨(R u117 Z2833 117),(R (R Z7521 u28 28) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,Z5430,Z1093,Z1093⟩,⟨Z2004,Z6678,Z2004,Z2004⟩,⟨Z2900,(R Z7583 u28 28),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z218 65),Z4314,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1361,Z5707,Z1361,Z1361⟩,⟨(R u107 Z2228 107),Z6961,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7718 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4698 u124 124),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6082,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z7841 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z6426,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z7444,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,Z5508,Z1125,Z1125⟩,⟨Z2028,Z6779,Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R (R Z7639 u28 28) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4392,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1389,(R Z5782 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2259 48),Z6992,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7738,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4910 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6170,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2609,(R (R Z7247 u28 28) u64 64),Z2609,Z2609⟩,Z3425⟩,⟨⟨(R Z916 u90 90),(R (R Z5046 u15 15) u79 79),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u53 Z1874 53),(R Z6492 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z7462,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1193 32),Z5572,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2077 u112 112),(R Z6828 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7666 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4512,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,Z5859,Z1473,Z1473⟩,⟨Z2346,Z7053,Z2346,Z2346⟩,⟨(R Z3235 u64 64),(R Z7768 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4962 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1726,(R Z6290 u64 64),Z1726,Z1726⟩,⟨Z2666,(R Z7361 u64 64),Z2666,Z2666⟩,Z3538⟩,⟨⟨(R u4 Z986 4),Z5098,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,Z6534,Z1925,Z1925⟩,⟨(R u117 Z2789 117),(R Z7488 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4118 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R (R Z5669 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6877 u64 64),Z2151,Z2151⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R Z7693 u28 28) u46 46),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4587 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7120 u28 28),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7803,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4994 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1789 u43 43),Z6354,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2714 u124 124),(R Z7423 u28 28),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3595⟩,⟨⟨(R u53 Z1032 53),(R Z5156 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z6610,Z1965,Z1965⟩,⟨(R u117 Z2844 117),(R Z7530 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1043 53),Z5179,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1972,Z6630,Z1972,Z1972⟩,⟨(R Z2881 u64 64),(R Z7560 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4150 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),Z5686,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),Z6904,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7699 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u78 Z1534 78),Z6006,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z7126 u28 28),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3323,(R (R Z7814 u46 46) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5000 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1803,Z6382,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z7430 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5463,Z1105,Z1105⟩,⟨Z2010,(R (R Z6698 u46 46) u64 64),Z2010,Z2010⟩,⟨Z2905,(R Z7596 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),Z4354,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1373,Z5743,Z1373,Z1373⟩,⟨(R u107 Z2235 107),(R Z6978 u46 46),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7724 u28 28),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4714,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6122,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2579,Z7193,Z2579,Z2579⟩,⟨Z3382,(R Z7847 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R (R Z5020 u15 15) u79 79) u106 106),Z864,Z864⟩,⟨(R u68 Z1851 68),(R Z6450 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7450,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4052 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u23 Z1135 23),Z5534,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u48 Z2039 48),Z6785,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2929 57),Z7644,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4417,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5824,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2308,(R Z7005 u46 46),Z2308,Z2308⟩,⟨Z3199,(R Z7753 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4917 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1680,(R Z6218 u46 46),Z1680,Z1680⟩,⟨Z2623,(R Z7264 u64 64),Z2623,Z2623⟩,Z3445⟩,⟨⟨Z952,(R (R (R Z5051 u15 15) u79 79) u124 124),Z952,Z952⟩,⟨(R u117 Z1900 117),(R Z6502 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z7475 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4100 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5580,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2082 u112 112),(R (R Z6835 u28 28) u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2947 57),(R Z7678 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4542 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1495,Z5865,Z1495,Z1495⟩,⟨(R u78 Z2394 78),Z7073,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3246,Z7784,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4968 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1738,Z6310,Z1738,Z1738⟩,⟨Z2677,(R Z7397 u64 64),Z2677,Z2677⟩,Z3568⟩,⟨⟨(R u68 Z1006 68),Z5113,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1946 u46 46),(R Z6554 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7508 u46 46),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),Z5189,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,(R Z6650 u64 64),Z1976,Z1976⟩,⟨Z2891,Z7568,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z192 1),Z4175,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u26 Z1305 26),Z5697,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u107 Z2220 107),(R Z6935 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7703 u28 28),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4678,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6022,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2507,(R Z7136 u64 64),Z2507,Z2507⟩,⟨Z3341,(R (R Z7829 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5006 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1818,(R Z6398 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7436 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5482,Z1114,Z1114⟩,⟨Z2014,Z6716,Z2014,Z2014⟩,⟨Z2909,(R Z7622 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z263 78),Z4368,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1377,Z5752,Z1377,Z1377⟩,⟨(R u107 Z2239 107),(R Z6984 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7728 u28 28) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4728 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6142,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2585,Z7199,Z2585,Z2585⟩,⟨Z3390,(R Z7852 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1859 68),Z6462,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7454,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4076 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z1148 23),(R Z5545 u106 106),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z2053,Z6791,Z2053,Z2053⟩,⟨(R u121 Z2934 121),(R Z7648 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4476 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5831,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2320 u46 46),Z7028,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3207,(R Z7758 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z599,(R (R Z4952 u15 15) u79 79),Z599,Z599⟩,⟨(R u65 Z1698 65),Z6254,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R (R Z7289 u46 46) u64 64),Z2648,Z2648⟩,Z3505⟩,⟨⟨Z967,(R (R (R Z5055 u15 15) u79 79) u124 124),Z967,Z967⟩,⟨(R u117 Z1909 117),(R (R Z6518 u28 28) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),Z7480,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5655,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),(R Z6847 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4560 u106 106),Z387,Z387⟩,⟨Z1499,(R Z5869 u124 124),Z1499,Z1499⟩,⟨(R u48 Z2404 48),Z7080,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R Z7791 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4974 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1761,Z6326,Z1761,Z1761⟩,⟨Z2693,Z7403,Z2693,Z2693⟩,Z3575⟩,⟨⟨(R u68 Z1013 68),(R Z5138 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,(R Z6568 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R (R Z7518 u28 28) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z5425,Z1087,Z1087⟩,⟨Z1986,Z6666,Z1986,Z1986⟩,⟨Z2895,(R Z7579 u28 28),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z212 65),Z4185,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z5702 u124 124),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u107 Z2224 107),Z6941,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R (R Z7711 u28 28) u64 64),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4692,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1557 32),Z6062,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z7837 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5010 u15 15) u79 79),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1828 4),Z6410,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z7441 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1122,Z5502,Z1122,Z1122⟩,⟨Z2025,Z6740,Z2025,Z2025⟩,⟨(R u57 Z2916 57),(R Z7636 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z277,(R Z4382 u106 106),Z277,Z277⟩,⟨Z1384,(R Z5778 u106 106),Z1384,Z1384⟩,⟨(R u48 Z2253 48),(R Z6989 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7733,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4906 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1620 32),Z6158,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2606,(R Z7242 u28 28),Z2606,Z2606⟩,Z3417⟩,⟨⟨Z913,(R (R Z5043 u15 15) u79 79),Z913,Z913⟩,⟨(R u68 Z1864 68),Z6486,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z7458,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4080 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5562,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2066,Z6819,Z2066,Z2066⟩,⟨(R u121 Z2939 121),(R Z7656 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4509,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1469,Z5855,Z1469,Z1469⟩,⟨Z2342,Z7038,Z2342,Z2342⟩,⟨(R Z3232 u64 64),(R Z7763 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4958 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨Z2662,(R Z7342 u64 64),Z2662,Z2662⟩,Z3531⟩,⟨⟨(R u4 Z976 4),(R Z5092 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R Z6529 u28 28) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4114 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5662,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),(R Z6873 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7689 u28 28),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4576 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1504 32),Z5966,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u107 Z2439 107),(R Z7107 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7799 u46 46),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4978 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1765,Z6342,Z1765,Z1765⟩,⟨Z2704,Z7413,Z2704,Z2704⟩,Z3591⟩,⟨⟨Z1023,Z5147,Z1023,Z1023⟩,⟨Z1957,(R Z6597 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2834 117),Z7522,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,(R Z5444 u106 106),Z1098,Z1098⟩,⟨Z2005,Z6682,Z2005,Z2005⟩,⟨Z2901,(R (R Z7584 u28 28) u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z219 65),Z4316,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1363 u28 28),Z5728,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2230 107),(R Z6967 u46 46),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7719 u28 28) u46 46),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z4699 u124 124),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1566,(R Z6086 u46 46),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7842 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z6430,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z7445,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1126,Z5521,Z1126,Z1126⟩,⟨Z2029,Z6780,Z2029,Z2029⟩,⟨(R u57 Z2922 57),(R Z7640 u28 28),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4398,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1390,(R (R Z5783 u106 106) u124 124),Z1390,Z1390⟩,⟨(R u48 Z2261 48),Z6993,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3183 u46 46),Z7739,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6174,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2610,Z7248,Z2610,Z2610⟩,Z3427⟩,⟨⟨Z917,(R (R Z5047 u15 15) u79 79),Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z6493 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z7463,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1197 32),Z5573,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2078 u112 112),(R Z6831 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7669 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4516 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1475,(R Z5860 u124 124),Z1475,Z1475⟩,⟨Z2347,Z7068,Z2347,Z2347⟩,⟨Z3237,(R Z7775 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1729,Z6294,Z1729,Z1729⟩,⟨Z2667,Z7364,Z2667,Z2667⟩,Z3540⟩,⟨⟨(R u4 Z989 4),Z5101,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,Z6538,Z1928,Z1928⟩,⟨Z2806,(R Z7490 u28 28),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4120 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1274 121),(R Z5671 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2152,(R Z6882 u64 64),Z2152,Z2152⟩,⟨Z2999,(R Z7694 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),(R Z4588 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5986 u28 28),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u48 Z2459 48),(R Z7122 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7804 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4996 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1790 u43 43),(R Z6358 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2715,Z7424,Z2715,Z2715⟩,Z3596⟩,⟨⟨(R u53 Z1033 53),Z5166,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,(R Z6614 u46 46),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z7538 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),Z5182,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z7561 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4152 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u26 Z1293 26),Z5693,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u107 Z2216 107),Z6910,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3012 57),(R Z7700 u28 28),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4648,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1535,Z6010,Z1535,Z1535⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z7127 u28 28) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3331,(R Z7822 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5001 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u107 Z1805 107),(R Z6386 u46 46),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2722 53),(R Z7433 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5467 u106 106),Z1108,Z1108⟩,⟨Z2011,Z6702,Z2011,Z2011⟩,⟨Z2906,(R Z7601 u46 46),Z2906,Z2906⟩⟩,⟨⟨Z251,(R Z4358 u124 124),Z251,Z251⟩,⟨Z1374,Z5745,Z1374,Z1374⟩,⟨(R u107 Z2236 107),(R Z6981 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7725 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4722 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6126 u28 28),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2581,Z7194,Z2581,Z2581⟩,⟨Z3384,(R Z7849 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5030 u15 15) u79 79),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1853 68),Z6454,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7451,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4064 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u23 Z1137 23),Z5536,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u48 Z2044 48),Z6786,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),Z7645,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5825 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z7022,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3200,Z7754,Z3200,Z3200⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R Z6230 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7277 u64 64),Z2635,Z2635⟩,Z3446⟩,⟨⟨Z958,(R (R Z5052 u15 15) u79 79),Z958,Z958⟩,⟨(R u117 Z1903 117),(R Z6510 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z7477,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4104 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5583,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2083,(R Z6837 u28 28),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z7681 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4544 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1496,(R Z5866 u124 124),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u112 112),Z7076,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3247,(R Z7786 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1744,Z6314,Z1744,Z1744⟩,⟨Z2680,Z7399,Z2680,Z2680⟩,Z3570⟩,⟨⟨(R u68 Z1008 68),Z5114,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z6558,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7511 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R Z5191 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z6654,Z1977,Z1977⟩,⟨Z2892,(R Z7574 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z202 65),Z4176,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u26 Z1310 26) u28 28),Z5698,(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u107 Z2221 107),Z6936,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3038 121),(R (R Z7704 u28 28) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4680,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1553,(R Z6026 u64 64),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7833 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z5007 u15 15) u79 79),Z758,Z758⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),(R Z7438 u28 28),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1116,Z5484,Z1116,Z1116⟩,⟨Z2021,Z6717,Z2021,Z2021⟩,⟨Z2910,(R (R Z7629 u46 46) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z268 78),Z4376,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1378,(R Z5774 u106 106),Z1378,Z1378⟩,⟨(R u107 Z2240 107),(R Z6986 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4730,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1608 32),Z6146,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2600,(R Z7201 u64 64),Z2600,Z2600⟩,Z3412⟩,⟨⟨Z891,(R (R Z5034 u15 15) u79 79),Z891,Z891⟩,⟨(R u68 Z1860 68),Z6470,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7455,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4077 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1151 23),(R (R Z5548 u106 106) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2057,(R Z6792 u64 64),Z2057,Z2057⟩,⟨(R u121 Z2936 121),Z7649,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4500,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5836 u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2323,(R Z7030 u64 64),Z2323,Z2323⟩,⟨Z3208,(R Z7759 u46 46),Z3208,Z3208⟩⟩,⟨⟨Z618,(R (R Z4954 u15 15) u79 79),Z618,Z618⟩,⟨(R u65 Z1700 65),Z6258,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7292 u64 64),Z2649,Z2649⟩,Z3527⟩,⟨⟨(R Z969 u87 87),(R (R Z5056 u15 15) u79 79),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1911 117),(R (R Z6519 u28 28) u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2783 117),(R Z7482 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1234 u96 96),Z5657,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6855 u64 64),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2952 57),(R Z7686 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4568 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1500,Z5871,Z1500,Z1500⟩,⟨(R u48 Z2409 48),(R Z7081 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3263,(R (R Z7793 u46 46) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4975 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1762 u106 106),Z6330,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2696,Z7405,Z2696,Z2696⟩,Z3577⟩,⟨⟨(R u68 Z1015 68),Z5142,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z6570,Z1952,Z1952⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7519 u28 28),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5427,Z1088,Z1088⟩,⟨Z1995,(R Z6670 u64 64),Z1995,Z1995⟩,⟨Z2897,(R Z7580 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),Z4186,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1341,Z5704,Z1341,Z1341⟩,⟨(R u107 Z2225 107),(R Z6945 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3060,(R (R Z7714 u28 28) u46 46),Z3060,Z3060⟩⟩,⟨⟨Z493,Z4694,Z493,Z493⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6070,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7164,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7838 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5011 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),Z6418,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z7442 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1123,Z5505,Z1123,Z1123⟩,⟨Z2026,Z6745,Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R Z7637 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z281,(R Z4383 u106 106),Z281,Z281⟩,⟨Z1386,(R Z5779 u106 106),Z1386,Z1386⟩,⟨(R u48 Z2254 48),(R Z6990 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u64 64),Z7735,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4907 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6162,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2607,(R (R Z7244 u28 28) u46 46),Z2607,Z2607⟩,Z3422⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1865,(R Z6489 u64 64),Z1865,Z1865⟩,⟨(R u53 Z2755 53),Z7459,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5563 u124 124),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2068,Z6820,Z2068,Z2068⟩,⟨(R u121 Z2940 121),Z7657,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4510,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,Z5856,Z1470,Z1470⟩,⟨Z2344,(R Z7042 u28 28),Z2344,Z2344⟩,⟨(R Z3233 u64 64),(R (R Z7765 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4960 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1720,Z6274,Z1720,Z1720⟩,⟨Z2663,(R Z7348 u28 28),Z2663,Z2663⟩,Z3534⟩,⟨⟨(R u4 Z980 4),Z5094,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1919,(R (R Z6530 u28 28) u64 64),Z1919,Z1919⟩,⟨(R u117 Z2787 117),Z7486,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4115 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5666 u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2128 121),(R Z6874 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u26 Z2956 26) 57),(R Z7691 u28 28),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4580 u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u26 Z1505 26),Z5970,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2441,Z7108,Z2441,Z2441⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7801,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4991 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1787 u43 43),(R Z6346 u64 64),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2705,Z7414,Z2705,Z2705⟩,Z3593⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z5152 u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1961,Z6602,Z1961,Z1961⟩,⟨(R u117 Z2835 117),Z7526,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,Z5450,Z1099,Z1099⟩,⟨Z2007,(R Z6686 u64 64),Z2007,Z2007⟩,⟨Z2902,(R Z7585 u28 28),Z2902,Z2902⟩⟩,⟨⟨Z225,Z4324,Z225,Z225⟩,⟨(R Z1364 u28 28),Z5739,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6971 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7720 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z522,(R Z4700 u124 124),Z522,Z522⟩,⟨(R u23 Z1568 23),Z6102,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,⟨Z3375,(R Z7843 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z6434 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z7446,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1127,Z5524,Z1127,Z1127⟩,⟨Z2030,Z6781,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z7641 u28 28),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4406,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1391,(R Z5785 u106 106),Z1391,Z1391⟩,⟨(R Z2266 u43 43),(R Z7000 u64 64),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3196,(R Z7740 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4913 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6202,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2611,(R Z7256 u64 64),Z2611,Z2611⟩,Z3430⟩,⟨⟨(R u23 Z922 23),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u53 Z1885 53),(R Z6494 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z7465,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4090 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1200 32),(R Z5574 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2079,(R Z6832 u28 28),Z2079,Z2079⟩,⟨(R u121 Z2944 121),(R Z7672 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4524,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1484,(R Z5861 u124 124),Z1484,Z1484⟩,⟨Z2382,Z7070,Z2382,Z2382⟩,⟨Z3242,(R Z7781 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4964 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1734,Z6298,Z1734,Z1734⟩,⟨Z2668,Z7365,Z2668,Z2668⟩,Z3563⟩,⟨⟨(R u68 Z999 68),Z5107,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1936,Z6542,Z1936,Z1936⟩,⟨(R u53 Z2807 53),(R Z7501 u28 28),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4132,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1276 121),Z5681,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),(R Z6883 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7695 u28 28),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4632,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5990,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u48 Z2461 48),(R Z7123 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3318,Z7806,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4997 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u107 Z1796 107),Z6362,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2716 u124 124),Z7425,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3613⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),Z5168,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1968,Z6618,Z1968,Z1968⟩,⟨Z2859,(R Z7551 u64 64),Z2859,Z2859⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29421 ok29421)
