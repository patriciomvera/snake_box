import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s30930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 114361558327376) (lf 117111747289221) (lf 117111747289221)) (lf 15772475619)) (node (node (lf 9740205143287027277830) (lf 954848892238331932) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747504683) (lf 128658296356966) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 7674728314962298044424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999)) (node (node (lf 2214731785) (lf 1117009265149542484) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 9150485882748046737466) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 7453205263087864905748) (lf 114912724066449) (lf 114912724066449)) (lf 2105569)) (node (node (lf 50031738740763) (lf 981894675969933336) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 9150639019429028773972) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 828753601907441700) (lf 122610245001371) (lf 122610245001371)) (lf 3244331))) (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 128655075131446) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 5682263782215928414216) (lf 13893181639) (lf 13893181639)) (lf 1892455)) (node (node (lf 42334217707533) (lf 14630871130) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 8412616112101741101100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 7305577262904345001996) (lf 130305886871693) (lf 130305886871693)) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 1117018061242564708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 8412670166292385923136) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 7453376399873705295892) (lf 1794259) (lf 1794259)) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 1053965465221333016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 1103464381204840456) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832738461) (lf 8781587019075087368230) (lf 14832738461) (lf 14832738461)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 128655746220096) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 7453160220494521352200) (lf 114912455614661) (lf 114912455614661)) (lf 6913040457)) (node (node (lf 6346382602072256233604) (lf 900819990360948790) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 7379562420672666271798) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 828750301761896460) (lf 5436465223) (lf 5436465223)) (lf 134155586912434)) (node (node (lf 1946329107) (lf 12214255640) (lf 1946329107) (lf 1946329107)) (node (lf 34638307581975) (lf 8265123239698251857992) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 7674728322658879438870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 103914386186381) (lf 9150359765465805717532) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 134702523645972) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 1071965575314260038) (lf 14967070879) (lf 14967070879)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 109960223064088) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642884) (lf 125358553464916) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411962059)) (node (node (lf 1695889) (lf 900825487650652224) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 8486457137089800208438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 5903633724897170210836) (lf 14966972615) (lf 14966972615)) (lf 2105565)) (node (node (lf 1237015) (lf 864791188308672536) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 9150566957436944203852) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040033) (lf 7453376403172240179226) (lf 2040033) (lf 2040033)) (lf 3326235)) (node (node (lf 2214846487) (lf 8486367050803601473564) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 134702523777060) (lf 46734412128261) (lf 46734412128261)) (lf 15101305041) (lf 3375445)))) (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 5460866824533992112136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772442787)) (node (node (lf 109960357789828) (lf 1116978478823964700) (lf 109960357789828) (lf 109960357789828)) (node (lf 90067113590792198824411146) (lf 7527091331768779194412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7674755336560062316552) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994799)) (node (node (lf 5436088337) (lf 1117012562409111559) (lf 5436088337) (lf 5436088337)) (node (lf 4362477615) (lf 8412697184591615311930) (lf 4362477615) (lf 4362477615)) (node (lf 941365585509941392) (lf 828753600833699860) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 1053952271081603096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864795044787617948) (lf 9150593986731289870426) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253801626) (lf 1071957877390688292) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 119859250413626) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 7305577260705321746440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 65428391780423)) (node (node (lf 81000833945388945089052676) (lf 15436144742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 8412670155297269645356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301325) (lf 8781316788803793485836) (lf 121510062301325) (lf 121510062301325)) (lf 1007699)) (node (node (lf 1812127763) (lf 1117019159478976523) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8634058116775067467840) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 7305604289999667413014) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 15944730714125) (lf 1117021358502264856) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 1103490769484300296) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393756454942) (lf 936849888971980842) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 100064618266635) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 119860189937736) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 7453178234893030866952) (lf 114912455614601) (lf 114912455614601)) (lf 991333)) (node (node (lf 7527046286980775231620) (lf 954863185889493046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 7822320307239519846454) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 828753600296828940) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 5704458261) (lf 13690830872) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 9150566955237920948296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 6051252716781923729434) (lf 1827015) (lf 1827015)) (lf 3162391)) (node (node (lf 121506840682645) (lf 8412535038512355262492) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 1103472078725873686) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 936857579513495614) (lf 53332689952801) (lf 53332689952801)) (lf 3244363))) (node (node (node (lf 188423) (lf 119855827861528) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 123159932829786) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 7305676339897124077576) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458690250)) (node (node (lf 1302663) (lf 1035933474257109003) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 8486484158687564480566) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 5903651739295679725588) (lf 53331750412361) (lf 53331750412361)) (lf 2007229)) (node (node (lf 10256632915856606773254) (lf 1116992771199516696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 9150639015030982262860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354475966664) (lf 7305658338692754096160) (lf 136354475966664) (lf 136354475966664)) (lf 3178785)) (node (node (lf 4228112411) (lf 8265042150715703230492) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1103496268921569316) (lf 117111478853827) (lf 117111478853827)) (lf 15101206689) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 6272523563778688778248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1603336999258325028)) (node (node (lf 221195) (lf 12483387450) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 9150422824656682041388) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 5903624713299868942348) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911023)) (node (node (lf 11879456909) (lf 1117015860944044039) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 9150639005135377612858) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 828759098391920660) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 120407060603027) (lf 1008922871206674456) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 9150639022727563657306) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 101166210334758) (lf 14832853205) (lf 14832853205)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 5682272789415183171592) (lf 40136939708425) (lf 40136939708425)) (lf 127008828350631)) (node (node (lf 95117487743109) (lf 819749699509993516) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 8634058105779951190060) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 7231799293808627335180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 14161191059) (lf 837755296490422296) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 9150611986836148224064) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 6272631657866327261206) (lf 186922681647124) (lf 186922681647124)) (lf 3195149)) (node (node (lf 1279038238836817932) (lf 105563585773596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096901280) (lf 134702523580428) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15101321435) (lf 1071957878195994672) (lf 15101321435) (lf 15101321435)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 85771235328024) (lf 10000343173) (lf 10000343173)) (node (lf 6778363941) (lf 128656283091016) (lf 6778363941) (lf 6778363941)) (node (lf 13490495625) (lf 7231844327605877866504) (lf 13490495625) (lf 13490495625)) (lf 1925227)) (node (node (lf 385055) (lf 1053942377691824182) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 8486403093894271664182) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 891813890684928012) (lf 7449862223) (lf 7449862223)) (lf 25233924214)) (node (node (lf 117108525670547) (lf 15301640216) (lf 117108525670547) (lf 117108525670547)) (node (lf 828762948696850582) (lf 8634103157169387765832) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967005335) (lf 828752501724708890) (lf 14967005335) (lf 14967005335)) (lf 3293463)) (node (node (lf 6936696433977169445004) (lf 7527109337371195686940) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 909811795379175450) (lf 15235375299) (lf 15235375299)) (lf 193520556703776) (lf 3457357))) (node (node (node (lf 1237127) (lf 136348502523928) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 891813890416492552) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946)) (node (node (lf 1695903) (lf 1117002666804314123) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8634085132875273601078) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 7305604288900155785236) (lf 5436448841) (lf 5436448841)) (lf 1153055660864929980)) (node (node (lf 18143619768341) (lf 1116994970222805016) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844703002698) (lf 891813892027105312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162407)) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 101166881923120) (lf 125908377182403) (lf 125908377182403)) (lf 1859683) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736542807803314182) (lf 7305541231908302716936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1099008066820260004)) (node (node (lf 1269899) (lf 13691314252) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 7527172396562072010796) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 6493920523659648335884) (lf 114912724082829) (lf 114912724082829)) (lf 7449747505)) (node (node (lf 14026940553) (lf 1035953267681312868) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 9150485886046581620800) (lf 97318457409680) (lf 97318457409680)) (node (lf 1745107) (lf 936849887495585812) (lf 1745107) (lf 1745107)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 1008926169741606936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 9150621013826612281444) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 936849888703545382) (lf 15101305037) (lf 15101305037)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 119859653066816) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 6493929528659879837704) (lf 5436416069) (lf 5436416069)) (lf 127008761233574)) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 8634103141776224976940) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 828747003226963980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219)) (node (node (lf 12013756563) (lf 1026906483658555416) (lf 12013756563) (lf 12013756563)) (node (lf 169328146415636) (lf 8043735289215570313288) (lf 169328146415636) (lf 169328146415636)) (node (lf 14295916693) (lf 6494019608349008805910) (lf 14295916693) (lf 14295916693)) (lf 3162383)) (node (node (lf 121506840682651) (lf 123155772080156) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 1103464382010146836) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 909834889216999492) (lf 14967070927) (lf 14967070927)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 123158993305676) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 6493992579054663139336) (lf 50033081294923) (lf 50033081294923)) (lf 13355992209000575352874)) (node (node (lf 1187979) (lf 981886982677020730) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 8265060179407863906358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 891789696731430924) (lf 16040730831) (lf 16040730831)) (lf 1007675)) (node (node (lf 116558702747794) (lf 900814488306286616) (lf 116558702747794) (lf 116558702747794)) (node (lf 12886417590) (lf 8265096220299510841420) (lf 12886417590) (lf 12886417590)) (node (lf 1843413) (lf 828755800259641370) (lf 1843413) (lf 1843413)) (lf 3162395)) (node (node (lf 8117414155484147122316) (lf 7822284264148849655836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505150531) (lf 1103490771094913056) (lf 55530505150531) (lf 55530505150531)) (lf 17248821471) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 864776899690758172) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 891787497708175368) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906676941)) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 8634112154473037873206) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 6272613642368306118676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2097374)) (node (node (lf 1261025489527685140) (lf 1053947873035026456) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846779546229620890) (lf 8634103163766457532500) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 891800691847708704) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 16443179070) (lf 125908377215173) (lf 125908377215173)) (lf 15504023779) (lf 3244383))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 8486529180390187106332) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 1103496271203270726) (lf 125907840311429) (lf 125907840311429)) (lf 15504007363)) (node (node (lf 79174032212100) (lf 981870490002604060) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438613270563) (lf 136354877866086) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 7453376393276635529224) (lf 1679437) (lf 1679437)) (lf 7449960551)) (node (node (lf 3288473609) (lf 1026940570868416602) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 7674566191972782178324) (lf 123709085524113) (lf 123709085524113)) (lf 2105537)) (node (node (lf 50031738707987) (lf 1008916274136809496) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 8412724223781565628506) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 828755800930730020) (lf 120410684874907) (lf 120410684874907)) (lf 3309867))) (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 136351656640566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503794375) (lf 6124985639985762959368) (lf 15503794375) (lf 15503794375)) (lf 7449927751)) (node (node (lf 42334217674757) (lf 15033491552) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633859947400709554314) (lf 9150485875051465343020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 7453151215494289850380) (lf 121510062301381) (lf 121510062301381)) (lf 974931)) (node (node (lf 1204243) (lf 1053968763756265483) (lf 1204243) (lf 1204243)) (node (lf 450611) (lf 9150539929242110165056) (lf 450611) (lf 450611)) (node (lf 1728707) (lf 7674737328758622568468) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 1286173) (lf 1117015860944044056) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 1103472077786349576) (lf 106115557105825) (lf 106115557105825)) (node (lf 8265136760400524181660) (lf 828759099868315690) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 136352327729216) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 7674521149379438624776) (lf 13490512069) (lf 13490512069)) (lf 991335)) (node (node (lf 7526974222789667537028) (lf 918834384642424839) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 8412580088802280210486) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 5704425491) (lf 12482723864) (lf 5704425491) (lf 5704425491)) (node (lf 65425170161703) (lf 8412697192288196706376) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827027) (lf 7674737329858134196246) (lf 1827027) (lf 1827027)) (lf 3326223)) (node (node (lf 121506572230797) (lf 7084369465202851627036) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 101165002874900) (lf 13624713411) (lf 13624713411)) (node (lf 1827023) (lf 936859785516154954) (lf 1827023) (lf 1827023)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 109960491499544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7674593206973476683784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411962027)) (node (node (lf 1302667) (lf 900825487919087680) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 828744804740546580) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 84022336846697872777953286) (lf 900819985864507416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 9150593979034708475980) (lf 16644571321) (lf 16644571321)) (node (lf 2040009) (lf 7674737332057157451802) (lf 2040009) (lf 2040009)) (lf 3440925)) (node (node (lf 4228128799) (lf 8633941003393546321948) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 101166076616740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15101304993) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 5534653800828964536328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8634112179769926238370)) (node (node (lf 109960827576454) (lf 11543863340) (lf 109960827576454) (lf 109960827576454)) (node (lf 90068884478223274941366282) (lf 8412535047308448284716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8191291192222633558024) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823)) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 8634058113476532584506) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 7305658332095684329492) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 102815008792731) (lf 1117002666804314136) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 8486529214475047567450) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 7674737337554715590692) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 123157785346106) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 7453151213295266594824) (lf 1646665) (lf 1646665)) (lf 61029808136231)) (node (node (lf 81000834017446539126980612) (lf 15704612970) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 6051207673089068548108) (lf 130306155323533) (lf 130306155323533)) (lf 1007667)) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9150566950839874437184) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 1103496267042521096) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393756454942) (lf 1071957877793341482) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 123154362793995) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 123158724870216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 7674539163777948139528) (lf 13490512009) (lf 13490512009)) (lf 827465)) (node (node (lf 253969) (lf 981884783653765174) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8043681236124437119030) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 828755799320117260) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 5704491029) (lf 14227767320) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 8634085142770878251080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 828750302701420570) (lf 1826967) (lf 1826967)) (lf 3211543)) (node (node (lf 103914654638221) (lf 9150404801462079504412) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 134702523662358) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 7674737355146901635140) (lf 193520556818512) (lf 193520556818512)) (lf 3260747))) (node (node (node (lf 319495) (lf 119856096296984) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 125358956118106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 828759097586614280) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458690218)) (node (node (lf 1433735) (lf 918844284475113544) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 8634058111277509328950) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 6051225691885624573972) (lf 5436465225) (lf 5436465225)) (lf 1941725)) (node (node (lf 12282159251) (lf 864793387331960856) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 8265123246295321624660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 7305703374689027883040) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 6375596059) (lf 8412616103305648078876) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 134702523793446) (lf 125907571876035) (lf 125907571876035)) (lf 17248821409) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 126455380754476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (lf 125909316706469)) (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 7379562415175108132908) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 6051198665889813790732) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1076488969238724782)) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 8043681241621995257920) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 7305703368091958116372) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 120409073885339) (lf 1026937269984591896) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 8634103170363527299168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 882806693175001126) (lf 14832853197) (lf 14832853197)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (node (lf 5436416071) (lf 5903633718300100444168) (lf 5436416071) (lf 5436416071)) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 900814492802809900) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 7453160222693544607756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13651140118577370775602)) (node (node (lf 10403111059) (lf 864776894657298456) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 9150639008433912496192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531270608053633044) (lf 6493992586751244533782) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 1279039888305586188) (lf 109961632350236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620096835744) (lf 101164466003980) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15101321435) (lf 891809487940730928) (lf 15101321435) (lf 15101321435)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 1105944) (lf 11074084997) (lf 11074084997)) (node (lf 6778298373) (lf 136352864600136) (lf 6778298373) (lf 6778298373)) (node (lf 14027399305) (lf 7305631303900850290696) (lf 14027399305) (lf 14027399305)) (lf 61030076604459)) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 8633977046484216512566) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 909828289194442764) (lf 14027448523) (lf 14027448523)) (lf 140754200461496)) (node (node (lf 117108525670533) (lf 15435874328) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167352037526) (lf 9150611991234194735176) (lf 101167352037526) (lf 101167352037526)) (node (lf 14161600663) (lf 7305649328194964455450) (lf 14161600663) (lf 14161600663)) (lf 3326231)) (node (node (lf 8117288054694580748428) (lf 8264979100320919928860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8338874188302428700867) (lf 1103472079396962336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025212113) (lf 3490125))) (node (node (node (lf 1368199) (lf 10470121500) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 936849886690279432) (lf 129206509461699) (lf 129206509461699)) (lf 15906726117)) (node (node (lf 1695919) (lf 1117002668079775816) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 9150593966940080570422) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 7674539170375017906196) (lf 6510223437) (lf 6510223437)) (lf 17248936159)) (node (node (lf 13745439023113) (lf 954868679756480536) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366643826858) (lf 8486511196778003169364) (lf 103366643826858) (lf 103366643826858)) (node (lf 12765696389844703002650) (lf 909828290536620064) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211559)) (node (node (lf 10805829787) (lf 9150503880653881835548) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 1103490772168654896) (lf 117111747322053) (lf 117111747322053)) (lf 6913040483) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 119858981978166) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106405347334) (lf 7453115184498247565320) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1099004218327990436)) (node (node (lf 1400971) (lf 13691347020) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 7822320301741961707564) (lf 129204361715875) (lf 129204361715875)) (node (lf 130305886871749) (lf 828743704692031500) (lf 130305886871749) (lf 130305886871749)) (lf 663601)) (node (node (lf 11879587985) (lf 1035953267949748324) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 8265060184905422045248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 891794094777942036) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 1026940568519524376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 9150639028225121796196) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304989) (lf 999900283486847014) (lf 15101304989) (lf 15101304989)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 828744803935240200) (lf 44535120437257) (lf 44535120437257)) (lf 130857387475110)) (node (node (lf 112710479093893) (lf 837769595577647158) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 9150638997438796218412) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 7305604284502109274124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859795)) (node (node (lf 14161240211) (lf 1053928081825431576) (lf 14161240211) (lf 14161240211)) (node (lf 20669825044) (lf 8412670170690432434248) (lf 20669825044) (lf 20669825044)) (node (lf 14832804037) (lf 936849887629803542) (lf 14832804037) (lf 14832804037)) (lf 3211535)) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 720657312494387220) (lf 4765294659) (lf 4765294659)) (node (lf 1827035) (lf 936856486981271620) (lf 1827035) (lf 1827035)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 100064886702104) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642914) (lf 136353133035596) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 7231862342004387381256) (lf 58829174317131) (lf 58829174317131)) (lf 13355992207350703931434)) (node (node (lf 1187975) (lf 1026922978950807610) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 9150503894947532996662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 7305793435686459179020) (lf 13893198023) (lf 13893198023)) (lf 3113082)) (node (node (lf 116558232961156) (lf 981879282806915096) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 9150539935839179931724) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745097) (lf 7305676349792728727578) (lf 1745097) (lf 1745097)) (lf 3195163)) (node (node (lf 8117414157133615890572) (lf 8043645193033766928412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 936836691678330912) (lf 46734412161093) (lf 46734412161093)) (lf 15101321377) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 900805696441352220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 936823494652968968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906676909)) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 8043645209526441345082) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 828750302298767380) (lf 114912858317001) (lf 114912858317001)) (lf 17181819102)) (node (node (lf 1261025489527685128) (lf 1116998268757737496) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 102816283967642) (lf 9150611997831264501844) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350171) (lf 7305793446681575456800) (lf 122610379350171) (lf 122610379350171)) (lf 3326247)) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 134703329247300) (lf 117111478853765) (lf 117111478853765)) (lf 15772459235) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 9150638988642703196188) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182341) (lf 1103496271471706186) (lf 125908377182341) (lf 125908377182341)) (lf 15504007331)) (node (node (lf 900799099506311300) (lf 1026906486276390940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58826892337187) (lf 136355146301546) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 7674737322161552801800) (lf 44535388921925) (lf 44535388921925)) (lf 61030076833839)) (node (node (lf 5435957257) (lf 1026940571136852058) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8634031091878768312378) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 6272631656766815633428) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018049)) (node (node (lf 85231410240267290920763402) (lf 1026930672914726936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 8486511200076538052698) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 828759099465662500) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440941))) (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505680) (lf 109963645616186) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503777987) (lf 828743704423596040) (lf 15503777987) (lf 15503777987)) (lf 7449927719)) (node (node (lf 42334217805837) (lf 15033524320) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 9150503889449974857772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323589) (lf 7674512144379207122956) (lf 130306155323589) (lf 130306155323589)) (lf 974899)) (node (node (lf 1543675923) (lf 1117019159478976519) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 8265123235300205346880) (lf 483379) (lf 483379)) (node (lf 1728659) (lf 8191246162823429537812) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 18143888236565) (lf 1053967664244621336) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1103478674856214536) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 891813892698193962) (lf 1826911) (lf 1826911)) (lf 3309887))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 112163608428616) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 8191029983444245594120) (lf 110514274869385) (lf 110514274869385)) (lf 843849)) (node (node (lf 7527046280383705464964) (lf 918834384642424843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9150449851752004452406) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 7674566187574735667212) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 1946361877) (lf 12885426200) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 8486484168583169130568) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 8191246163922941165590) (lf 1728711) (lf 1728711)) (lf 3195157)) (node (node (lf 88521223348365) (lf 7379517370382741323804) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 1103489670777962516) (lf 14161584323) (lf 14161584323)) (node (lf 1826975) (lf 999913478834339920) (lf 1826975) (lf 1826975)) (lf 3162443))) (node (node (node (lf 1105927) (lf 112159246352408) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 128657088397396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 6494019600652427411464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411765419)) (node (node (lf 1433739) (lf 954868683447631936) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 8265123229802647207990) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7305586274501646270484) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 10256524826167014998022) (lf 981884780365135896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 7231862355198526914592) (lf 15101239497) (lf 15101239497)) (lf 3490077)) (node (node (lf 6375612447) (lf 9150449837458353291292) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 1103489671851704356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890896033) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 119858310889516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670170696942895236) (lf 5682227753418909384712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069)) (node (node (lf 1138699) (lf 12214255627) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8633895976193365557292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 5534689831825006821388) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943791)) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 9731940489) (lf 9731940489)) (node (lf 4362477613) (lf 9150566947541339553850) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 6494019607249497178132) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195139)) (node (node (lf 120407194837147) (lf 1008918473160097816) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 8634103167064992415834) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 828755801064947750) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1008911880453062800) (lf 125356808634426) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453701) (lf 7674512142180183867400) (lf 44535120453701) (lf 44535120453701)) (lf 131407143526599)) (node (node (lf 81000834017453136398098442) (lf 16644104312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 6272568601973985820684) (lf 121509793800333) (lf 121509793800333)) (lf 811091)) (node (node (lf 10403094675) (lf 1117021359777448042) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8634085138372831739968) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7305631311597431685142) (lf 46734814781461) (lf 46734814781461)) (lf 3326217)) (node (node (lf 1279039888305635348) (lf 100066027552796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869298094524989600) (lf 1103463281961631756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1576312652513787934) (lf 7674737340853250474026) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 6125039683181291503624) (lf 14027399365) (lf 14027399365)) (lf 8121000009)) (node (node (lf 385041) (lf 1008906381418037302) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 8265042165009354391606) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 7305703363693911605260) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 5704425477) (lf 14630469656) (lf 5704425477) (lf 5704425477)) (node (lf 101167352135846) (lf 9150593976835685220424) (lf 101167352135846) (lf 101167352135846)) (node (lf 1630359) (lf 7305631313796454940698) (lf 1630359) (lf 1630359)) (lf 3227927)) (node (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 1103472078994309146) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 7674755369545411149892) (lf 193520556818464) (lf 193520556818464)) (lf 3342667))) (node (node (node (lf 581639) (lf 123154362794008) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 126458467762266) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 7305703361494888349704) (lf 120410282221763) (lf 120410282221763)) (lf 1071986469458493610)) (node (node (lf 1695879) (lf 1117002666804314119) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 9150566945342316298294) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 6125012668180596998164) (lf 6510223439) (lf 6510223439)) (lf 1941693)) (node (node (lf 12282224791) (lf 900822184887795736) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 8412697198885266473044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 101165807681568) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 4228112407) (lf 8633977032190565351452) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 101166210834470) (lf 117111747289283) (lf 117111747289283)) (lf 141302345375905) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 136350985551916) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027628456416746422278) (lf 828739306377019400) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 130307497435301)) (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8412580083304722071596) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (lf 909393)) (node (node (lf 10805715081) (lf 1117015860944044043) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 8265042170506912530496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 101165002375188) (lf 5704933443) (lf 5704933443)) (lf 3260675)) (node (node (lf 120409073901723) (lf 1053958868151468056) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 891813892429758502) (lf 14832853149) (lf 14832853149)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 3422855203) (lf 109964048269376) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453641) (lf 6051207670890045292552) (lf 44535120453641) (lf 44535120453641)) (lf 130857387704518)) (node (node (lf 112710479126669) (lf 954857688331354156) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 8634085127377715462188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707800064226900869260) (lf 7674521151578461880332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 12013723795) (lf 900805692213133336) (lf 12013723795) (lf 12013723795)) (node (lf 20669939748) (lf 7822338331533634011208) (lf 20669939748) (lf 20669939748)) (node (lf 186922681532436) (lf 7231862349700968775702) (lf 186922681532436) (lf 186922681532436)) (lf 3260685)) (node (node (lf 88521223397525) (lf 116558702215196) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 1103490769752735756) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843423) (lf 7674737344151785357360) (lf 1843423) (lf 1843423)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 1138712) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 116561923440716) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 7674566185375712411656) (lf 936859236700815496) (lf 936859236700815496)) (lf 13355992209000575549514)) (node (node (lf 647215) (lf 918836587893719098) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 9150485880549023481910) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 936849886958714892) (lf 14027448519) (lf 14027448519)) (lf 1007723)) (node (node (lf 85771907383428) (lf 15704342552) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617260679318) (lf 9150620998433449492552) (lf 100617260679318) (lf 100617260679318)) (node (lf 14966907031) (lf 828753601236353050) (lf 14966907031) (lf 14966907031)) (lf 3408153)) (node (node (lf 8117414157133615939732) (lf 9150422815860589019164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (lf 123710025212065) (lf 3539277))) (node (node (node (lf 1630343) (lf 819740903416971292) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 999900281473581064) (lf 129207314800843) (lf 129207314800843)) (lf 15906726093)) (node (node (lf 7600842271574581133446) (lf 1026932874555457612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 6051252713483388846100) (lf 6510223433) (lf 6510223433)) (lf 17181819102)) (node (node (lf 18143619768329) (lf 981890277923356696) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366643826842) (lf 9150593983432754987092) (lf 103366643826842) (lf 103366643826842)) (node (lf 12765696389844702937114) (lf 936849888300892192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227943)) (node (node (lf 10805829783) (lf 8265096193911231774748) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1103496269726875696) (lf 125907840344261) (lf 125907840344261)) (lf 7181475939) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 7674476113383164837896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9003074083391570215076)) (node (node (lf 1663115) (lf 14228185172) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 8043681230626878980140) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 666609714825691148) (lf 112713566560397) (lf 112713566560397)) (lf 202317522141232)) (node (node (lf 14027071633) (lf 1053967666459263076) (lf 14027071633) (lf 14027071633)) (node (lf 105564995960976) (lf 9150503900445091135552) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916739) (lf 7453367392674450538516) (lf 14295916739) (lf 14295916739)) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 1053962166686400536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 16443179131) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832804045) (lf 1071957877524906022) (lf 14832804045) (lf 14832804045)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 7231799291609604079624) (lf 4899512329) (lf 4899512329)) (lf 1071983720075411622)) (node (node (lf 112711552835717) (lf 900819985864507399) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 8043618185729653817398) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 7674539165976971395084) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 1116978477548142616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8634031099575349706824) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 7305793441184017317910) (lf 14832803989) (lf 14832803989)) (lf 3244303)) (node (node (lf 103914386186389) (lf 126454307012636) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 1103478675661520916) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 1071964475802632260) (lf 14967070879) (lf 14967070879)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 102263909990424) (lf 11074183301) (lf 11074183301)) (node (lf 125355399856260) (lf 119860995244116) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 7305649318299359805448) (lf 50032947060803) (lf 50032947060803)) (lf 131407546245291)) (node (node (lf 1302673) (lf 1035930175722176523) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 8265096208204882935862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 7674737324360576057356) (lf 14966972619) (lf 14966972619)) (lf 2105589)) (node (node (lf 954848892909928580) (lf 1026915279751708696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8265123241897275113548) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040021) (lf 936849887898239002) (lf 2040021) (lf 2040021)) (lf 3244315)) (node (node (lf 1302559) (lf 8265006121918684200988) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1103478676735262756) (lf 55530505183301) (lf 55530505183301)) (lf 141302345490641) (lf 3260753))) (node (node (node (lf 9740205138888510980100) (lf 900805696709787676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 7305793433487435923464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906480301)) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 720657308400746516) (lf 123709085573321) (lf 123709085573321)) (lf 1949918)) (node (node (lf 1269787) (lf 918844280247222296) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 8634112170965712289876) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 7674728328156437577760) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 14966579351) (lf 9150566931048665137180) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 134703463465030) (lf 125907571875973) (lf 125907571875973)) (lf 15369789635) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 102266124582956) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 1103512764549021776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772442819)) (node (node (lf 900799099506311300) (lf 1035913683047514123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8191246156226359771144) (lf 44535388921869) (lf 44535388921869)) (lf 16040943847)) (node (node (lf 3288604689) (lf 1035947767908483083) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 9150539925943575281722) (lf 35737416622125) (lf 35737416622125)) (node (lf 8265082710607389065360) (lf 6493992585651732906004) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17248821441)) (node (node (lf 85232590831888008332066826) (lf 1035937872303685656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 8634085152666482901082) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 909828290805055524) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079196) (lf 116560715481146) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503843527) (lf 7231790284410349322248) (lf 15503843527) (lf 15503843527)) (lf 6912794663)) (node (node (lf 80999653353768227677749252) (lf 15301959780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 8265096202707324796972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (lf 1007715)) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8412697187890150195264) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 7674755343157132083220) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 18143888236557) (lf 1117018059967332376) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 134702523547656) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690034719) (lf 909828291207708714) (lf 53332690034719) (lf 53332690034719)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 1105931) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 116561655005256) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 7305604282303086018568) (lf 14027399367) (lf 14027399367)) (lf 8121016393)) (node (node (lf 7527046286980976582794) (lf 918834388870463542) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 7527172402059630149686) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 828752500785184780) (lf 5302214727) (lf 5302214727)) (lf 2007253)) (node (node (lf 46731190542357) (lf 13422362648) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 8634058121173113978952) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 7674755344256643710998) (lf 1728663) (lf 1728663)) (lf 3277077)) (node (node (lf 103914654638229) (lf 8043600157037493141532) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 1103490770289606676) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1071971072872398928) (lf 1843297) (lf 1843297)) (lf 3195211))) (node (node (node (lf 73735) (lf 116557561364504) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 136353669906516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 828755799051681800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 129207851638955)) (node (node (lf 1695883) (lf 1026926277485690944) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 8412697182392592056374) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 7674521155976508391444) (lf 1712209) (lf 1712209)) (lf 2007261)) (node (node (lf 10256632915856673923078) (lf 1026920777309929496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950549) (lf 828753601639006240) (lf 16711950549) (lf 16711950549)) (lf 3522845)) (node (node (lf 2080595991) (lf 8043681221830785957916) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 1103490771363348516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 17248821457) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 123156845821996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 6051162634893771505672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549)) (node (node (lf 106507) (lf 12214951990) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 5682263784414951669772) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040911055)) (node (node (lf 10805715085) (lf 1035951066443415563) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150593969139103825978) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229187940496) (lf 828755799856988180) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3219847)) (node (node (lf 102814874558611) (lf 1117004865827602456) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 9150612001129799385178) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 828759099599880230) (lf 15101305051) (lf 15101305051)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 8191020976244990836744) (lf 4899528773) (lf 4899528773)) (lf 131407143526567)) (node (node (lf 81000834017453136196747268) (lf 16644137080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 8412697176895033917484) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 6493929530858903093260) (lf 130305886822541) (lf 130305886822541)) (lf 811059)) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 9150593972437638709312) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 7674566193072293806102) (lf 186922681647172) (lf 186922681647172)) (lf 3178765)) (node (node (lf 1279039888305635340) (lf 102265050841116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620096901296) (lf 1103472078054785036) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1576312102422429726) (lf 936849889374634032) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 85770966892568) (lf 9463472261) (lf 9463472261)) (node (lf 3020202019) (lf 126457259802696) (lf 3020202019) (lf 3020202019)) (node (lf 114912455598217) (lf 828750301493461000) (lf 114912455598217) (lf 114912455598217)) (lf 991305)) (node (node (lf 647185) (lf 1035927976698888203) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 8412616117599299239990) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 882806691430170636) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 83418980732527781374738436) (lf 15033171992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167352135830) (lf 8486529204579442917448) (lf 101167352135830) (lf 101167352135830)) (node (lf 14967005383) (lf 7674566195271317061658) (lf 14967005383) (lf 14967005383)) (lf 3277079)) (node (node (lf 103914386137229) (lf 7379535384781250838556) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 1103490770692259866) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 8781587036667273412678) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375437))) (node (node (node (lf 1122439) (lf 125353654517784) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 882806691161735176) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954)) (node (node (lf 1433759) (lf 1117002667811340360) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 8412724203990356328502) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 828747003763834900) (lf 53331750395977) (lf 53331750395977)) (lf 1810621)) (node (node (lf 819742003734659206) (lf 1008908577555300376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 8634058127770183745620) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 882806692772347936) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 134702523875376) (lf 125907840311491) (lf 125907840311491)) (lf 9445746397716005126304) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 109963377180726) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 7231754255613330292744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1099008066820260036)) (node (node (lf 1155211) (lf 13422911560) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 9150449846254446313516) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301387) (lf 6272559594774731063308) (lf 121510062301387) (lf 121510062301387)) (lf 909361)) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 8633977051981774651456) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 909828289731313684) (lf 5704933395) (lf 5704933395)) (lf 3285391)) (node (node (lf 120409073868947) (lf 1117009263874179096) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 9150639026026098540640) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 909828290939273254) (lf 15101305045) (lf 15101305045)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 6124994647185017716744) (lf 4899528713) (lf 4899528713)) (lf 130857387704486)) (node (node (lf 112711552868493) (lf 1026915282369413164) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 9150593961442522431532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132620) (lf 6051225687487578062860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007251)) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 20669939732) (lf 9150503904843137646664) (lf 20669939732) (lf 20669939732)) (node (lf 14295916741) (lf 828753600967917590) (lf 14295916741) (lf 14295916741)) (lf 3326221)) (node (node (lf 88521223397517) (lf 119857237147676) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 1103496267310956556) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321375) (lf 891820490707484740) (lf 15101321375) (lf 15101321375)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 94567060045848) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 119860458373196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (lf 13355992209000575549482)) (node (node (lf 81605370723245044590002182) (lf 954865384912748602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 8043699250522946633782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 1071957875780075532) (lf 14966989007) (lf 14966989007)) (lf 1007707)) (node (node (lf 954848892909928580) (lf 16643981336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9150639012831959007304) (lf 136902151184567) (lf 136902151184567)) (node (lf 122059885166742) (lf 7305658335394219212826) (lf 122059885166742) (lf 122059885166742)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 7379562406379015110684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412128323) (lf 101165808181280) (lf 46734412128323) (lf 46734412128323)) (lf 15101321425) (lf 3178833))) (node (node (node (lf 1122313) (lf 837755301926486044) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 1071957875511640072) (lf 129207314768067) (lf 129207314768067)) (lf 15906726061)) (node (node (lf 1187857) (lf 1035940071326973963) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 8634103147273783115830) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 6125039689778361270292) (lf 53331750363153) (lf 53331750363153)) (lf 2097390)) (node (node (lf 18143619751945) (lf 1026926274868150296) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366643761306) (lf 8486529211176512684116) (lf 103366643761306) (lf 103366643761306)) (node (lf 12765696388194831515674) (lf 999900283084193824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260711)) (node (node (lf 14966595743) (lf 8412670146501176623132) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 1103512762401538096) (lf 112713432342661) (lf 112713432342661)) (lf 7181492323) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512067) (lf 5534689829625983565832) (lf 13490512067) (lf 13490512067)) (lf 1099008066820014244)) (node (node (lf 1155085) (lf 14228217940) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8265042159511796252716) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849485) (lf 7231790286609372577804) (lf 121509793849485) (lf 121509793849485)) (lf 1007735)) (node (node (lf 14027202705) (lf 1117018060974129252) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 7674728321559367811092) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 1117012562409111576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171377) (lf 1103463281693196296) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 7674737338654227218470) (lf 14832803997) (lf 14832803997)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (node (lf 5436416009) (lf 7305586267904576503816) (lf 5436416009) (lf 5436416009)) (lf 843877)) (node (node (lf 112711552966797) (lf 900819985864507403) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 8412553067204515938358) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 6051252709085342334988) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 1220629) (lf 11543085080) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 9150539933640156676168) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295802005) (lf 7453367393773962166294) (lf 14295802005) (lf 14295802005)) (lf 3260687)) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 792714906532446228) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 936857586492899398) (lf 14967070927) (lf 14967070927)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 105562444922904) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 123159530176596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 828753600028393480) (lf 58829979623499) (lf 58829979623499)) (lf 130307900137643)) (node (node (lf 1433745) (lf 1053944576715079738) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 8412670160794827784246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 5682272796012252938260) (lf 16040714443) (lf 16040714443)) (lf 2105581)) (node (node (lf 116558702747780) (lf 1116987273641295896) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 8634058123372137234508) (lf 16644513974) (lf 16644513974)) (node (lf 1843401) (lf 7305793443383040573466) (lf 1843401) (lf 1843401)) (lf 3277083)) (node (node (lf 2214846491) (lf 8412580074508629049372) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 792723702625468452) (lf 55531042086981) (lf 55531042086981)) (lf 123710025113761) (lf 3342673))) (node (node (node (lf 9740205143286557491204) (lf 954848891969896476) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 25841543503907) (lf 136354743648356) (lf 25841543503907) (lf 25841543503907)) (node (lf 8634058123378647646346) (lf 7453367386077380771848) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1067481769849749676)) (node (node (lf 5435957261) (lf 1117009263874179079) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 9150449853951027707962) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 7305631310497920057364) (lf 123709085556937) (lf 123709085556937)) (lf 2105593)) (node (node (lf 50031738724379) (lf 954873077803057176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9150621005030519259220) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 7674737335355692335136) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 999887088878043286) (lf 8634085118581622439964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377247941) (lf 134704134553680) (lf 125908377247941) (lf 125908377247941)) (lf 15369789603) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p30930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c7184f0f8e5e1d6641987589e1b0b7c785c11106393c2604c81fb1df93c1e17d83189e0b07d407a473f8472097206bc0d70e7e206c3fd85a88eff1dfc1464de78136379a781c06f00a6021a2b7c56f1bd1021603780849e031cfc06b4e0b80a6382a042c55f01093bfe08f84d501e93bf608f8ed189ae03d23a6c2fd06391d1e40d87468e7b019c06b80670e7a209c3a68ed102c53bee1cb820c9df3024c73d4ef78f721c8a39dc0d70f8e1cea72dc2ed1cb51f1e41a87c69deb026c17c80f488fb027423e473980ce035c39c88330e4601f400382609de7046c11247bd81ae1ce439e8833104e1c8c3de807b00121052240c09d09013bc603982fb01e93bbe21d84f89ddb07a40488eec8ef30d043bc4eed82520d0473d4eeb807602aa774c0e106393b9e39387809dcb040c2638ecc9dc312fc03383bf1dc13b8e0338ee1886a105a76fc103099a189c7664edd81ae1cf4393807c9db717a428647438e86035a76cc5c90b553b5e29f856882cb019c0ba81649dab0374769c0ef06313b4619e82729d9f1c9c3ed4ecd886e1c4e03387128e331c6420d4eab82ea3aaa765c73901ad098613082669d9317a4223850c9d8f019c01f80789d8b1c9c3c64ec382ea040417387789d83019c020843d00f53afe0ee80dd01de0e44732c39506391de60338e830ffa1de41328013000e3992741c0670e561d447414ebd80ce05d40b347a390361e8a75dc0dd01de0c72387c01901ae1c3c38647838ffa1e0a75cc0f30a193ade11d82dc8f871e9c3e14e799cf2035a75ac23b04b13ace39d80d68e2f0d9c06b871703093a7e02e8e9e9d63019c07c80a700f63abe393873285130d9c1444e5580e63952756c09305113aae033810103c208340b18e7f0ed93aa608d831c9d4f1f7c3d387369d230bec18e49f9812e04441658e90932b26540a2814913f126564ca814b127520ee17d827290731b6c414883b1071395617d8e54905720b441547418e82035a3f1c83b0fc53a9619283369d470c9419a4e57821e395a750c4d901e91dc608687709d3f08e412c477f81ae1c3c3bf477d90661df23bac8270ee93a763b68727904e1c9a749c06b1d253a6e03481649d3305d41064e7b80d239ea3cdc8450f353a5e08e85e904553a560288e209d2700f403c4731906a1cc26f4c6b30db637a44114e9180b20302747c8350efd3a1e0358e869cf31ce4419872e8ee3025c02780c08e37013c02881d88e331f0c06b871b0e851c2e3b887790e161c6439187c11cf13a3639e80d68e27035c39c873d0e161c4c39187bd1cf339e403e4e8b904e1ef2744c7790ffa1f02743c23704cd3a161df841c9d0701e40028162810701440414e81813a134c07a4e7d9cfa035a73fc8270e9939f639f8e1d02c539ee06b873d0e261d340b4478f8e321e3a73cc009082d395e04b81c51cad1d2641987489cd701a47354e7780d200fc08081751cb301e406b8e590e451d7e40d875e9cc339843b84e7583ce058a739c8330ee11d6e41a875a8f7320cc3dc4e7181ae1cf438987bd08291f2e06b87178eb61c3e41a873a8017061c3ad875f0e1e1c5c39d87cb01ae002c2304e6f8ebe206c3e54e6d8ed2083a0cec099033939ae0948e6981ae1cf4389874d02c9399e095816e8e9f1d3c40d87769ccb058c03c8e638e92398641987228e8b20d43a24e13813a384a72fc7190ef13976088831884c31de406b87190e81096e12d802104c1396e11b82648f170c3c06b878b1cb320cc39c4e5780ae030272ac23904e502260378088903f14fc0ad471f8e3e207a729c023006a09626fbc0551bed20de41b86da9ca3045404141a181320682122c243048a1b02727c0b5097539360bf81ac8f2720ec3c94e478db6173c72388389c97385401b4e498b961f8c723c83b1001385e19b87958db6385c3ca439b87361ea438ec71d10721b6a3f2c82d0fc91d5e09c86c08e431c843ab47ed908a1fb2722c37506ee0cbc1514e438ec6390641687949c7f092418082a29c7b0e143784e3b85fe0a8a287c59d0cf20ffc25845058a0a03842874e398dfe1b4a71bc01f0066102271ac23d04760de215fc23b057e0a82719c5550a9e04f2718c06f022e020a717c12f02a917961e485e49c5b027426d83c9090138ae09581549c530dfc1bc4e278e0638961c186f09c47038407882249c4301bc08a80849c3f1efc70ec81b0e9d386e07380ed006d386636d880b1c2f20b441e4e15847a08fc3604e1389ba1202708c06f023a114c0424e0f8b3212da706c11503ea0892705c1151c1301bc0414e07822a01bc22880848feb20cc3fa422d8256055a113c22d01ba089a702ca9706fe2bfa701c5df1c03135c2864dff874a0c722f6c4f90f7220cc3eb45e5813a136c23c45dd8bda179437845d38bba174c3784dfd83ee088c11287070baa1bc26fac09d078637d26fdc4d500ea11041e084289bf301bc26a8449085137de0378119089e02126fac49509a611e26f9c5a1070e1bc26f8c5a10de137be36b845f1bdb15c46f5c6db0fda37a642288369bcf0c041524de584820a826f1c6d708be19626f0c2b50db61e1c410883e9bbf1b5c22f85769bbb18cc6ea44fd89fa140c07a4ddb8276066a6ecc6cb0da1147e28e851f006d375e36886a506690da636c832707160da26eac24105fe09ea6e9c30d0569374627884f516c5) (ReplayFast.packedGroup 6 0x3ff604a80931fe93fee41c86d09ff323dc279848e9fef024404781af841206ba7fac5f50cb53fce28985769fe301ac3e08e8b1cbe3a3400782669fdf025c08780f49fdb007c12c4feb8b26162a7f4c05b01850e4e1b383929fcf017412e4fe58e621eea7f1c3bf086e3f8620b8fdf9dee01f2768c1f7023a3b427eec069106a387c0b44fdb8e921cba7ecc1ab014d0e36174839707193f5e362825c9fab0104081843d00f93f4e30086689fa30ba41cb87410f4a0e327e7c59b03b53f3677b807a9f97163c2cc819b003e030a7e4c04f0185074e09981d28b7316e47e3c5210b093f160fc813303313f0e33e84b88aff15fc6ed4f73814e3dcc1074fc183da0d040b14fbf8a42163c2d885849f7b03fc023848b01553dc63398f709f7706640ce813b0b0917767da8e57038a015c16882cf044e057c36385dc9f73047c18c4f218c123c827dbc62d0d813ed608d8e57038a015c16880c302be16743638fa89f67167c3784fb1822e3ebe229808a9f5b1f0c20a471781260bbc38b477f81260bbc1b3877e9cc339841334fab8bd214127d4c3ab07461bc27d3c4d508513e960ad859f03ad3d161688f449f47144c2b84e8984623b1c730826484d33a241344fa18896021a7cfc11f06393e7626187c49f370bf437b4f998bbe08aa7cbc39f0de13e563808f938b6a1be27c8c03b0876122c03d8eaf9d5e02a27c7c6750cdd3e3600f8e089cdb1d247364f8b8bf6185a7c4c367071d3c160388f049f0f03bc1114f8581e6141a7c1c56b03113e0638186f69eff16743784f7d86ce07a40c24f7b8c0219ba7bcc3bb08293dde03084089eeb083c0548f738e621daa7b8c5fb0cdd3a26744841a9edf122c0544f6d88a202227b5c43f00f93da670a825c9ecf0b5416986f09ecb1e6c41b4f3b9e761c8a7b1c3c108113d863e287430e461f0c03e8009082908fe33a823e9ebf1dec3e184189ebb013c7084f5b8f8a39b27acc5d70a193d5e71a82589eab068c0ae4f53804e09627a8c7fb0b593d3e7308e5a9e9b1c9c03e4f4b89c60f042144f498c4e3d1e1dd84169e8b12ac0624f438cee0b627a0c1e702523a6a16dc4e301e90b5e16d86ed05ad3cfe1fa8616847f096411f866e9e7b04c43604f3b8e92059279cc113094e031279bc3c108193cd633b82dc878f0f1c1e286c09e67016416a84af01893cc603c8e631ce93cbe38085b50de93cb63a48e9a9e570454794c0511c113bfe41e88050b953bbe08e85069ddb1f4c41e4eeb8a260f6c2974ee58eee3b8e70e81689dbf05d473a4ecb9cfe05a2761c26b1d12105a758c12902d11cf6039873c80170254005426180d60982742c0951dc939de1738ede8e1701b4385484583c239da144c0930511210e0828eee908313442d7483f85e63bb241ac4c91d0920ce0478eb0905b01d477f416583c20592413c1e11d8520862608ee29037023c775481580ba096203ec06700f901e6033807880ff019c03f407b80ce01ea040c0670101196636a86588cb71b5432d46578daa195a32ac6d50ca915d636b85748ae31b5c2b8418581220612132c06b04c902ae04780aa815f023c057428b81260a2a0c3c091030d06260488188883301b420c441780da105a053c08f014d118e04a8462882b01b420a441d80da107220dc06d083509a6035826884db01ac136426780d6099a135c06b04d505a6034816882cf01a40b3416380d2058a230c09508c1119604a84648153023c05440ad811e02b2405c4f309190a36049828c88cf025423345778dae15da2b9c6d70ae50db636c836c86d71b641b5408380e2020a403c82d10151c4641387108f8b20cc765470990661c223d8c8330f891ebe3d887ae8f431ec43d047998f621e623c4c7b10f111d9e3d88766900b201c40247f3900e1fca3f4c8070fd11f4e40387d28ecb201c3b24811904220523e8c8210fa12036410880c8e2b211438a47ff908a20423d3c7a70ffd1f7e3d387de8f6f1e9c3db47fb90361fea3b7c81b0edd1c3641a870c8f6b20d43da46db90861b6a41ec8410db5209641f86da904720f436d46b3904a1aca38ac8230d65006638a80188e231c4400c470d8e1a0062384c7090031396e0358e5a9ceb04a40348e749e47077c791483b80e620ea71fc09b1c7d38ee04d8e3a9c731b0c71c4e2f80ba38ba15fc09b057d380e08e8e0288f3027423c40c9812e0322062c0970189186636286189bbb01cc6ee427380e609ca23dc09d08f511fe04e847e84f701cc13d427780e609da13ac07304e909e603982788553026c15442a181360a82151c09b05450a9604d82a49bcb026c6f242a781360a9a214c075085105be038816e811701bc04540c3812e030a060c0970181031e04b80c68c2f1b1430b461f8d8a187a30dc6c50c351876362861c8a831b1c2a0408780de021a369c6c30da5376e04c8dda833702640cd4199813206620cfc099033d381e02a8e069bab01cc6ea4f278e021bc2792c6790de139460388e509ccf01c47334f238122049c0d281849e43181c01b4f1f894e14223c3c8210f0d3a4e0818e9283a701c40fa816e83a3074c37781d09e3b0ba40838397061d39460278e509e3719f42584f19809e04347044f1783ee176c1124f158a7a057a789c37f06ed3c4608e85088ffb3a0c3d2c7fd0f490ed637086ef075d0eb61da86e307591f363d387cc9c63)) (q (ReplayFast.packedGroup 6 0x234c11f885b211a232a42dc55d10b5219e81d85cc90b7216c43a88c9070a233407380d9005e00742b188c110ce16844638507081213bc1ed8dba90cf1b6404b809903b204fc840485b919a038c06c802b003a02640d1817f0aba232442d822502ae081c0a38ce8847f235c433870f10ea05fc11f88b090cf0274433423f813a025c00e809b0132356465c8287014a0ac446888c7047e35426d3c28708be369a359c6b3215f1fa429743f389720fcc25b50ad8b4212da852c6a31ff5223e36c871d1052376444750858d961b647fd4d0199f633bc0d38c9a99ef163c43b43f387e61432676c33719c31e6441886d099bf025c04d82dd05ae19ec8474c218646051419b485d86460cda387c385012e026442e445d99ea069c649445988b2117438741b183621b6a46bc36b06bd227e3ca8ea291030a1c1b64877813a02642d9858890bb166c10f81d686d70dac1c28877070a025c04c885d0b3e21ac0ec813f06460cdc3cc8e411102236436c882290bb025c015801d0132056c0ec859511420c8c44f885d11ae22ee0a483370fd61e6a44fc8bb113d23ee0a4879a913f3a9444f814910a922ee3cc88818dae1b6a43bc8bb10b60c9443b83370f321b6436d4877812e026409f814903b2167c464436b8aba0daa435c09d01321644852436b805600740aa885106d622ec42d887511920c9419b87970eca1fa44358531013a0264288851311963efc7f58d01119921ae43a80e301b202741008225035a05fc433cfbf1195214642881450296219a428c851029222021b5c36b005600740aa80e5005a09cc84280e301b222044358561044921ae433886b040e158447d436b86d621dc19383370f2e1fa42988513211a220a435ccf719c20d0467e436b86d622423cdc5130a610dae015801d02aa0394016827301b2382484280e3012e0264846836b0ac208943cd88a102fe30840ba8ce88f37337c64681a719c10dae193809910d60cdc0bf879119be33b43cd834106d5340604e8097040e14d46488d010912226a855c45f0cb542a629890a7866e1fae3cc87ea9f4b025c015801d01323e940e850a58a36162a851c7950669428601d8078a13f1c0c37c4f65900a173a1b6c6d91eca0db284ec383012e007404d802d1c4e426e7eb82de8f3b0a1c1b6865710221e7284cc54b0df1425e4088656a12b0b74849c0e501b20c727f1c4c71fc542462fc86c0a11f0074016825c8e3f405432b469d904a1c7c34e508d813a026483e508b8a1a12da844c3251c2d421e04e80990a42162a842c02b01c605ba65ec1ab034a32f2841c3050d394206289879f8f3e208a83fd0010a5d41f629085bb0b1941ee17f824104e941e676090779cc6058a83ac2fb20e141ce02d80c484931b74123c24704921b02838c23904e941be8088387018541b608f850aa0d7046c1d28314a0d3132c1df862b0839419e315841aa0cb11ec24085932035418e04a84c90f89418617981f11d19417e6fa85870a7617842b4505d8236416e0fb80f4a0b31354284505784760a8282ac5130ae5414e2fa8610a0a3121c2428c9e907320e46ec4fcd9f9a1052827c6710cea11e2826c5610455412e27186f4a09304740878ca4a08f130421a90459fbe106a1e6c549079a1bd43168428a08700ec24380a8a08315b4230503f80ba056a81ec5131bdd40ee402883ca07319d43355037824a04a464745d58baa0734114503582720682819c70d0e4939a60348e689dcf3b9c756503180c200da817c6030d8140b61728233055a0a2a815c4cf0c46105a3e7c4db0f9d40a62ac855f08110c7e168811101890c5e18f80df062d1eae72087aaa04f0ec40e486f0a04b0ca41b950238b4202fc0ed501f8e0a1bc20acc15f003e056215fc301057d4066089850a8f9f0f2421441b18ece06c2208c7cf0921101e20380230821404608980c4a0130f0c204500786461e6419a50018fd220f27fcc51b0a813fde2c980bf032607625e8c3ff0a8124a641288110cb50f1635d86190c2e01841e2840892470ffc30e490f8bf619a2483c21f076123de2c984710b0923762ca88dc91d31d9441e47cf8ffe1f3a46ec1930b0d221e2ff80368fdf144c3f7879f8fca14c232cd0070e02243c04a808f0cb21e743e88ff9200e1c0c4748701121e19643cf87651fee221c3cd88370122025436b86d90daa241c46e892308e2064c5e848cf82a615023eac5ff0bfa00da32cc6590faa16ec48347d58cb2169480046598faa241c46788290cb1233e36b871c8cb31f5448388f7200e1b5c37f89290dc61b746ec88cf20121b0480888dd0dfa0dcc34086631246405432c50118122024c1b686a50da14026048809306420ca480848f78dae024404a851120111f5680f89230a42401c380890f0e0623a43708095011e16142c3847111ee13cc24787d50fa21d9c4128ff70db24062810c51b0b09407e80386d50e02243c38188e90dc2024404a8093107a20dc3b287ff1fee196c44386af06da237480ec193203714842c34659812a024c32c421d86fe1bc210bc21d042e03d280cc8dd0326221a80bc14b036140564088824a0270a5c335501186da2372807c6db0d3e1b42806c837064a1e6c1b65007a00e241c805c5bb0df140266f58576a00f1b5c04880951bd615d4802c5a50df1400e14b8372a003024404a86d71bd615d27ffc23b0545) (ReplayFast.packedGroup 6 0x6c8968409092a244c07680db1a2e14342f48d2b1f7e3f3c434856d19dd44b6894842b225944be2f490b4a25b03b406d85590a1944a60379129225a10dc639512d886644a2895c7a70b5944a603a8dbf00de01d488551278d7e155a892c23704c13a1e1768e86a23303b406d9118a24707b43bc5121988e447e1bf8198a23b1a1c37b511b8052006c36386c5081944662528508a22f03ac06d8318983b32242448c1ca22b064c889c32906e930be21b8dbe922730bc489855921a94446014801b081a19e4204510f9aea10d46b8510d9af610d46be4ed78a7e4352489ced710da193c489510b887e31c2884c6a5066d441e414879310b934961a08dc8985f30bc03a8d251a47348c03a806f087e30a2692c075185e3494882c5d721e5438603a8cf119fe07448708ca0985f10dc6174fcf81da03a406d80250342066c1c08f1f1f9d43c60d390f0a1c3069c4274c2f80de438461750f98a1a30b2870c5b500de43cc8708c2c9daf01bc2e384f521f23b5c8798c2ca2071efc7458e1d1d1a003474d4ed78b8e43e427a842b01da036c03a806f1dae14346424ed7a1f210ac07680db0a1a3b5a880c5f90c312466323864d12313b5e03784f5085621b476b90ff885e320287ec38506c543ee1798778a1f343e427a842b086e10f443680ed01b601d476b850d1b9543e621b84f5085603b406d80750a1a348a87bc0e901b608aa87ac4311b7543ce21590b4a1e300ec05487331a9b1c9c03c4cbb997635340d48cc2997706ac0d28cbaa1df01d40388d2d02e633fa5e8c5190b3a2f42876c4710cd10b3e1678314a1d719f405f84baa1d30efc2304e6b83ce39aa873c8290f260cd2872cdb718e1438e03a806f086631c2870c07500de10cc6144fe1802e001c7f050dd80ea01c40378433187d432e020807b07ca1ed4392486da1ba432c2b1886d10c134ae038806f1a5536de21a843b1b6d437e39187b908293f967f280a8a1bb158c86e46d386ae1b4a86ed0cb112a10cc21f806f00ea009400d855d02b622740a48c28a1b719ec378486d89ea21b2695cce31a563094038806f21b305c461d4d2b80e2338c0378c4e99c734ac0ba817719c534ae67d81731a553b96772826ca1af310c0b88c2ca1ab009400d815aa1a719cc23d50d182e634ea867c0e901b608ac1c28224a0470e1c81150cd824a39a2673c17502ee339a401ce411005432e2b18895219643342ae885300ea009400d889d02b6052421b8d22a19b225403a807300de00a400d8c8518c610bc3138c810aba22a485c840ca197158c85a50c98b420892863c0eb01b60c72862c37d0765430e2ca86f0a1831fac75250bf80e601c485ec32906a942ee33d861ea17301d403990b78bf218e285ac0ed01b6143284dc6e9213542ce39487bf086a1054004807a8ccf19943338634871b078c1c650b19cc6059a840c2e704c11c2e385826684971aec35f824aa0130ca47bdc37f06e93c3e07f81eb035215b47b78f0f1bd13db617a82669e9b13e47a687da93ef013c4fb4f3f80aa3db2776ce1b08513ac627184289cc318043384e2581e203841154e0f893a37c61e184789bd3049c0d481869b530bac07e8e8c9b4f09141394d83870237c26acc56d031135460f38eb08e8301a40f787409a83148c1e886c099ef16042f24cc785da09b265ac05f0a7e103a658c1ed02d127de0868086927304b40d0492b89be19841e8847a842f085c2f74917904a204432a47f190221fc2480c7ff0f21235e1be902491a7234c49c814913ed234e0a2814b132521fe0a2814910fd23460398275005a03d2466c37d0de1232e28c86c0918f1c1c71248c180a2022245cc6a30d4a42a22f7c59b0bdd22c629085850f9e155a296c6ad0a5a184215fc5fb1ee20afc334488f8bf2185a440c6190c2e018480448778bf60a44335484d814a1c3e41287d109251906776880a8a231a0c2fb865488b30e1c33e80bf05b90fce1f583fd006d0db602d80c8856b027404d8f7a8507317c6c984311b2908fe6c68d970ca636720c1c5f90303108c31c40a39c820cd2046c08d11210286730807c811b02342b0808d0e1e08fc44788d7117222240508599014621dc48640a391721c3c444832702fe028c440892c8147027404b809b1ee219d44908e0f0cde13fc30088f30c8224aa050c097013223e40528cf706da2432046c23f064e223c46b809d01360dac45c851110d6243415a88f9011a369c496408d911e0dac46b823f064e144415a88f910d6243445c884d013a025c046801d013600b404c8f711242097c1288d51198e361c6c181810306028c0508281050611621b6c17f19710ad607380d9013a025c2ce82b5125a19d41f942b591720a1c2ce886b121a1b1c36c882506da1e1c381817f11120e1437883af0cf20c14490825105691446447836b117208fc19386d911ae24044608511104a2044463892d050e1c0c37b86810cae17c42fa89210cf2245c07380d911623cfc28648b1813a025c04d84b511620fd427a88f291931b342fb8de8918f027404d86750cde17c43008de90d9a24aa288c09d013214442898feb1219230607380d90a16235c447836b1172245c47c8901013a00bc00e809b09e622c44968f711242103c1ef8dba91630a1c6d446d38e0a1b4a43ac875196a12146584875890e12246a0485b85da1f1211fc88f11ae))) (q (q (ReplayFast.packedGroup 6 0x215c3bc88a3a1c631ca3bcc06f00e2215c61d88a30ea61de462781e121e6171c2eb891318e9228e215912f00de215c18d80711876049462781e11d35226607680db1e3d215e21b8064909f0784254c1251d350b3e0f78e9a80cb0b3c03a84a900ca10ac07680db087e3b6c6df44a988560c6c1678065225e12a22ecc2b3014d12a625485d902e6176403a8073087e367c6da8dc905ce040c89145d980ea01c42ec484b8b3e213a424c30d07391de6215912e89d710f442b42c985920c52254c3a5218d0bb60e586f080cb0b3c18d807500ca35c41768d6b09d6445c16884a901b6006c061807517b210ac07688651132166c28388a309de35fa254d11705a201d45ec8865095212b46bd843b1afd13ae03a8cc301f201c469680731ad204fc8778d7903da43ea176c31b00ea01c40328d2d024a01cc6b4813f059e43bc74987230e923f046bc406580ca0bb427545d9887e350a275c2cf063605dc03a807300e221246cf8d431b6a04942ec42ed90920bb403282cf063601d403980711b3e350c09290c7072a349475542ed80ca0b3c18d8177020203a406d807500e601c4012801b034606ac0d288491b3e350c66e8d6303c203040cc82ab06ca13ac4fc82bb1b1636b4763823105da3b9a275c07100ea350c0398d9f09d61de46e44849887e0b3a2eccf3b1d2513ae03a82e705e636ca0e0c0e901b6009400d81c1223e0302274c5b30a19019603281e100e201d40f291051a89019621580ed01b61434167831b02ee040401e80651a9a1db218ac01b1ea50b4e1d3831480cb171c167831b02ee040407580e901b601d4012820f0426068c0d5839500ca32ec0cc82d306fe33641cb831519990b4e07481a3004a01d418d82cf00ca32ec0cd858f035610ac1699119087a336a169c075176a0b162f386f080cb06940d180e901b6009400d80c30b32129c24c8065058a3efc0cd42c580ea10ac5e78ce480cb036c0d1801b018206940bb8101007a03a403a807300e2019401282c505a60dfc0cc8d611aa6356c6af8d571a520ef4763812518f21c92167c07500de0c6c21580eb01b601c45d48c71187e04944248c5302e2078474d8e7f0eda13a42758c850bc2176407d8107183231b46728c2d074e0b3a2ecc5e10b8e01bc03a8071187e07840b88ba9041e34840d58ce5183113ae2e3806f00ea01c461f81e1024a05c474d8e7f0eda1d4c3d38ba901d2036c012801b0212083c69081a30356069460c8c47018603040cd8fcb0cfa15ac37885d9190e130c2d444e980de01d40388c3f063631c44248c5303c204940b88e9b1cfe1db421590b5190a042427a820f034606ac60c810900de01d40388c3f03c204940b88e9b1c3a01cc63080db00ca006c06082ab09d231a415d84f509d631b442582e71e0113a6084806f00ea01c461f81e1024a05c474d8e7f0eda1d2c747807318c203a4012809305da08dc7348ead09d20d941078199034a311a42dc1ab10b531e604982370e19216e07d80a8909301d40378071187e0494215885b109242d46424849a1ee01bc03a8071187e31e40f6807318c20e9463682e70682212408584eb1cf620fc0478c47036e306242dc07500de17a40388c3f0bb6321c0f7885b024a212410f8362909301cc03a806f18c201c461f80e901b6009478b8223044a321c1d285e903de31b463c8c8505ce042c1a084c3107e39ec6238849217a066269ec0430352053a42dc06f00ea32142ed8c87098617ac2f1807318c22ea421580eb01d2036c03280290036009c2b38cff2222102437884830742088c0d181cb07020e1c60c82a1011e010c07f80a918d2216c3974d2380963c3a690c06f00ea01c461f81e1024a01cc6308d21041e1db473f8fc118f1348603a806f0356306407480db00ea01bc012801b0346069489080c08a731aec2a0431b885603b406d85390a1a0c6a68dc59d109f14642a0431b8636213c67f4d1380ea01bc685cc5118aa10b46294cff80ea01bc613cc2b18fa10e4642491380de01d463884cd225514e6427891300ea01bc6138539185133962f38c2d0de1309e2ac8c26985b03b406d84ab0a11309e18d884f00de43542178c26985710cc87f4c2380e201bc2178c3c909f10f44274c1f8682209a434c2b30155213e21b831b00ea213c42bc43f1b95213e21580ed01b6143403a831b086e01c469e85e91af605d442945398b4a14e240fc5a90f4e1d4a29cc07500e2155c29c90d48637006c21580290636102429b89130b4a01d403885568637009400d881f063520d6038806f03ca07bc619431b92260c6c427885710d210dc0f785c7099a01cc0378065185a308c24a8627185620d47a887be90d301c40378437183d215e427831b085610dc42b4865a18e0e9e1d38f9690af01bc07680db21f1213e219831b80ea0c6c76b8d22863721a4489842b21e63b5c2f0807500de446c88c85e70de217a407480db00e200a4012801b1852339467f8175063641bc2048ca10ace438443290fd109e0664052837f10ad33c61c0819a863701bc03a8c2900e233940ba810103de171c2d280e9090612542538d2119420254264803b21e233c418d8fbb03463dd218dc06f00ea30a4080807119ca01cc68580eb01b601941b2837d06fe0c6c68d8d1306823f42878c175020243c27e7c799067521a6434912d21a921a6894842b0052) (ReplayFast.packedGroup 6 0x401e80386daa1ff137c07a50fd86fa444a87cc0a5107a1f4c24850f7829622e2879c05901853f7618282d8917322e47ee49018d6214ca32dc9010cb543c61268334a1df14a40cb8586a1d7134c23d50e78f2e1e643f486db0d5214ca6f2cde50a65438e8008534a1c30f2426d847aa1bb05f42ba50d58d02245a869c32321cd245e36a85f5122d4346269850ca19f3a9419b8323157d431e0a88036a17b120426984baa16b081c5ec493b841224ea859c6490c962d5a467c59d0802233a84dc3831e89422637f86f891df006c47748e180362382840c0f102dd41be17c82a8a0cf00c401982a901e6120280ec0ef01e24072830c119010d413e019802302b5411e28080f4a0771b648444cdb906e24a43f68cdaa03f0f0c30b501d855200d4240500d87ea223a7fbc1f90266066a7eec6d1105238ee3c987e31c753f6635885309f9704742864fc9a00214ca7ddc4f517b13e5e0b785569ea7052c7a94f918a4a1b027bac6bb02d604f27b9c16b1edf149409e4f6d80c209727a9c20910ba1eac1ce4f51804609727a6c1f307653d16361901e9e7703bc1154f1f847618721fbc3f709753c768838dd89e1f100c783c2570c393b9e72083369dc707cc07a4ed7880612ea49bc149029624da494c6d512513a4e17c831c9cdf052c737487b803621ea737c5350fd60cea71fc209035936ce36a8db29c7714c46f2c6b1066d372636c900c9b6717d449441b1829606c26d6c20917b136a60828f4c9b1703ec7b9471783d21c5a3bfc1e90efd070608381c09af31b9484d4d71820a42ca6b5c08f1b5135a603590609ac704148234d6183de3f721c9c2ef0725126e33b849a9a7b049c69e4869808a21a215fc6ed057d35660f58d5891971b1c4654d5f899e419a6adc0ff1edd17560fb85d49aaf010c7ec4d5387023fda6a6c0ff1f210a261778288908307c44204833807620ca63dc59118f531361218c4c8ef312fc3bc4bcf83f62f3a42dc04310b535162d090ea90ef19dc43b4d43822e3c1a696c11320dd34ae2ca901c9a53044c7a2481b81f2206a692c37d06e9243e339890e8aff07ec2bf4d218cc638fa689c6ff0ded336617f8de48943197c25082c719b233940624cff88fa11ec28d83c30a8133960108023054603cc23d4cdd8c561c2a66dc6ad0aed336606f80e1054600d423d4ccd89ca331e18080f499871b7c37a4cbb8dbe1be22f7c21f0bdd31ee0c9885698f3152431a4c75847209ca636c8250fa2123a3c2c7851c821e2419a86ab0db531a6194834c98c70bec13c47bd8f7a000c0088fcc98c300c41bd8373048a0e04290819a989b0d1413b4c45847209da621c4791ee1310635e8638987b17ec33986189877413c3354c3982ea43ea61bc1030e1530d6731807a98670eec20c4c31855a3c72616c4df06021994349470b9fc21c2a615c237198d308e2dd901a98331c0437c4c0b80ba05725d0c3df20a5249e32589269733192c322864f17312d562fc8634969f190c52749f9822e0c724d5ca4d124f193c53f49198c7e192c3248b5491332d4c3218b4e90ff114c4fb4871821a3f2242bc51b0b0d20d630280368ef30ef424284608bb3090471d4567935609444dd449b852e0b621b7c2fb04e90c6e1dd84c11f7a1ccc18ace8b08290b4e11288c7044501963158f6c8037019421b801a846316840ed401b80de126c038801b00ca43cc2198c42838306ac2ec401b80ca10dc42b85d70bd201c4037849b00ca0c6c2158ba11866311441a8871058a006c1b782311815006e266807100de036c00d889920de070461e8483093230c41dd8c41024e06942b684611cde061a118c07100de126c42b8ba100ca21c416285e90bae311441a8c330bc2171c18d842b01d2009402180fb035610bc61e823105560e1c1bf8fd91ee621fc0cc872f0a6e159c618875920be37a42b68c40846301bc24d807100e630dc0328627099a2e843bc80eb01b60c5461a823105a630e2438c42b2232308a42bc49b10ae01c403790dd188521b62ce85408937215c24d831b00ca01bc438817110da24642f489f89233126c67f48fd836e030a436c13f085603b407480db10da15a428c85410b3e167411285071a2521c624d806510e210ac03790b5185521c6327856110e1179e289852e893730b4215877900ca0c6c07680db00e601bc61d885302e623f42ae849b0bce313462a8627124e24641ff85590a0d179e215807300de44bc63186271151126e0b9842b024a01bc31085e718d2446424d8c89098e0efc039806f18c6107463d87bf03da0d0477145e781da036c03785e718323182634c42b223605cc47e853b0de203b406d806f0ab2433c630c50d18a923f6014801b081a42e447e45e78bce17ac62a48fd80e601bc47e862718c644bc62648fd829223f2624c56110d930ee18d817110a508c61189080985b10cc0324c19875243da24dc0ed0052006c24d90d3081530361d3836297b340ec2e84bcf8b02066a5dac6b70aad0b162f082c4922707844894ba984b218721b7c091011e024c07580e900de00940138ba9181a30441b782a1070e06625d4c091012a036c037801b038241bc24c8c4893f310bc6284913820e39a2451c39d0ba220143d64779863604fc3bc8d2b00de01942158071114630ec21a912f21a1228e0378779063605cc09f8d2b085644bc451477980de)) (q (ReplayFast.packedGroup 6 0x145e07686d70702444c812817d04fa17648d7818316f914560768a5488b7082c1ce43e19e3e0a640d18ac9167e0f84807871d107a1b6c40087d30fd21e6445e8b4915da2e44484890b15662d841ed84ef20fe14d45ec85cb091a145428b814d03ca116c2d788bf0ff122f636d8799107a1fcc3f481a3117a144c1b28531226e050c0a683db07ae2b5447888ed15462d5c6f78ddf0b4e06143ae88bf8e22093c88848bd8a261b6c3cc8b6915b60c8c89b88c907aa2d9c2fc916f22210f8656b83e11eae20a46ec8aeb159620f41ed87e9214a14ba1f0cad70a261b5c1b28f57226e20f436d883910520f841ed83d70fd21fcc3cc88bf117a2b4c54385311bbe37bc0a185a7030a1d746eb8eeb849e1c4256bceeb16be2b5c8c2c6d510713bae36b88390c9e2b1a59fcb87230a2e1c7754ac981da475c5648b3f15562d6c277848f96e2472c41e8b5b1702117c3e9848f013e2b8c19186db0f322f641009111234a0ac409f8cdb02fa0742564d1cb1072193c56451d7a3962dd441c8adc9dd720f43f4883915b22b347758ae4a39337ac82a4f1f85324724076917f201e0e04889902502fa20f43f9880523aa3c7c2d2905516c245345a44f1f8df21bf436f83011e3d47565b191c11712377c5cb51d383aa076408780c4a30b2d8c5a68b9707b646128bfd00f07022dc45c08b5b08be444c8bf9024a3a3144c6ef4f1f9e3e0a8c8e7c021006a10228e4c299070240948e488310f323d5c41486d10d3e1a8c352907f239e0cd27abc7e30e3a1b5c35486d51eae14ba8e7c3d5049a187c30d86df1a421bda5c3c6d70daa2e1a8e4c381233240942ec80ed23921b7c37c86f70aaa348427283010c721a4a8e6c5510d81472619483c52122191a8d7c45f19b542463629090a29720c43cc83350d561a947fd464794c6191c5234f5796be0f6c5a3429985322ea62dd8d2a853319e47ab83f50b422ea48e390bd012e0a6430b838122953d5e2d091af1846471c1c091c30cf23d5c30c51c587de18728d7c6790b42422c0c991c723920fbc8e283810d7a17fc8d78372a38b064c8e383810cf2471430c51cb8dae1b545b74ae18d961b2457051c98326471c33c86170c3e17fc12c4ed78b4219e405d8ed6a38f168433c80230176100c85e51c59d6a09641978372a3871af41ba51c19712144c5ba508b812e027406c80e72115218600d8860a37f46a41b951afa35e46aa8dec09906e9393e08e8e4e85333c7c075829923552ea601a80230bfa2ea2387c1db013e1c3a8ddc4dd09be45828dcc4f3225146c62fb86830cad46be07582a29cbb0e041ba48ef86e60ecc17c8e5c81db46bc477840507f20fc41c0851922d203b48d58099236d03b607688e123623e028dbc37506ee026c8d451b58b4a427a8d9c09901360dda8d8c0eb21721a4a8d7c39511de10141f883ff0702167c8d6851922d246ac06d80e920e608ac29f81daa35b0364071822b1f4946ae1c091a9006e063c1ba5185a30a2e228d4c32f066200da8d3c099012e0762477d19f11dd442611581d6a18f0e043819157036a4672477c59f0a3215040a9813f0ab615741c086c5234a1aac19086c106ea026488488ef218d46761bb809b23394206716847d2102155a8d2c337234a390434f8822a34b0cdc676900f0f29468e0ea81d9021e08aa807c6d70daa2e42594c6d70daa2ca2575c6d70daa2baa418c831201d42f685e84b8a3430be4151519f8b7631ea8cec7031c8a0ddc8cdc3010ded4666194915106a9465e36f86f6a32b0ca437e919386e63484360518d8d7e1bf41b983012319464636a8ae515b2463e41b87ed1bbd463635f86f906e61b7c78f518b8d7e0d3a8c4c4f31dfd45a63629168a30b2d8c8c28b4ca30f086c1d95185904a117c3e884f10919420e84183b2a18f167c35d85ff0bfa431c2a04eed8bfe17e4776518382fa377a8c0d0f10c3545fe0be827d19b5403633c900ca2fb1b1433c8d82a2f7385412c517982fa15da8bbc17d222545d613e9024a26f1b5c89b51738e3a1ea41ce517184121d8c0d9516f849a186a57cc6c90d962be25bec64316f945b6126916b8bf2186a8b4c32f0bfe1b028b3c2b3067542ce8598b9aa2cb081c4335163878611fa8b0c6ff0de92d46324864f16a13b9e773869f0d5633b28afc6e10df1457610485cc8ec71d8c3b38e410db61aac19b514584a245128adc251141d4566559911715d9455e1af83b0a2ab1814360515384a228528a8c5d906e5453e20084baa29b13bc2e5492986ee09f44945109904639042a0813f22123fea8a5c6bd06e5452619488caa28b208c720880706724514308514780be102a773cffb10461a947734179841605e28a2c3d5027e15028a1c5910a364506030805d0a8144fe36183290d813c7e78f82a2a15f0ca41bd480fa15e203a504c2511411393e2d08e4ea27b05242984f1f8bfe3c7a89dc061081944e63648ffaa26f144c83f5135829222e2899c17d06ed44c601882a2a25f043c060512d8d6a18d2853d0a70a691c5619488d706ae17641a646cd86461b3438a512b8d5e1952443c61f0c32100c443512984162f62891c24d0c3144862c186c0a23f2bcc88b8ab6a237052449a50d3a1a6376288cc0590191445e128911186460cd2883c3df107a208c6d987d3100e12441588ba09f9f3f3c36d51058d0218d235bc6b70de1) (ReplayFast.packedGroup 6 0x403c41187e511f625ea0bcc0a31752403c1c082510fde2cac566871d23321d544cf8161029205e23f7cba9172217d480783810e06427c7c085a50d021fbc411882515ae245c273869b100e1e1c5b08457056e2a843084acd8f2a4562564d11715b52b063d8872e922b192448a48efa13e170c38186f7070246740c5818f0132235c85f8329233224446908551054603d4360802104361b9c0ad88ef03b52ae62d286810df924565d491cb01460e045558b8116e2094448a8703213e1bdc2d286811046209448b87ef100e1e1c22b845f09ce1a6c8298b5b056e2a861ea85a1013e12ca48ac25107022c8c41188251c821e1c8888aa115c51c568c380f481471c5405188bf81da29ca38ac0a3117e2ad41288ab90e2a2bc41918915170e428a48ac38112292ae65d480a3117e2cb455a8381170e094441290070f0e2bc4550d1751ba52a6e36a8a9a953b0ca48a88c68941f1b540a18916917f028c36188bf141e1b5441185631c82192c88b8acc846302ec1184a9b88be441a54ac4f317b1264e56a899295270524543c8231c2e1f947ec495982923f3a0a1c457061a1b6c3c482b7013e374c412880d20a6194c1ea8a950285116e186845a91e31c743d48848903b0f5430847118702468c0778e4481471b0c07683810dfe22fc478919d213e05f40c98d130b4a1a042b1855d01462cf438884f50fdf1c74723881d0402420a388c98516862b3c5648b3a8147192c0518959153a2a6c0a487ef20a9028e12887110dae20f441187f30ae61ac4051471193022b2c5a38b3906461b54388495d919e0fb48d448f18ac61b0c45f80ed15262b0454388f115722a844ae86d5166923c61868ae109ea2c9c36b88f0964f266c5c686d522512b865a189850dae2b561059172950f157456a864b150d2ac636b86d515612a1e54d8a9d12b22b245434ad584a20c343258ad50dae1b545a34ad590461c7472087a922220e74105896295830e040c98e5d15aa0dda549c5630d8622fc0768ba915262c9c4bb8ac3064622ec5704a9396522a4c12888231c820cd4191864b15812cfe10588a2967b1b5c36a8b8c952b139c2594a939526192c54a4ad5865e2b5259ac4f522512be641285f5212d2bb637f8d1315d7139437c44fb89f6411a572c7f10ca90b6e03a82da95c31574590448d88be123256ec14902992b6608a808a95af1b5470c8ba095ab344c18082a295a70c0c6d34ac9864622ea553c149214d2a2630b806104b129de36a883c94b303c4283499d8bf231e24b2c6810b4a4582488c3011f0124268028dee91e3050c3408d128d4b148c20f83d28d3b0c3451c45cb89ba11f2298c5230d81050e186869c81db03b41c0814311e21c148be8531032634ac1ba859503260e0435f83310b16137423d802302b6474a298c14311e214c407683811222467484f856302fa169448486a50dae20dc38e87ed100241542e584ef16791a965a38b6f133a13bc0a486a492131b5441b871d0fda1ffc4008909229a2922492c3db09de39242f3491181da050c478870522fa14c41c0919d213e158c0be85a512221b5c36a8b5e922320dc38e87ed1002295c48885ca922b064c8ce491189ea415459a490b80b60762484c45f1bbe15d435685a50caa1a048b048f182861b1445f88c386b238e245ec3f30c2d20ae19090f08a63050c07683810d8a1bfc8be88bf117a46740be8193170e208c41e87e50fe629dc461832314be14c441548bd828629dc5d488bc91db0ff430d48bd8dfe45f436a883d0fe61b6c3cc86c5117e03b41c088ed06460cd412688bd14b229a489b91d107aa05f48e1861a917b1b5441b87ff107a1fcc36d87990e3a1ea45538b59163e2dac186845f0a222dcc84485f90b4a437445e48ed95ba2b6457285131bde23162d2908891872b748c8851315c922fe37f83810652466481286f91a2634848e648bd864644441ce8337049a080409f86190dd60752185c30b060e3c02415ce1702922662388c1491c2d14c62898ddf0a6205244c646a58b9638ec40045af8a421b0228ac4dd08f5050e5d4814287c31b5438e42998bf2145a0a1c29907c2050c538448f8c6a0f5e1818272829b0c8c70b4143891e144c807883d0fd244dc29881490286053454285150b5e257c807883d0fe6144c1ea86a5104639040d1836512d223243888ddf07ae37bc04885a50b4e06143ae882b1976223a415c925117d1c465b385f923011a9619083231cba460c56d45158a2603b480788231c8220f43f981a306ca2d8c48a8911156e47541eb8def02fa07ac72e818506420cd4775875c891f03b48bf8b7515562d6c279848e87c30f8428a423384661c443c08eac8a2b14543528a6f0daa429441e87e9107214c40a489648d4b0e04812827d10621e6453786d5106e3fec3ff86a10d461a9432b907f066a1a041ea824d0dee1b7c30f47098476468228ac0ed14b90f8614c83e10a2a144c36b842b070216bc41e8823107244dc3f487f31c8220ac1ea85310286053438488bd02fa470c72e8321230122f62898ddf0da2375c8b68af88e130f541c0860d15121c240be91c322de375a384c8c3118a3fcc1de83e50f661c241278dd68b5f1b5c1c086c5222605f441e91370fe60f5482a85a5231a465228bc4230c69145607685150a2e299422f86d7106e1ffc7fd86a115c219542fc84232209)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc24d486981fa21a22eac10f0ba9355e07d8d5696e7163c5b948dd8b2a23725c6c67b1719232636a88c89fb31b5c2b74ebf85ee3afa630c32f18c139f60348e7c9fa30e148134fcd889a417a7e1c1e31fa112d60349102896712d437584b29eaf10ec020807a9e7b1ddc3948079000e099a79dc1751ae210d470e8165002a00147e64f39812239aa78fc71d10461ea4720916707393bae189831101e93ab602880869d4f1a4437b4e4982963a92722c11d1d4138ee7268e1b9c863a9270cc6f70602050c1bb8139033537be17e905c9bd70df41d84dd780aa02225afc099012e2d7a6adc097013a12e2695c7cf1f4e12c2671c16b06a132ee264856d21d131e65548f9091df026404b80d901c623ba612c10d01892f8e2fe83f10c2d16e62ca85b89743187c30c85fd08112e563ad87249727144c29945b9922a162c2dc81fb01e92e362ff82550c312e1e06f8f3a970307cc0d04b7d83b6075c096903e96f30cb40d04b738b62406a5b8cce3189e43646124b6f87fe12ea5b5c3f10a3a15025b4c519119d2d9e37181da96bf03640719108964f02745934b5986c60d325a9caa90b5d23760c888dc968f0be417e866a94b3037452c4ac38bf618645618b3d80c2185a59dc0471ab52a2635e823d15112cd687e835e966307e4099816e965300c47f64b27878600da590c3cf08f10f4e35f86bd07a52bde270842895e3443c6274aef8b2a14a40c88aef0a2a162a577c595122a161c23d81911c352b860c6858695af37445294ad595521b02567c03d00f52b36219910a9593150c70a4ac38bf619bc75a861895530cac5544abb80b63ce255cc5470d812ad62908914956313642834aa9865a00da551c4d70a0d2a76181827492bb25748d14a8b8a4a0cb436049a7817e42b24d2c333078d1ef603687bc92cf017c0ad495f825e3cf24aec1f703a9247e2d08fc2922b16542c248ef845607423bfc2370efd23762948586917f05b42ab4029870e0a5c014819306ed00a62fd8677052e19ac33784df0052407c23c4029805217ec33b82970cde02743358387017e1684787845908de0b7c17e8255063a036c08d8037031e075a418c59b1e4d00a633b86c511ba23bc14b85fb0cee19bc33584df10620e1c04e8479005222fa477c6c50cee168471348dd8b2a389a45fc68d01ea062c1bb4831870e02cc18982dc903b064c2c548078ab2028a1e9c3d323511fc62fa86548eab117c86a8f2e8e233e5405146a18f8e1f62326c38103160dd20a1d19b06e503b63f88dde8147050c32680ed0d422e4c36a80a3172a20e445f8aee8d431a8432680ed0286467c59e80a3173622fc41c8af68d431c4419486a10daa028c1c08703213e16944af91568e231a840a183810d8e2452350c381103a050c076864d100e2ea48d683290642167c36a871d0db620e470b87a90f322b0c5458ae712ce04fc19a820b0e223fec1ce817d0d421a8c3aa481d828622fc07681430d8e2ea4403864d0702146436083750be205f436a871d0f5220a440e88391586259c1058ffb22960e743518a8b0eab1b541568754903b3764573480781da193405181430b3e1b1c48f89210702201c38186f10a3223bc551867f12ba1502403c0ed0c9a028c0a186d51662269c2ad912909ea2d4a326c64d153a201c5d48329064220c43cc833504a22ac44d24807953a028c55d864d0286167c35f881d201e201a40eca9d01462aec12881430b3e1934194832f0d7e03b41c0819311ba162c8ce85bf103a054c1ae825f17c6201a551c329218d172e2e59080953b192454e4a9f8caa1fc42ba4a9d8286193419086bf153a028c0a1855b0c962a8a54ec59f0bea1b548a24a9b841629de36d87af073a1a6c5ec481d8b3e15040ec849d19fd19360a1859f103a467c3268b8714ee2ad2546c6d5231d19360a18a9b103a2a34326855b153d2a6e40e80a3156e2a3636a81430b3e29de28c8806906b1b043018834941f0fb42a049a590722a324afc20110cd2076324881c922b146447748bf8d8e22fa40ec38102861b1c28c88ef1039201e1288807104520760a189150dae167c05183810a321b1c411880704a22a5c4af820b23261bf42d28866900f201c720833b066a04fc357881d0a81245605187ef14e123be8c98f80917f0e048cc85190a96465245cc09f09211fbe1c0819306e9195e291902e8287050c45f87ef028603b41c08657233a05f40c98b3d117224544778656922b427c2d28ffb0d96472457348b981da050c53046578fde03b40a1891507022ea432b88b90292269232bcb3d106e1ffc4c991132332409454e817d069209f47fd86a10d461b2432b87550d022e2c37e85550c75264e41c8a1c922b2aa45bc86d516420c344c947ef8286028c0768b7b01da028c5cd86d5107a1fa45d48b8f11f6269a3c3cea709f1050e3248ba902862e1c0518b892382028c5cb83810bea208c720911f222640940be827d0eab29dc41b87f30ffe15cc55c8656828719240a141798d7a18d20a1c9151752028c80781431566208c3f288fb12bd050e0518ba9201e24540bc87ef0eaa208c3f2814311f626a20a1cba9201e20943c388231c82144c1c08a9b04a2374c13e90251592168441e87f3141e050c34085711543169437e47ef922a05e428980a31752403c1c0919d213e05f42d28deb0ae51d560bc80a31752) (ReplayFast.packedGroup 6 0x80444588e711361b5c44988850569226e43986491209224e44986d708be0ad643986490c86247448d9173056a0c3445b489390e6192447a488b96e6222c450889b245a117c455488b96e6228436b922d10de22ac100888b22e6224a445c697104a385c408912a910b209470b917310221abc34b865490df219c10f886f110a21cc42885650c9e218c0a2887c910b48b400e802b10ce087c0aa88730d9e025c04d802d0132221459a83a1074a337c12c8c571a1a341464b82b31115221600e802b10ce087c0aa8b73013a345c04d8d0f013233bc6328d1506ce236446a845f11bd21be433821f16e60804439864910de221448281450dae1d8c70b8e4d064233f446d486781c603641158c6516e6038c06c822b0402398443388a49cc31b5c36c88d890cf46d443348bb864a22ea473c8730c92239a45bc8730c9222da5b9c0e301b2398404c8b73044939862ca90869be7025c04d8f3495cb117c57285709a93027404b83f50965341e15882af1a0d33f61be91bc856b19dc15a4cf58cfa37ca675c09d01363982275c43709d521ce43988ae88bb11746754cbf997e35240d48cf499f3097416b4873a47e490404c809b215e224436c832510e633a609f8e1690e7215444980e301b2025c04c8ce910e641340e84ce981c6036404d8099034608140a2822319d233e41b38cfca48338e41ac923f8da631941b5523d8db208248b9508b8e6638a674590be98b319e484583f51ab5304e19491bc9823026c04c83291c51303e6088c59181e0ab46094c59855e0ac462c523b849a401a91ccc75220148de649860f193d48d604d8099215d43560d3820e98cb026c04c8c649e27026c04c8f1298cb0df41bb4c579156435414388909823304462b82b318c947d630091f48b1b14842c648878cf2221a7d3c7cf1f4e12da919c03500660cca491c6790c2d18f62fc863c8a7316741ff85391245453e05b837f0cfa0b7c1708293023e453c01b4715870e1c52918c37f24620a4c8df5231806e065c8db522f8bf600cc14b833120263dc471484df032e11e2916c09b013a3dc2783c67b080a3c1a24dc29706fe126c915c2df2453044406152278bfe0954491522586e21b02911c6d51ff548862dd86f4a43f068c7f24d798d721ba4016809b003a025c8de8d7901194876082810317e93bde77b841aa2b7456c539521b832643f238aceeb0e29486677b90bea42f126408984d30a11485614b88d6a427005c13352119dee01fa2f6c4c10bda42fa907c49d081d48362538fe89fcb03fc85f84871fc9482e0f684a8a413046c1704f57820a3d5a903ca0102962dd25bfc14913f52dee5bd863f16fd4816321864916ed480e21192018d8a1b0c8d24a9f88be2a7a8ffc5570ab63ac28fed09f1bde3e028fdc1f7213d3f761b8857f23250e6630086870cd50da61c58369073209f47ee4fb38d8e0e1c7d9463da2b218f28fcc3cf0afa12026e6c65108be11fc6e651f7852638a28fac6870c6947ce33d8e52a3e31a1c7c051ef8dae208a8f6c67b0c3147ae08a8224933b26748b04c7998f200da6f7c4e51bdd47a62e286f8a3cf07ec1ba51e58d0e18da8f1c5211641478636282ed095e19ec83942118b9208428efc06702060b9478051dd8a8e369a013c035005a009c0108381237d476e11c8fe6a3b30c3c76351d18dd61bbc16e4c25809e3092808c059202144868908378a35f19dc14b837706e61af409c8bcf0cdd32e68e891af1971475e33c861e826304b40988586a3ab167c2a051d381360c0472251d1835632e28e6c2f304d53b0e31382f31d8533762678cdc8e9b0e943a651cb81f201f2575caeb0d25470e18082a899b71b5466d4cc18046021a65cccc1034a32e28d7c1a91a9546968cf8a7f0c7e2a0a8cfc6490c8629ea8cdcb2902a946661228274a32b00ec053519192be05528c7ce151fcd463609481868d131a2414d866aa307091c150518189ba16046f8517f8ad613746f84ec58ad6066a187cec5061d45f601d807aa2df066400f916ea217018401b83f1221545be019840a934b00d401989a48f17024c17282ad0f153ebe08c8faea2db014c12e825922cf19ec30b43d387a60dca8acc24105fe09ca748c1171d21455e8d181f503a94546028815aa29b3fc420b82618022005c130514587a2162c2c3861b22530f0c28a50818ce642027f5c4711fd509e61818278a23f1644611510b80c2097a301c603084a18e21e8c6bb0b0e162c1e88514a213137423c47f78b52061c3ad87f69e8b19d47a2510788ee1612882c061164d406624c9018a20716ec55a48c5918a219a878c6d9216930de1738c36a1bb0a7414780a2a1b307cc0cc42ed839a0bb276ec0671db9435604d809705ae222a5cac03d024e06940808187172a01ea863c1ef095142fe26383bf0829429e0998bcea14707bc0b4509788a604642eb8aa2a107044c26984990186008c23c50818bf619aa723c4f31c8d215e2c88856a0bf40142e65055820601f2829c6012025390e72181aca08f199423d4e9d8202083474e807aa067167c71e502f8a4216ec2ab5027a06601f280fc07500e601c431c86bd06a9400e1bf9002a02719dc8094fed8c662a720e0c043038135c62608d70872707a41c9484f82e2213a6f5c7031bd5247e05f891e903b165440e45ef8e0e17ba787c67d1e1d248e33c89228937)) (q (ReplayFast.packedGroup 6 0x327464d83670e9a0ab239ec43f020a130c76e42ad992e324c64c82d7055a281a144c74b0ea63a3c3e1873d045e08e41208c93192e0a2415582ad20d6326239ec2751fda188465084cd241d153e6488c9d03ee329c0f98c8f01de3b341398167067a32a473a84d105ee1d4439e87a50206153a766cc91193a07cc64782430482325c1bd8367128503a6604817501d13afe18c8c9882cf03bc13a8fed194209cc19e862103ba037475f8c09086e3b3465384cd1a4e32340b3841a9d9b07f40fb8c8d01d2324275fce091e7e014c8b5923712a137563fd87be83ff37540ff8c909bab03bc5d68175191a326c6ea8c951bff0d248ee4dd591ea05d4646854d194204040ee8067193a0bdc0fc8c8f01223a343ba8e8b1baa484c20e4dd58c561df20ffc1f503fe323247ac4cf09a23284422c549194d1df62a68ca08a9f3afc64c41ff82ea324464d80dd01de1a5c6ff8c9881d321140748ca91812040464e81dd01e203bc0338bad03fe0cf472a8c93007e09e4139915900f21884319822f192e1c8c393824519420bbc857877d1fc613346518ca723f207ec32888f5191d07fe604810103ba07fc649803f1d7a01e20ffc0e9195230240808c9d0a9e328421b81ff0102329c39181fb0e923b7c647484581d232a46048c9d03ba03bc64c82e90ffa0cf41c847fd981232741cb82e9020231d4649803f23b20aac1568c97048237746ea82a3194218843328fe3194503a69228c09020203a464781fb249a329c26887fd067a395464988451d0745640498c968ffb327408081dd1d061e9475f439182020e5c3fe83908a9f03bc319907083ff04040ee80dd01de10dc26687bd05d20bbc64c8c9705720c62074d24d03ba302404880e91942188c2678ecc81d308040b0817d03fe2eb42a78129249a03bc604873d098a132c6528ca31e620f240ee80ef01d20ad46048bad18ea0cf483c8c9f00c237ec5938aa90c623e4239ec12901220774077873ca49b0bdc64e4f31992600fc7988ed9867a09ca748c1051db9199e15a8c9d0a2b0ba417b8c991952047c26c8ef083c7045c17d827503c638220b3c7bf1c3a059a0f1cc8d009a32440f180230072014c02a9237193a3ebc64f8ca508720134648810900d2045c045844b194213041dd8e910f761efc74587b50ff642bc1f28c9709062404333851508fe329c2b58ed8a49712fc1de8462a4933ebc6524df9889233046fc52478d2a3292922c6971931490e3bd87c31865382e2248ca49a671a6c652404d822a3ebc0458e0b194a112c6498ca1009a34ca772c42b087a10a41e08c9e98770d9c0c4426d83da01a41a0800f1d1a39ec3ba801304d9003e006800f1dc91c66310842b0846328403687188b630b8c17d8c95193a08dc1a0826d0e9e3542274cca901e6037c26284cf09a2132c6528ca1194e328c21284230b6218042748c3a8b63108c71685b11c01078e0f18c9ca48341346524ebd9cc63af291fc17502de3232907c437083547fe2238ca4a36b18c4360519d8026099a8b9c06f022e03d2895c4350bae3292892c36503460662864c1e305d21f12857c09305de3a32843cc9b06923252818c3c720613a4620b902b0c42189c6548c95153a00847044e659cca084a730c42d193e0154215808891cf1a6464c41d3848208e416b8ca5098201b41558e6119220424748838305be1b7c37581db0482325c0498243045e00c464e83730762074c17781991d66239c6474e91848208e474882d6809b0eec6a484c1082a01343e1872d1a923a646048e61209b1a6c64c4e99820a01f2730cc9b1ab60bf408a8dfe9ab71a546544d49886a10b46048d339c0e327a0e9c1e303da07a46488c8d191e0d240e94d278692326a68fcc751925345e222888a9a2b024c892410b82160bd421a8cdc9a03125464f48d98b0238b2050c62501422362677cc8d0aaa329a050c003001e0282657c133195d337e34c8ca899732cc4657cc8f03d23272655c62b0776133c20e4c5785962aea5f2c3870166076a48dc6d512352dce28c91fe966b32e46804b0b8a8a1b022a7c54f04892b865f48be509162eba51dc1011d3128261bf8372937326e415882ad195d26e665582af1a6526c6554834e923b1654570491b8dae1b6458544b18b4212c2482d0511a3d24064808d2709123292480c48b090a328a47ac36705191cfe362873e91cf3a3c14448e58d860d8c5d848e380ae057246dc05b0d8a1b1c46d48df80be057246dc3c3241d236617a8738916f1b0c1b18bc0916b252c0a5892e91670d8c1a748ab8d860d8c5d348a79cd212d4452c01508292286544825a9137226c450820b040e26c2450ca3b040a26e244dc94f128a0824497489782720662449c1191d5922465048a3c911701540434885822e022a43ec14b1202385a439c2091c9921be1be919c90b313cc2e848518296385a27fc67910b10ad615a887309fe0074015815b012e02640e888511dcd13fe439864f10d613fc773886f028a156c431486f8ab621f2433c1451dcd21662ce83ff1ab513fe15a8097013207447d2813f0702398470b832511210ad615a88730c92193c45388970cf2038c06c8d4907ea13fc8648d5a856b219c5b9820110e6038c06c886f0446166c15a813f234e0e041c38e610c9e2164478885f11c605242b288e490b3216445981490aca22d215ac86f16e6) (ReplayFast.packedGroup 6 0xe4e121854b194e1344657806b0266323c048906b19550cfe19f8c9c8687152c653433fa0f232540358133191e024409a906b024600c40f488411abe41a43af833f097a138c27284df0e8632846538ca30f9a15b46ac83bf06ce3754233433fa0d21d7c4208d5f0266323c83c8c95026e04d40188bad067e18847db8ca11fda07a48358123006608dc1b38d151d0e062426387730ad6328c74784810ca20a3219fd0690ebe21046af8133191e07a483c8c95026e04d40918033006247e491b833f1946484c8ee8e13192e15ac61d433f806621046af8133191e07a483c8c95026a04dc8fc90690f461d7c0918031175a1dfc8ee8c9706ce0e4c360818906860cfc2f88fd88eff01ac5d686510d82198c3bf52379082357c0998c8f20f232540198135026e47e4834875f024600c45d68ca7246e328c6ac83671fdb325c7f691dca46f323c909848108f6164c2c3521380d61944332877f8efe325a8fccbad23f2329c2648ca31f833f0436051f9975a15546509213098e328a834c8411abe04cc64781e920f232540358091026e04d483580331e0247e46539069098215546505069806604d409b88410266323c0f4809120d641e464a806b1abe3c0425e877700622eb48348ca1098e328c90986211d0e325c33291dca4271a4c8ffc6610d8141a65d69068a3f32eb426184cd194241a67db91ff1d61357e012802b014203dc0ff80f509b23292420c133191e41e464a8025005602846548d5f01ee07fc07a8ca509aa135c2698ca1194e328c2b688409bab19448ee8c96908341a46ea88409abf32a40998c8f03d241e464a806b012241ac8fc8cab9d1a3a2c2a68ca11956357c64f842b1bae10dc60451f9826a04cc26884cf194e38cc65051dd85523dec15150799a4e41e28eccbad206e32a42678621012210dc65c8712a29b32948248119192230240ba84370101428e0188274a0d7428c64e832d20d62eb417b82ef1952325c3318f90a1471fec1719079806209ca835d06b249a32a2730c4351cc23022835c2e3006241ac1548c9705de3272835c02b05c600943fd8033003e00c45d691a90a4a09d481bc62f0d8117667bd85d906f53fb633186c09f83137c33090649f6307c464e4ebd898a133c2658ca51942328c04e882c872332440f0833d01b23264050807702ea048464e8515072120860f6817510423af47c1c1ff1ebf10fc03d482183da01a40ff80030012001401f816319261d4c73f90750f8618844108ca10c6632a47a4c4c505ee3a32761c4f9090633042f24ea189c6028417e82b522e533062b585a8986b0bf475044b5993209ae34b8ca884d312d420a40e99cbe30aa050c0e9014209a421f8ca4814309a465280a10986329c13587398a923282050c0a101d330241358ca108963b0a050ccc1192209a465281ff01d2325405080910006003464781f9191a32740ba8c351f8102861348ca503fe02840748c9503ba30e439c4cc184d232940ff80a101d232540ee804d03e630246478c9d01220bcc39c41ff820a04240ff40a18c4209ac65080a11812112c1358ca101e203746608428814318841358ca103ba03c47a480a108521f3c1e08ca3193e02540208edc9e9303a43fdcc3919290286310826b194203a464a81dd0886327c050804119523b740498095192e30b4651426b81d232541358c8d193a0bcc0ee81f9191e02441348ca503ea324408481fd194e01ac2608f010ff63cc62e485ac9d9b10b47bc4ec9885611447a48c9e84d732741348ca504d63244260810901d23254179862704d909ae1348ca5098203a464a804d03e630246478c9d020a20fa134c26b193209a47d88c0884d709a4604804d192203a464a81dd05ce041c764842b0892113c6508c9f0c4e0eec8a68f5f04d53b261348c091d870374045454f9c3a0592144cedb192109a60748c950512153c0808c9103ea323464e8269194203c406e8ec884d30d0431384371d86005c134454f851203a464a81dd0a9e32843138437229a30e61798c9c8a9f03a464a854f194e0a240ee8c391946025464e8d690eea3b342a68c8c9d9b0bcc1a08265002639ea6ffcd69193930e62238c3881430bd40504c39879203a464a854f01e203bc5d687cf0c4230e464f8041087a01f43918e731d0e325c6ff8e2d20ca14840ca8e75848e0aa26ffc6010cca18da61cc0f101ba1d32144c0f101ba033c2a78ca70992328c144842b087a327c3a6c4950a110a2647a8ca9019e153c65384cd19420a2439184c919460f2403e80390082111c64f8495205229622a7c0e9192a07740fe81f7191a153c64e426b81aa03a464a8627099a09ac65381fd18710a26739875901aa03a464a82890c423a1c133826b192e08bc009874d18733234503c34119391d360ee80f101de07e40fe8c8f194e132465183c90cca0aa424083651f050a2606780e9192a077464e8289194e07f40fb8c8d0a9f30e464842898992328c22387ce8487041c08181ff99220134604416782063b1a074c0e901de2eb46ff8c9a81d303a43a6816719520374010808708a6491a074c1671952323460481ff01d2153a0b3cc8d01de090c1398167067a1d3460481751922326c0f981f7191e40dc6538c9d0512428a3a6c1e319320ab67d78d32848703740108e09048603a464642438472090464b824301ba32440f98c8f06f6))) (q (q (ReplayFast.packedGroup 6 0x3c6508137191e04e409d8025097a133c26684c71952329c651858123fe1202012c137191e0194646906b0246009401580a10b62329c074816919520a3427280f503c632948248f090232324464c8c0902ea244a0f1c27b03c6324213dc00f194235240b48ca90b62329c0268c0900ca3234835806901d21d0c14687731ec1078e074816919520a342d88ca70e86078c64a800f19420194646806920d6007c0f08f3b1d1a3024745846682d303a42d88ca700ca32340f18c950e8641ac007827b194103a60f18c95001e32840328c8d20d603a417f827b195103a607981e3192a003c6508065191a048c06581ff0486329464c84e905fa0be40b48ca9192e1d4431580e885ff078c64a8065191a41ac0918301193a325c0f683411df109ee31584b483c70e4c648804d181209ec3108065191a01a40f182fb1932090c83582ff192e024c64e81ed1d1a3a2c007920f19410e4e0f1827b05fe325c049906b05f632641218065191a01a464e81ed1d1a39fc091801f02ca302438c808884f7078c17d8c99048601946468c9d03da0bfc64b80930725078e2d88ca7026e323c09d813900ca3234835812300622eb43a181e3195240dc146827b067a39ec3b9c1ed1939078e3b9800f1942019464681230062078c60484352146188420d87bf1c3a09cc19e8cb11939078e032803103c6239a3bfc5c709f11dce2d88ca70e8601946468025005602846528ed109ae324407a81e1023230240ba85b1194e04dc647800f19420194646906b024639a43de80950862328c64f85811be91d0e012802b014203dc0ff80f509ae32922d8c065001e169409b8c8f0276155a25ac26d19390a3609b8c8f006600c40498095192e0a3465144679d9202221b7c66523850cfe3158260851b137c33282a9032e1202130cff104c2107209bc137067e32a40328c8d0122003c650906b004a00ac05082fd1abe0a3407a91730236047c6048c91194a05d42608e6a851b0cfc6548065191a079c048800f194201a483584bd09be13643a18ca3194a1f0c1df8e61082904de64c8c9d026e090c1468c9500ca323441f800f1942019464680250056028425e84c101ea329408c90491812307c648413784860cfc654828d192a019464681e7001e32848358123006603cc1808c9d192e0d041b38137096a0624263856b19461a34240433fa48a0cfc0078ca1051a32543158065191a0be42d88c96867f003c650828d192a18ac0328c8d06de281c19f436f80ca32341468c95140e003c3b98ca0867f003c6508065191a048c012802b014203dc0ff80f5194a135c2698ca71ac2328a146c03108ce0a34121836f19310a360be8467051a00c419f84b4851b003c65080650062133c6548303051a09ea3b9c4cf096b0194646809103ce048c8358e7a88cf05f40078ca100ca3234012802b014212d41818d5f08ce12f426080f5194a41248a6811f023232443918c9918121d2476f8175067a1ff2233c065001e05f425a83031abe32340f3809100d241ac7808e1d08ce354225ac1790c6a1aec09e427789aa3292007c277192a01946468a07001d09de13b800f067a00c4319883b09691d3e31988f5195113a60328c8d0056028408f8c9d1de20d0464a4277801e0cf40328c8d09d200c413b44e9940e3252007c065191a41ac091800f097a138426d84d5194e328c65281ef012a07fc73d400f803e1dcc0078ca509d2418460444e989d232640078ca500661dcc292842900ca32340918549194e07bc0b48e1d0e9e05d464890491db51d3e121862100ca32348358bad1e7a32548da8633027232a464784d11e7113a60078ca500661dcc2148025005602843a7811f105a30d477a84e8801f21140ff80330ee610a4310852500ca32348358123175a07bc2618e7b0122003c6478c95027246d23b9c77f1c3a1ca42258c090f9632543b98c99088621067ea8c9e8ee700c4050874f05f61dca3e5c44b18121dfc70e87290ea2397c215906b0f461f2c64c80cf0e9d1f2e215906b000f001c03e47a3a0aa001e00382648eff0194646877f03de21123bfc065191a048c0b4474f80ca3234034906b024600cc3bf82fb05f2325464e8c9703da024c7658e8d03fe329422384290c4232c43a78c2a8eff0194646906b0246009401580a101ea20b48b980f7023632946048c9102ea07840b18e7d1c3a000c3948f5e8ee73af4654863304e9119e0188ed8872741ac09180311cf60cfe19e8276851b0cb47b741378eba1dd411b806b86820992032d06b024600cc5d68133026a04dc6478091067e32bc0328ca905fa0c041818c99193a325c64a824306ce01ac1468ca10aaa329c7e08ca31ab213243e5428d867e01946548303192a0a341808c97046e41ac3138266851b0cfc0328ca9060632540358133191e32741808c9706ce08dc17e8c99048632bc079809120d6048c01987730eea3a3c3ad8e8d051a0624263865108cd01963bf8773067e0e4c64c82fb192a0be464b82370f46019465047a3826604d43408e330df91dfe0998c8f067e0e4c64c8c9d05f2325c1b382fb192a08dc65780f320d6048c0198e8f0eb60a340c486510ca6119e2b5848119450e4e09b813500622eb41c98c9508ce32848da816b04ed119e1c98c950486119c6048c9b0266323c09a813720d600c41a491d904ed119e19f80df1f19) (ReplayFast.packedGroup 6 0x1df40748723193201c464a82e70c4e152c0378ca681d3003c050816f193201c464a833d06860b9c0268c09000e133403a81e5192241246a481e30f4600247d6877a80eb001c07b823680e3003c0508d2702dd01be26687b9000e03dc0268c0900ce106c20e84350022412438c87c4800f3274037800701d23282037c071192e026c0858ca5000e328403a806f0142090c07a830119bd090e03780071942042c65284e319bd01c60858ca500e2001c650806f05923254173804d1812090c03380931a2a3a34310872704c2327c1e082671d62337a133c04d1812042c652872704c2327c003844319410986020843b1d31042e0388007194201d403782c9192a0b9c0268c090486019c05084d505b60ad407a8301192e024c0858e8d1a2a1c9c3108fd51bf6327a085c00719423274074c1ed03e233ba038c071191a12f40038ca100ea01bc0268c09014223d4654810b194e130c2648ca51946111c74080e90511042e003873880e31df4003c07101a6001a038c04d181201bc12182c9192a0b9c3138266800f042c0388261098e13346518007194d098603782c9192a0b9c12182378c4e0982003c007194a135c0268c0901423a0411b842b086244ac6808506846f01bc1648c9505ce0134604824319ba32a41808627192e3a1c3bd8e730f861c8c20c800920a9042e03782c9192a01346048c8d0216188421b8c9d068247343bb8e731c3a1c8c658800520a9042e03782c9192a0b9c121810b1952133c19f410b991a001c652806f05923254173804d1812136431384370cb230dc7428e771946329c01285df185a325c7438e730e463f5464f844d092a141a003c41300de0b2464a82e7009a302412180a10216001c21a84c1195208dc64b809b060203d40388c8d0ee6211c1324237846e3272132c0671ec108de1648c95046e024c260804d181210d403782e70486019c7b084c1009a302421a806f0592325417382ad04ca1dec739872320aa00247d642ad83da0ab2164c2c906060b6e654869700dd0b2603980a1059232947408ca305ea0b6c65042f58592329403980a109aa0bd216dc2c9194a01cc05082db194e135c17ac2b501e90b6e1648ca500e601bc0268c0901420ad407a84d91952188c1758fb11d090b260378305209901be0378c98855b0cf465c8c8c851b456472a82de84ef12d464841e3886a3a620e9d23f192101be0268c09056a01bc310828d192a16c483a81d3192600fc13b8ca10c4610dc654807d09be1c8c0f18ca284ef0bec0268c0909d209da146c06f056a02843128627195232840ffc2fd05b501be03788a900de01346048073192a01d465080710592323400780a1193a407c17981ed04ce43ec260923f193632941468c9080df01bc654804d01420bd40ff8c950c760ab477a8c9705fe024c7438c9d0eea152447a8d69194d07fe17a806f056a028477884bd084e32840bc81ff194a134c26b86671946329c0268c09012a10dc7d882c90e2507fe0268c09086e0ad40078bad03fe105c64982392062327c24b80410f861cb474c42f5856a013460480a105ea32542d882fb20ea324c0e98417194220b42748ca4882f01346048437007e12f482242f580de32a40268c0901420bd41568ef5192e0bfc7438e730e46105c65084cf04cd105e0268c091dca0134604807d0082327c1e0844308510ab617a82b5009a302405080f3097a074c1338ca1105a491a133c4370e15074e02682fe80df0ad40268c090142019417e8ca501ea07fc25e84e309be13946508ca3194e3b8404a8e8b0d1e3f8c01f8c9320ea37fc64a404d80de18843c682ad009a3262037c78d04ce32840e98c950c4e1ef465482b500de02840268c990d36329426c8df701ea327c180842f192e490c743404d84ce32843de8ca9056a0134648806f0142019417e8743194a03d465181ff098210cc27283bf194e105c2e48e8b0fb613e482887c180aa38220e9c26719421ef465482b500de02841818a9d0f1a03d426c8ca503a61a6c75f478d822e046492042678f7a32a47508c9904ce046469942678f7a32a47508c9909c60ad40268c9100de028407a82e306060c0464a8c97193a08dc3e0862104ce1dd43c68c3119261a6c7058f028f831ef46548ea1193234cc08c8df88f7b1a54924438d871a06623a1c4df05fa45ca24bc4c1085a3d1a003cca1192a0b9c03681ff097a1a6465484df09ca328c6538095077e3984738800f014207940f78c91191a013460490bf0f821f0c72f872d092e001a38cc1e5192113a627484e31ab513a627480a111a116c605084e91de10e361b2838c89d3318c08d8c91023e329425acc9b067a0d2464688211939125e19e816e88cf17ec30e4393812a328a1c8c16f068e2ae217fcc09059304046488243193207fc65280a119360a361d28e9684f719dc17041e38f7242fa0b4c437205504de0f2906281d70ad4050882d2489033e0128ca7099a32842648ca3192230240ba84470a0a125464f843d128d019608f8c34804b32446048175004a019464c8c9d00ea32842638ca3019e03540398c95193603ac06d84bd175a0d047448c9306320b2416688650ba6125c2854025856a028401282fd1df901960398064804b32446048c9901d212f405080f5004a32541c88c0901d205d43fe40e98606019664a8025983e3272007cbad0066)) (q (ReplayFast.packedGroup 6 0x150247bc4d51e21207e40f84a891eb19a433784e3198d23b61be91b691cf043c7f448d1821e23f2454c05d1c95228e07d90d491330abc8ca488d80b60f0c24e840a8e9b134c3a6486d807e3a62432c3010cca3ffa2d5c5ab0fea1da2423d0e51b7d211642282070416278a422c93b12f113a6289883d226e1fcc274857090830824451483f904e028a416c5bb2111209e33e8d8290432d5485b91010ffb0c0c63a47fb8b323c9a10ec67d04391f3636290da8a6b052c29a47cb829606b23dec5930cf211b41f784b88f471364286434d869a05ba3c7c5b908ea03d43c6c5bd123919c63438fd30ce219dc66c45b18a7e16c22a7c54f137232b23becb2918151dee08d822a8eef1a1c689415b80be14fc71b815a8eeb359c69b817518bd1dce6c683671b2103b622f80ed0ca91d8633a8d828cb3196484f44678ce6119a3a7c5bb213d1ce6381837d075d1cae2dd852111ed1c662608f3a8e270784107470b82ee2e52351c1450292276234fc68f0de9199e1fa91d68cb31c0c1d883af1bde1bda31dc199033e07ec2c245b79902121c63f45b590ea34fa2d8c05f209e10322a7c09f137234c41598d388a8f037c7c34515806200d48e788870819031e08780c68a0712ec2c98481096513f6269847889d3121477f44b78992410225ac1e30982437a230c05d00b2076220cc0d901c608a220bc2872361104e096819a872704b40f9819a871b043c02b80c2868719bc16f833f89be383a17fc2ff0c7e191452642ff949e192c53d400d9732003217ac67521d90b9e029808885b71f5430d42c98cee0a5c1bf82de855b43f446b813320f60d52144c40110d909ce2fc88ec828f051c797421799e20dca0a3c6c90c9e09cc5348649042e051c13bc5b71831085e85c8902828f1a3c348864f056a16d40a384fd1491051e38082170ab21a8c34f855f13022ce44f381470f3d09ce5c2855f168909b6019802302a909ae55b84f3154901ce04e8073060643fa133c09d09ba416a132cd3b1a3205cc639426383e647aa122c1fb0341090e1948b78846f2a7433541d38e0e0e1448341638c0e14c2090c1f30449042e08f8e0081d719ec30e40e9987a451206dc677052e19ba06ac0370c120a7c067c4711f1d028606d8e4f023a441425b40758dae4722037c67d134d01ae26181f10f8901361c283b2804b01447d04009898603fc243856d030e1d843af87cd0e6a118400480a880271b845b3400f82123e72006c9191131001e02d8b26800b1274839400380061fec0028c910006035400380d9009a30240508c9d05d2145464c8ca5096a0032002c003000e046c64c82e91939000e003800300263284002806b20910016001804d01d2001c090800f194632440098ca100de323406f8c090216325400287230e9239cc012850301d6033c65440258f9e18848ce8164801f01bc646804d0996132400740059922042c64a806f191a0134604817501d2001c09080250006004c65080f700f201d40028c9f1bf618842a78f3c8217009400380df1a3e01bc646804d181205d40748c99000e03dc763872b0f1e042c64b8c311939042e0748c99004a000c0098ca11bba09aa074c003000e047c0748ca4804b000c19e8025192a03a40378c8d000e01346048ca52092047c64888271931009619e80d300de323400380f7009a30240128c9301d24124648817521623b1a074c013194201ae2618844804b001c06f8013194208e43a78274802701bc6468007009a130426784cd194a4124007cca9004a329a006c04d18123954649803f000e01bc646811b192205d408f8ca503da03dc0339159192e42bc3938f828007001c07b804d1812019c0378c8d193a07b40068e8d0eea39fc0018c95068201ac0098cb08007000c0268c09001e00fc6498239000e037c139400f800601bc6468c9d03da01346048067000e03dc00687c50e46003c0508e59247e324411b904880eb01346048041000e03dc0268c09001e028413080792092074a006c00300de323464e800d192a0d04446400d9d06000e0378c8d193a07b400380f701b60134604800f067a01d464a80e9012602540068c97194609040858c9f220a324c0019049192205d40b14003801a000c19e806f191a08dc3918749196108de0268c09000e03dc7b5416382c6398c763410b81d20034001833d00de32340f6800701ee0134604810b1932047c08d8ca5192210ec0ba907700f5042e0748091191e003419e806f191a07b4003804d1812003c050869b209232440ba839702c63aac3a881a30f4a0e32074c33d00de32340f6800701ee013460480670f8a3a3439187691cfe08dc074810b1082326211bc06f191a07b400380f7009a3024033800f01423294824811f1922326476f83971f86323c8928a3a821701bc64681ed009a302400380f701b603640078bad19360d140858c93007e10fc76e410b847240c2074c007009a302408d827680eb01bc6468c9d03da001c07b804d181243ec0268c09000e01bc64681751922098c1a98c9d03da03dc00780a1107e09b41aa8c8f0c421afc19481990342086c2ca80750a9222c42b1836280eb01346048007209201bc07b8ca10aae10d41328581072501c615c831680df01bc5d68071192a151c122883b210e01c6003806f0236324408f8ca50a9a152c6508ca70982079461c807480df) (q (ReplayFast.packedGroup 6 0x242a4f0c6c106e2460a4efc37d236619624eec64b169905e635e86bf0c722b4c0bc49d98cd219bc180918293a741ec634499d8d0e26724e7c3f51245273687383370d561ac47e449c78bfe08e430c4927890e206a22ec92708b927164e281a9034e340a4e2c003034a33124e1c8710ee2166478d49af96a242ca4d5c0991dc5249e65f81ab034a32da453c9ab124e294a3f5c40d081219e488046318c620b9a134c53502961faa008c8a7002209a210bc581042d264636082438afa137459042178486085c0d046538ca628ea4bfc51f0a8121d62988c788a5314a429380368b6b21d42da8991196518c60298e0901be41c422882390c6218bc8b646318c62014c70480df12fe41c24c8c48b1a8d18c60298e0901be41c422882390c6245b24bfc23916aa09724bbca15061a290a4b9c5f70d062b924b7cc0b11be18724b6c4ad1fd125ae06d84df2025258e02c825c92c314fc0ac49378cee182414a866a86f7052c7e74217842e0dea49ac4df208d24ce04d8ccc91d30374078850c91071b1c7bf487b9a0e000a439c6f71bde1be203cc03d020205dc03c479188621e4242fc09305ca3a323c8cf79008248422d9c8e91c7d16b605f867d2179080e26f8df0835f16cc60c40ab81560e1c0d789bf183e06bc4ff80ab10be0dfc1018b0f110605144d14203835e02ac1bf8a33015606bc4ff8a7110be05fc1048c1f070e27fc055837f07061b8c8f4819d044e2c6a055c85f06fe157405582030b5a1e444a582091342250c3c8c6d70f222a4c5134791828a21ca2d6c37f070e157410189af125e22ec4da420393fe0e1c4db855d13fe2974055885f13fe0dfc0a586e310f62532055c9ff183e0e1c1bf885f055629a42ae8a2b015627d449b8c2a815705fc0558203028a2642101cb7f132102ae0bf85130296268472482030f221e5c3f687650fd23fcc2b990170a6613242448047015616b43fa872e90bf06bc60f89ff070e0dfc1c186ef0dda217c57e8b2513ba2cbc0bf855d163e158c724814b0a261e443cb87ed0eca1fa47f990170a66115c04f83d509722c5242fc85f13fe0e0c51c485f870606bc499893516460aac702838710be156c58c84f521e225ea49ac9330aba0e0c51b485f90be2792499c38707061b5c80088fb12661e6a498c19f033a3fdc09d803301e210a42ab48e183f60672439ce1b10e5220e5c48ea50f2e1d947268205129d21ee5148ea510f31e4c431485f8aba2762417c3c1170a10a23b3c36319f506be0d78ee68d671a1c7e946a3955200dc30488ca835f20bc09f89ff070e0dfc1c186ef035e1d9c35185190a82156c5b5840510be238435989c3028a258242fc879028a217a359c5191552232c84887d5186a067407881fb085222fa351c383035e1acc1c386a312e51ace1c189ff070e06bc0a589db0a261d9c49883250db21bb443d824d0c3e440430c83d513c217c436486b290f724c4430c6d9113d1d9e0d78387070619244bb814513bd06be3b3814b10c2156c43d8861126227fc2ad8767029606bc0bf8a5c90f7307c52f4767870e21842ad87671369218e400820b20bd1d9e1c38149125d0c162fc80ea835f1b6491e889f0db63724182824d0ece09f416b809f035d21861c3886110c6192432789ea90c7218c4b5886112621b6489c820b070e21ec49886d9105e04fc3678c1f13fe1bbc2b485190a822dac5e8840512c617e449a88cb11062aa44e34963a37227c249ac6ef0a3215042028b6b070e21ec1c18c1f044e27fc1bf86e90bf20d8c6eb88cb16e22de42a5854d1a9635dc2b68d73013a3f3456a8af11389218e1c3893510c325ac49886d9105e04fc0a581450c92218436c84f51b59218643086ef10c626144bf896316d614642a084051552424489c898692d7307c4a78c1f070e051432789e892630dfc1c389310ab6193c4e7814512d924c61bf83871262052c4d7493186fe289a417c38306fe0e1c842896b183e1b8c4b789d312623764105882f100a417a4b7c38306fe0e1c842896b183e1b8c0a2896f1bb220bc402900522b925ae4e6814512d530de3a4884e935719244d54c358d7a3dd24d0c17f0296268245ecb8d117926c607289b0986303e485041ad82fe051470d81ac985743043cd49358c9e24d260fc6e31f251f2e0a587630f952dfe75282051c85265e4cb814516fd265e4cb814b12792c6e1b18d4a815703ec0554b1596360f6c58a4b2d8d7a0d3a4ffc6e32015268670d87ca9267052c49942f385e60bbc6c64845908a2cb44ff82051341275e49a89d7041627a23f5c7eb067130265d688b0857f17ec376861911020afa5d6c54b1f8a406a5ccc5210b76488488f891d1f8a155c458868721c12e5635c86bf1ce92e162e1904a96f304e40cf48a383be228a338c6010ce120fe3b0883e855b0cb4156470b83be1c2a5b3c37f235d2d161c2918695df024c8ef4a7b83ee3e62483c031120d293e26390e891ef111c47b4a3b890a492a436c43f10d91e8e08f87a2941f130476641478b8e051a3a1c09d0e85281e0fa8e9693c7167450749b98c024792344c6050d11269e07c917c92f300ec8e5493b89a6406248ec59120410e360e2838c9127114c4494393836a0e4a48cc6731f15244e089920c863710b418d45b98a4216e2120c24118c1241e00f8aee920717f477648fd865645521e5c3c10796) (ReplayFast.packedGroup 6 0x193c523864f01aa0f5444f469f945a17e448c916b0c2e248c36f86eb0cf61a7c729847b19ba193c5288a4714922914289890899bb16ec7e34cd38b361c1c71e4ccf8a521612463c67b118d33363218a62996700d465948bd8cf622f2663c64312a533163098874996700cc0118e530cf632ca661c27505f60b6265fc2fb1f7132e606f80f30a152d3e3278b4e94ef1b1415a86170dd629da65bc5f9080a147a656ccad17c61b1415a86170d7629da65ac6c50bf62a2a11bd07b046d32ce15a83f30faa185a29bc5370d8132c687982dc995f28944654cad856a187c30c8cab880a1f52544c6bd151218623cfc14b0f3d32a628c8556994f14843c64ca5806a0a82651c2150761328658d916f10ad2ad62a583548b1b2ad47e2858c993f1b1c28d86c08a3f1b1c28f8ad4993b32d422a4c4981560b7a5bbc145040a33ea4b1c2d912c60b7253bc8a90a8128b63248a2c94e7427c2728f80945b1b3c453855f145a29ca38ac26f0c711a4627287148d1f1a4434780f4945b29dc36788a7145a1b644a88a930ab6298253bcb770d9e0ad453b90fd11ae062c86e88a7233e108c7c0870323ea1a3c6244a7796ee28f44a8820b162a29ac36b8a7699370ba40354b779376219c4a84a0394062dda64cc42323e929f636a8a7c940743dc50148358a4620d2426c4f31099325e1c38c95817e16840eb47e78b421f9a2ecc32903fa07ec2ec835499273fdc1aa4c9186fa427c7c08fdd11ad323e3639032991b2bac37b4c7f8a3220d21aec35d18f715744534c098b76302263cc6870df931d607080f1044530762e180f4983731d460d8487090a333a60dcdb90916334a2dbc5b7183a12142458c1a98eb33546e184891b751a7e2e1869e96ff2dfc0ec47ab8f562122631c9a5081519c623886708cc30e1c3304c619e1a0b622b8cb3122ad0d76523835d18c203542b886b10f3d31860a5911a8ae3035470b435d9f2a0d742b888a715da319438191e905fe1ddc7538c498e2a028a4bfc57f03360cc48c9401b803625fa499c01b126526ae00d89aa8a53006c29449df8036277a43ac01b10e91a8e00d86a29153006c4544873803621ca476c01b11d926c600d89b091eb006c47a48bd803622f23c7c01b0f1d0b6e00d82da84cf006c13345158036145241ac01b106930e600d8e80800f006c0034c35803640c260cc01b2209019600d80648e2b006c38a4bc3803648c256ac01b15a91f5600d87d49767006c8a74b53803647f25a5c01b22152d0e00d91d2964f006c8df43d380360f4a58bc01b1dd52b4e00d8e44958f006c6f745b9803616e2554c01b23552a6600d8b26949b006c5a94a2580362aa227dc01b09f527b600d91a893af006c8db48878036221a1f9c01b07e526ce00d8ef4935f006c82e498980363fba48ec01b1da103d600d80f4806f006c01b451f8036147a2d9c17d0b6515c65238a350ae2247445380d51366292c10488c48ae3229c361835d0dfe247441f8a4d070203542b8883d10461b6c3f48e410f1226245d483df226e2b4c4c049899532094488b8dd322ea2b1a2b8c8a70d860d7437f891d107e29341c08ba901aa15c4549897c8ae30d7406a863f13122a4c2b84989852e30ec81280d515a22b744c34571931215c44c0476184122a5210ec21d0ec21c424c2c62d0aad24762b088a686bb0d742dd9089114d22ee33e8e26913f429483f48798cfa426a416d1c30ded1f9e1c380bf123e076422b91788fc30e142d08f4486bb291c512835d1492035489b860f113d0d761ae8b428ce319d435946618cfa02fc16f4659803619622b8c45f07be144c2f387e70fc220443f687f112ca15c21b6d1f513721794338435d91762612064c0c906da015c2a0419781920db402c846681ab03544168c3481ab065c06a8568832f06bc61a4195803614a4883803681ab157461a851b0b2206542a080d5080a065c02d8c19187215645d485bb044e2474330835d17862ecc5eb81ab13ad19868a486610df9035661a8195183203545a581978daa262461a81950b2230e460c8559135e1bfc43c814513da0e040c9895d18f5035600d8c350a3616440ca886b0d8e306406a85fb16d62c5a06acc19186a146c4358591032a150406a83c30b76247206ac01b08163fac0cb80d4935f1b544d74b4b8036146c2c8854110d61b1c5e88b6b080a45a48d480370d82065c1e84b17a3521b0243ccc390daa1aac58b898910f22d2a605c33102a906562ae8194853b006c7904195827e30d42c8851b0d8e30642dd911f123a0654624805d00ae318463182c91816180414e89e098c71b547738b5698c316ec4588e670df21bf43718c2d204931262c885bb21de2ea40aa4c3b8d0e414a61cc74f186b1b5c5244c2b8d0e1bd25ccc5911731307e2dd9221175a1a1c458487990f20cda60cc6d91449305e33b86f0981718043438cc30cd52dfe5c081da96f31b5c6f648ad83e606d4111489d82363a4a2dbc5b7182d006e624801a90a70eec1f1401b803622b4429855b226a22725aace1d1ae12d4638186f0964b1ae41aa4b23886235fa58fcf17213d2c6e2c88ff8962b0e0488a4b0f8982105257ec56b08f12b9633d8fb295a705246f2489583aa34b40e8401b80362252513c387017e27fe33e82e093eb032c03d49f18dae3fea4f5c1e5041d27a629f896686f30a7c1bc490b80be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec65b91d49d071c0c64644ff880a0fc427f4e818b3e007c0a98b7e9cfb257c4b74e7b8e9e324a41ac54b06a5109641a80370d7e10942ab4c91992243f273bc67b0d8a389a738c29f155139ae1c386c51061323e3818c8e9cc719ec8804e61822e0b8272fc67b05c1388e38183b31c4647ec4c4434386fe0a5c1a1471d8936016c164452f8a5e1c72649cc931ef5396683d8372882f255449f8953082e250a72ad1a106e5393661e848e903f07bc40f4e4ba102243c15080f31be139167db8e409c87350448f4e4189d611541ae4e0b8026382c2a891929c7f3e7c2c1806e9c7b0a541a145518aa20d5271bc681158538ce0778c8c9c3748b47024e199e3238c416e4e0fa1320d524cfc99f08be263a705c0130ded261635d89850df92e6e4df8a5b014a28525c7c4f312912d965b28b8f08be2e6a599cb1d1666117c5954e058d1a1a2c07a4ca7a20616ec6534dff970a427a6fcc247105934fe3818ea685eb11c42c98feb0b121aec37982f4803734fc00d4def9232123a488c91120ad2dd65ba83df16c516b62d085ac9bdb1a0c38f4de59a8212e26eec0210181376606c80869bab2b341ae4d0b88be336a205c6bb0c0e102c2a04d058cde19a4346905694a329443374ca7a1c2329a673cce721ad2c4636c86d5162125a64b4897a8cdb19ac336860708f115462a886f899ff06740fd86f892d325c41c5896892fb126c02b82c889e313c44be41e3807e078a66cc87b1a0911b6846846c96af16ec63c4b378b22156c6044205840a2cdc1058a00966f25ec10289e49647342c886843b16451ea607782a306e51e865ab8b3708be2d221b4c71d0db61ea43d083688b6f180481c8cd90c6d16d648285b702e616d2607c7cf1e9619a22a7c54f02e6303a4d1c9a31279227e86884b8901b458c894889f19fd14b641290e320fe20342964d5fa4560b62102c207040a2cba4d1c9a3041225ea627cd5f189d2c3636b86d916192c2636b86d91611374e2378f8e9b9b0b5c17086771ce9154e2a9835091d7027404b8c1b11d536e62038db88b97172c019847e9b9335bc54248359f2220d401b4d1d8f9e3ac448749059202241468e498d8c02232a4c1c4d50a1925f64be84f3130513c627a84f1131910d621a8c5e9b83372431286271b8137266ca86231b3910d66ca84351b310a76335866d013a0a726dcc4eb06b936de02f840c9abf357c6ba42b19b0233241588d8c9b07037c07782248e130ae43844d779da608926b0c03d0076000a637c10104252dae5b5843f087231ba423c8471ac243d46394d6f94b6117c5384287850e1c7a6b4c67d05a535866db842d18dd357e21d8d6e9ab704742854d5985fa1a4a657cdc10c4e36725b5cc73087a36ea29cc4f521e113fe3ea8cae803714e427f83ff0b3a19e45b590bd00b2006c91380c101c2044c240850e9847289c33082f91ce911b666e8c2308da064401b4d51944e11646a2806f0476026c03083c318322aa446e9066957b3a8c55e4d4b8136025c84a47e78f36179c09f87e69a93026c04b82de8fe327dc62f42339ffa1fc47fa82f10465351e06f91dc9a7f0ffc58d4d398bf2232a699ca27113a1982693c2df20de0b8265bc15302a21f5260ecd45153201ba5c2c5c51839151e2a38988879b2e141e6421d8b42087244cc0f911311456016851494fb130c53e42118212084238cc1010e31221e4f1888694f7047453d49078066241a4f1c5fd196d147628e89e29a3f072429e81588e3f1b5438f4343868619aa650c0671cb1028605a80a0976703645d94bc38ad63732593c067204d0f4e8d983d295f303bc70c47f783d61fda3c7c5210f1d12d621a84b495871b5457c451580421452540c1072191003e0f2800e94fb0794798400983d6002224dc677093528c608791e0842307941084a218ce62b0a50ecf13178526b68d98b26932b008c05e805f2179227e0788ca090cf479c37c47e787aa1f9a247c643091e09bc50f8d2710ce123c1378a19113e2882433c48f0c9209bc50e448f891e192453e8838891f265468f883910ce30bc1378a31091e028a1ebc18307ae0a624cac643230a2a022f7c44d0bdd219e693826f132a26b44338940932b1b2c78e92231329227e36a889e9a63081c2e84d278ab630ba68fc55f185d123e2118b8d0bf2123c0c14af5831e00da3cec6cb0d922bd20bcc6b902f10c9e193879c94631b6436a8a30994f329c29088dd1f2d345606f82249a0f017401b4d0184de2862658ccb105b133c648982e099bf0c8c4284ad184de190c5684c9f821e0b7263fc35f13bd30be61786cb0c9e03547fd4c2f8c9e337a441c67d110525fe0fd897e984f1b1c63f44eb89d6309a566cacd185e31ca2dec5190b2216142c58c9f0b7a225a677c6c50cf21fea44fd14b049a227c1ea916a99db05640014cdf84de285a297c6a90a5d3336143907f0d5a1c7a663c6cb06460524676421f843e028a29bc6c50c2614da661c3870f9932de1f7892294ef42047b88a518d1611e2524d07b1985291602c805d03b528b601b87d50a611a7e6468a2d0ded09be34f855b04dd28b6181835484df09bc6669135198d09be34f8a2d0d8a0ad42fc8423151642dc13783f322d62426126914a916316ec2c888b08d3f2d3c51686c5056a17e4545869f0a3223f448483f1196d24262fc916b0c2e47cc53b469f8d3e) (ReplayFast.packedGroup 6 0x46462f80670226332401d808f023a359c07b80dd1ad61c9c65080790eea1e34684816b13d11ef608f8d8f05d6046462f8113199200ec047811d1ace03dc2a4854d1b361dd426881e519411e366b38c5f0eea05dc7338d088eaf1b0c37f883e8a531b1477c446f84ce247403742f585ea028a1f7c9b5028a252a0c8c5f71bd904ee09d9023070e32540968099032219844f18f8a832304ec8118387192a04b42378099017e1b140c88f8b07de1ef448f8d4106e2407481a41918276408c1c38c95025a11bc04c8ae3144e14a48e387d501d60fbc01b8293032114a651382f9070e04ec64a9023025a11bc57186c5032638fc73a41919d76068209dc191027611bc36285fb12bd11be23785fb1e1e48b47c5881d006d11be1f7846e8277278c1c385a1017e07640c8922d0d8a17ec60e813b0ead064633d8e6b15c602fc2d0838718b238945a889e3090229ec76b8b8d110e14a40c8878d03b21dec115812f1a8e116253dcae30b42316453d88dd17c92d46037811d16a130765718be59f1634ca5a8c06f123e0fd42864ae38b421b1445d47358dc21b7c1c380b324122f921fbc67d09f60fdc60e46af8daa1c7c3578e168617272c0a58ae284ff1cd4264809501f6355c780820d049e09fc1858de0958300ec07c84b7158202a22a7c54f10f721ec66c4a2d945a10dc2198c54945b35fc21f8c528fef06fc051462b9ef2106c6de862b1b2519762b687f6880736246d882b319ad06fe8f886d3037e1b148d241bf91ae06fc36f865d0ded06fe1be81bf16a1070e8a98a7e837f1b9c90a81bf243632420dfc403242a47c487e81bf06fa06e40e186e706523964705440386fa43f490a86e108061b9c1948cfd0336376c00f80331d7e0ab2201ced51e990d0e1c08cef2226409458a818f08060d0c14f829301451c763628a2c8807100c23391c6868719e43ea91c51551033e33d85fb00520a5c2338343019e1c726fecaed213e1bfc361867b05da152441042ed86fa3e3c33d86f7213e3e746ac80df06020ecc16e82ed1bf93e767c78c8c9f33052443186b18f261f8c3584f978dfe2b927c9c145040e38ea7c7c02916cd1ac619b86b1227928f61268c3c9423284451e4dd9803a37627c6c6bf108e0d1c2ab4f8b84ae095401b4d619ac201ea7c3ca4d02dd3e1608080809f07043c87941798606466481b834502f13dfe0368095098e3a327bac1db03ae04b48a84891a2b6082c4484f7380c2016c6934f6f81460a92628cc51085e10f4629487d87be21f2696d1231bc11a867af86a10ef10b5602c8d2d20220b542e94f6b81fa217a7b0c95f207d3d7e25f8485108522963a487b9099a22941674f5183ee42226bdc29105bd0b36166831698a335ec21b8c509dd303cc7744f2583b63c940ec4f478ef603bc7544f459c4a3f2a79ec7a903360dd2697c0df1f0909e613c8d1296ef340c62a81731a5d2c6658c89ef16ee262a79dc06700da31c26e3c69b1b8d353e6ca84cd1b3533ce83a82dc94230c345084cbd841217424d8c3fd07d626c41f949c5938a353c4e28cbd19e53ce654e8d12876319ec2338d26875f0ebc1d84f318bfa3a1a443cb8d006e095c4434e87944a3a1c01b49b182d6338c4d88274996319ec12b84050c3d327e64f8cb09ddb385477648798b2621e2792c1f30ef53c8636186ff19e93c762388a209dc30cb47b943ad8e063b841d646118a421842786c5f70e3d184636285fb0c213c261ff91d68a6f289429b48f589b623d2655ccab196d08de11c82369dfb185c30c806110e93be62d08f249deb0fbc2018a249c67052c5334d0d9556052c4e043af9de60eba44fc89f0a0921ee001887b05663432134c94b04d224ba68ac94907be252a539c251127d0eb67c08a731c6632346ac8d150759338e1968ce29de305b40fb918b0aad328e136851c901f167c0a9890b23a91a9e1c28ca288df11bc48f414386523bac1bf81431919184623889d88a5b14b435386a9101e1842776c2471abd3bae19490029dcb026c04b82dc9dc70a4c0134db78d7e21d2118c40d1b6e08c21fbc5a101760fda40ec2950cc11ade237803685eb19d42d0838105ea1adc40e42f583260bd20cac59511ba0652770c3850cb112c633a846b09b212c276fc4d51f951a4638183850c9a050c84f86910ded3b6676888a89da7413c4b390bc903b11c440e4ed1806a3d4272ecb3102de0cc472e4ecd873245644dc4ecb84a23782164c37f052e0b2405e8ec99ba626b2366c321200517ce2f986cc9d8f1a1c2db4adf8066066a501ca031c9a193c56f4a03891e3934324864f0c860d7464c8a02871302ac1c44ebf8c022b526e9c6071ba53af61c18658814316840504bb38b3a2eca5e1c4831785065675081949cf739345754e238b560842575c7030d9e123c88e91a48bb329cc84f8f8107061c0c90a8c1111ae0ca487e85d9051e15fc58b8e2315d60b8437290371cf52b7e2ad835c9393272487b8ade96cf2d9c37c497d8d0e3cba24dc29709361c744be802316363af435e8a089d7b036c4b584789d6319245084eab870a0d7c1d74ea5a4663502750c099013a162274cc38521853a4e194918b212123ae42388ea9d130e048124ccf9532333a743c16b069d32d69168467196a13fa4e9c37f13a64092297c7e30a5d2c1636c86d516093a160b68e04848719a412186fc996f)) (q (ReplayFast.packedGroup 6 0x7c41458c5f022a359c0d58d0900a2302a145c07d1b3209846cd84c30c5a00ec748401780fa36641308d9b0c5a03dc4438cc9011e16ac6b381150236317c6c780670076005c1458d950b52153469b87eb231a355425a80a71b22326c39747eb95c61d722d4c261051636546cd81ef01af153469b40178b56359c08a8887199209846cd85a901a2035c3f58d95002e365a2d4c07d1b3218b41308d9b0986221c66485ab1ace045462f85a915c61fe22d5c5ab1b2123662458787167516ae1308d9b03ca01f46cc85c90402221c66480f70b56083c10883971b1e045c62f87750a9a23646ca45ab84c2366c0f2807d1b32172426185aa910f01f46cc82611b36130c088810f1b1e359c2e481e51b220e5c711478388a2230225ac1310d7a1afc06f8beb05560abc443426184c21e0c6c9807d1b32317c2a48d9500820eec25a478380fa36643c184c1124f15246ca488793c236323c1cd9101b2038406f88871ace26bc6c782e90f06332408a8c5f0076023c31680f70a9634dc0f68edc910f221c44ccf3f18bd221e03e87411b311e0e03e8d99021a043c62f8d670e8315243a08d94897f12fc6cb44138826355218ac88709f104c60988261822e0982098c3151b2a04c407080df01b21e0c6b389af04c11ef63de8732910f1f6c3dece8b141d1e0e62f807d0e8236623c0cd552302365a3a0c54b0e3234da280c7b9141d0c562a4813180fa36646cd81310b92359c172c11b04c10a2e03e8d991b3613cc1458d9701ba037c070807d1b3217246b389891992046c6c782e505560acc1578d811b1a21943de42e581ba037c070807d1b3217246b389891992045462f862d10362b8c399428b80fa36642e48d670236363c06e80df01c22624664811518be130c31683bf0516422c493428b80fa3664243862d01be0aac15982af1b0236347ff865108c62b8c3e4413180fa36646cd84c30c5a04c46ca87f5199214046b3811518be00ec00b8d97090e36a200bc11518be00ec443807d1b32130c3168da90236363c08a808f00da01f46cc84c30c5a03dc07080dd01b22fac241848b14f624ac6c98d8d078637c4172847b0ca2005c3c08e8f0f061c9c759874103c607ac69b80611aaa04cc7c34017855e0b94036828b205a08bc00b8d8118320c547b581eb03de35540998d368a03023c036807d1b32130c07b81e516a23a3444c850096a3236462f81171502363a53dc483091624d41e18d9291b3079403e8d99098618b407b80e111321f6c3fc84f90906121c2458d971b2633046f8489980ee0804316807d1b323a2c39389a70eea05dc684812b141e27a46c948879b3a01f434a8d9883c7317c0f18d808feb0444130cd8f00fa1a6c6cc413180fa36646cd84c314f622646cb83c902623324086811118be363c17582e5110e36746c687db126a1c9c24e82611b2504c66cd8a7b1132365c03e8d99098604c439987370e4e1f7c4438d8f0236045c46c8c5e8263366c53d88991b2e0f2406c87f518be045c08a8d8f1ace0bac1728d9d1b1a24d433284831c5a21a442d85931b023424098823b1a0d1fd644c8d9700fa36642618b511b1e046c3fa4b518c5a221c3ed8ae38e4e25e23fac8991b2e034403e8d99098618b407b88d90e461cb43fa87df1d85236603b862d11b1226603e8d99098618b444c87db0e4e2a046c781110236045c6648c5f11b323644d34a8185d2364244cc62d00fa366407b84f9090e226253dc07d1b32035c44cccc90222132a443c62d00fa366407b84f90906179403e8d9917d61a646ce892b0b5d035e03e8d991b36130c31680f7011e153469b806903de035a3f5cc5f00ce023c03e8d99098618b407b848709f21f5c106c06b1b21035e3e280d70fae15ac27c8483090e08323dec6991b3918b603e8d99087e140662f811709971a6c6c7420d8bca365a0e0c1ab1cda213a03ec1130232332462f807d186201f42658d9d0232317c08e8d670226332408f8d8f09ce03dc06c8beb041a10ac53d81c11a121344280843d1b25140629f8dfb0782017c31687eb0a8a2b8a268cc5f086e3652106c11d1ace01f453d84d1088e251a0e0c7290ede1c94398872300ce2fb40d581c11aae083c10688991b020aac1838d8d10ca3bfc09b8d9689a33654394876f0e461d2403e84cb1b3a046462f8067023a359c0898cc9023e363c07b84d1098e353c6cb854b1a6e3d0474d8d5502462f3c0d18efb1b21134639187b90e4e3dac6c684151ef242fc1dc8d931b2e125449a407d8232317c0338113199200ec047811d1ace047c6c787750a9a152c6a784d100fa140439144d18232317c08e8d670eea05dc684854d025627a4141407d81ee01f2265c11918be044c664803b023a03dc44384d11b361ef414184cb00f6133e2a5877489971ef46ca84cf09a2366c08f8d8f05d6046462f806702263324047811d1ace03dc39184cb0f8a077c6aa462b8a92366a268c887023e363c17586810232317c0338113199200ec047811d1ace03dc26881e51ad63a2c393862b0506328408c811d11b315343ba462b98be269c3ba854d0c563652265c723023e363c08c8c5f00ce044c664808f023a359c265850195023642265c4cf099636546cb8cf711b214044dc87ce95c7257c4544887823a359c4438a7b83ca07846cd89e38a9634da443c7bd1b2a133c08f8d8f05d6) (ReplayFast.packedGroup 6 0x105404887bb1d161d6c7468f49030e0b8c6ce856d1312137c6cb41c783d6152c6cd416f872a317c082809117d605bc7d48d911b1e0ba4748416f80b6000479984af1b0241cc18f82c702bf363c3c58d8c818b002403e8d6701ae317c08281b71aaa072c0e680171b2a1304036800117d6176c2f58d9b0de207ac0af8d9300b63ccc257831f018a078c6c782c70e4e217c6c6415f801201f46b381b71aaa035c62f85db1b3617ac2e3815f1b2e15b4350415f80fa359c00481cd17d6072c37880d718be04140e28d09036e355409381a3002e3654260806d0942363438b8d9081af3c6400440a79b2a42fc20d8d97067e370200bc0091e320024273807d1ace00045f58c5f002e029c684838d038a015c72b867d02be3c5c06b83c90f9e127c26d82d303e64194300919082bf002403e8d67014e342402b81c50002057c0fa822d0aca08920afc00900fa359c0538d09071a395c33e81c518be005c6c9804109ce00045f58d371e2e366c0f780d7093e0b4c0f98d551b22024426582bb01c70bcc39e40d79cae015c0e2838d1e2a3c6a053c0a718bd005e004807d1ace005c68480a782e6035a00bc1c512c10026664807d1ace00240f98d5502be005c69b80a71b26317c0b98d090a7e04a46c884cb01c6024c03480ff02b2068c10a8717113a36320afc0a71b2600043e04009814e364c26580171a6e01a466480ff00fa359c0008beb1e7e317c0b98d0900be36440af82230ef622b40d181c70392176c2f58d550de2366c09484c300121c5c6cb8d8d0786197c17c82bd13ae0a920afc0a71b26005c69b8f3f18be05cc684853f00be05bc0e9815e82df132c03e8d670756005c69b8beb0002029c6c98f3f18be05cc6848d9103da01a466480ff044a068c0da8fd11aaa04a40b78d9b0986002438b8d971b1a197c17c82bd1edd05be07f808f000215246ca84c10e2e363417c893304ce36746cb82f71cf2410a00bc54d199201f46b381f50422399c6848043166235540d484cb02de00ac049801f01fe139c0008d9500da005c6cb8fe50856021c21a401780fa359c0fa8e671a12010c5988d55035205bc0918033003e00c40008d9103d21c5c6c682f9002e39744768222842333240538d930996084413081a31a12010c671807d1ace07d41a6832b0a9a0ad40008d9508663f946cb8a9900aa317c6b18dc105fa137c78242619a1201f46b381f51de615842ac826f132d085e62f803b00be139c1e183c11b2e365421a921f1c55084605381771b2506e68478ed88333153421a4177825627a2053c001014e10ac21d808b18bd029e664848b07aa139c03e8d67014e05dc0dc80e503323aa20dcc07d1ace024c62f8067091603fc0478beb1b2208441558fbd0e6e1cc43ef88430b8e3d1c1d583a303723bcc0ee81f51d6634dc1798173057a342468f86f083730c4403e8d6707460eac1558fbd0e5e36440498beb042a2c5c10b82f305ee0af46ce86f11fa22b1c26f81b91a12366c6cb8d231aa9085e6c880ff011e01f46b380010f8a01ac0f681e91b3634dc6aa84dd02662cc42dc834d06522e02108c07d1ace36440498c5f00ce03fc04780010422068c59d872f0f620c6476a82e305f20bf43e2806b1b1a36740f681e91b36194c69b8d551b2e04cc10b8b30842301f46b38d910126317c033848b01fe023c00082110fb21f5c3e3831905c60be417e87c500d636346ce81ed03d2366c3298d371aaa429c6cb42119086171c6bb41999b22026404d809d18ca35546c684b306ce23520bbc0a718be363c6648ae309161ccc3e4881b10d21a6415582af1b0236746c6823b10ca0c041518d970ca2492a098c54d1b29029e66480f700a6360430780a70262112c6ca41318916011c1dd83e50a021eca049c4c5098636745638d9a80fb000403e8c5f012634dc0b88f291a1103de0008e088127024c03e8c5f01ee04367d78d9881ef04240fc854d1e7e152c6ca8d931b36353c2178a0f0b923a2c3ed869b09f2363c34a84851b3a1d0c6cb409380fa317c0498f3f1b26355468481a50a96366c053842b08a6112c6cc8d4f0212172446c80ad9e323322053c0010115024e03e8c5f0002020a03ec20100ee1dd42a680770402133c6a78d9502ee34243ba812b020227a46c9828300823f7c7bc40459d163de200bc08f05420dbc1558d9d014e0bdc73c400f825627a403b854d0505000600087f5199100061308d9b05ca359c03e8d990b92130c31680f7011e024c27c87d90fae1f74398876f002e08440548001008a00ec0078d8118be38c46c783070159005e0868d0905ca359c00b80dd0346069c209409380fa366424580931b25043603e8d9904c2366c1728d670b92130c31680f7008606ac46c8d9301261e1c0544093802e01f46cc80e10906121c6f88d96802f098409886bf00fa36642b58017012635542c386eb0dde164c0868cc9034e06a46b38d090236363c0cc805d00be36041708d930566122c5054199826215ac00b80931aaa043466481a91a1204bc13088571ea9043613081310ad6024c42b8d55002e068c0878d67034a342409788e28127005c0d1807d1b3209846cd84c30262037409c81991b220dc419481f11b1a024c664810d0222043c62f8d8f1ace2bbc2e483970ede1e3463740938262005c0d1813901ba06641b88d8d0126364417982611b36))) (q (q (ReplayFast.packedGroup 6 0x131c3c841218016113405d40d789ca03d2068c109001200ec4d387250e521cc43b780a92086228c241878081973f6c7a0408198be0024393808080173664000800b0196057c00480d11b263d5c394876f1ace04240d18d4d199206ec6aa81df041e17243a08d9a81a3359c06881771a6d034605d84431b2a114438c8c5e8017366405d842b0016002400080d11b26017c228844318be365406b8f1702ae08b46cd81231a6e2d5416740d79b32317c0828d950012068c0e281b51992355401d89a70e461c943ac87310152410c2418d9713d205dc0918d3703ce22940c3917f1b3503460688f2b18bd034600581590012068c0e281648177002400080d71b263ab462f80d11ace02ec6cc8f570e461ee43a48a0f1b2a153469b8f411aaa06d409040bb825e03446b380d71b2600047568c5f0082260c6ca80bb0e461ee47bc8e031a9d02ee00480ba825f0004756812e81a303440afc00b02b103460008ead18be035c6c980090346057c6cc80d102cb353466440d181a2068c00080570376355404881df010e0424004800118be019c0208f571d3a1c8c39483950ede083c27687c505c60c2418e8d8e82bf00044498c5f020205946aa815f02d21c8c3d88e010a0a143449d8d9b09aa365c6ca8483197505a606b8d931126317c0208009025e01ea0afc0d71b26224c62f8041034600240af416581ae364c4498c5f0082068c00481bb02bf33240af80a90e661c9c09789a682bf0004241848914b234bc61c8d9682bb353c7bc412f81ae364c00080d10506260c6cc410d89e2366206bc0d71b2a00240008ead18be10dc4a340d780be002c5f58f370782102424180d71aaa043446f8031024604bc0958d3702ba17e47c8415d83ce0f0400487cf08522bdc7a58d1d1b2e03cc25e8d9b1e8215b43a5875b0f8e06242328365055208fa086c00b00be0f042048f370b42316408680310016017c79b83c1081204ec004815d0bf617e405182a70f9e3d2c11f895482bb2fac4af410d8016017c79b83c1006e1f540058beb0a2a08f458540d78016017c79b83c1081219e4004800117d6026409680370faa035c6b38549004a366c62f81e502ba068c2d081bb037a33247d386f100761514213824911520ac42868d8b0b92366206bc12d036a25ba005c55b0015032e7948c5e8017002c6cc80d70aba032a06bc00b1b3214fc6c980d10a5600240008ead18be01047ab87250f6a0f9c306835c81a30004216843b1b2a009462f40cb8a7e364c09f8009091633244fb8c5f08763b9c4c5400b8016156c28240c5a17e365203ec00109a6142a005c4830a560024449853f18be364c020800b00fa365414188530f6e1cb405dc9a700f6332408185dd1b1d01f62238ede8017364c4498c5f0002359c080800b00fa260c141407d82020104004807b0e461c943a487b510a60f8c6ca80150a9a059469b400b80820024215844700f6365439287b510a500260058cc90176317c0048d9900fa359c00080c51e2e032c2158447089a36546a78d93077610543e1872d12f1032e03e8d67000200246cc85e9018a23a411240c580fa359c0048d990bd2002c66480bb18be00ec07c800103460314286850509aa134c26c84831b2a365c6ce80a9077e1ccc7458168818b00246cc844d1b26111c6ca83bb0856068c03e8d670bd2002c66480bb18be25e40058cc90176317c01d80f90012366400087230e4a1ee4398902b0152367424184d90a1502ee004810c808b212c2b440179e56359a005c0091b3201f46b38017008a02ec0058e1118bd002e0048d99008a12646cb84ab090601f46b38017036e35540e28d09024e07340d18beb02e634dc50381c70a963ea46cd8d911b1e13242b682e90206002a022c04500123664282807d1ace005c0e28d09018a317c0b98d3700123664503854b03ea025c065806507561bea065c0091b3201f46b38017038a34240628c5f11ee36542268d93077610ac0b98d370a96353c0db8d55038e07d401e8091024e025c6c78103164e3b747f082e315a63702062c00910fe3662022c07d1ace00242f48d98802f00246cc807d1ace000400b85e90449005e78c8c5f00ce00246cc89131b2601f46b381dd03e607dc0fa8d551b36364469b809102e634242ee838d1b1e120c24c810305d2365c1de84c90e7612da004c009002e3c6462f4017802e031403e8d67000201142f18224808b005c062800900fa359c0fa81d31a6e089c0b983b51f6a342200bc0c5002e3654260800909ce01f46b3800117d6035c2e381d3044605bc0af84350196011400080c500fa359c06b81d30446057c06580d10e0e0e545f5800902de005c6ca82ab05a63d9c1688d8f061e078a0e9c0091e3201f46b381f51a6e031462f81731a1207262ac815882bf035c2e380c5002e3654260800909ce01f46b3800117d608640b78c5f086a04140af8045818e44bc241805b09f2364c02287da82bf2fac000807d1ace002406280d7043205bc62f81050e0e0e5400b8d95098201b47b382d31b020b1c168815e82df21c46b4877081af002478c807d1ace0004062822503ea34dc113800917d6317c0b98d09071a22ec72b40c5802e3654260806d0012139c03e8d670002068c0e281b7039a34246aa812701ae317c21a810502e600f469b81f5018a08ac0e3816f1b260eec2a58d9b1b22) (ReplayFast.packedGroup 6 0x68c0d48e8b1aaa1f6c3bf8262819702ec00bc001002d02ee04f80151b26002462f80f9017615246cd806b1c3a1ca476040bb98be00546c9800b1a1200246ca82831ac21c8c3dc87491ef2034c6a784a913c500ee16787530f863de200ac03b002a3322047d21900f501f66cc80ff001634240218009011e317c03e8d97090e410c0978733086a39fc053c54900d6366a03ec01500f9023e79f807d9b32364c0048d4d18be023c03e8d94811f1ef459d407d81fe002c68480430012112c2a4854d1b3634dc03581250e961cc43a28b3b0152053c6c984830a5601547b1406b80163424004854d00f900ee04e8001093a41cc7f4805b0076110c3e785490bca438433b81950d121e3a01dc49d00b60f0c00490290076485c086403b9b2a016c24e80011fd241cc1e1800b1a1200242158451089a156c62f8d99081e00f408284c1171a01ec00387230f7204840538d370a96237200ac09d0012000404780150856110c228844d1b2a317c79d8d99020a269c26087230f72106c6e0812109be34dc2a58d9b0076359c0918f04802b002c6848009002a02ec2a4854d1b3634dc0f784a91c3a1ca44d38898802b00546cc84d3092a013c7888d66802b00540688c5e802b03fc0658d950982002c6848043001235c403d87470ebe1c8c39287b90e62105400a81211a6e152c6cd806b1aaa07ac0d48d3d1bd202a441981850a5615ac24182ab06ca458c8e784070406392a01dc00b1a1206ac2e4803a80d7365406580ff0012002c684804300f61c8c0908d3703f2152c6cd806d011e0274000806b09be03d4091c2e3041901ae6ca80090016342402180ff00f61c8c036808f1b3a364417b806a824300246b88e1d0016342407bd20b1b210346000888a8197139c79f84348177152421580011b36032c44580ba819710ac26d8001019617942b580d10e9a3662068c00b1a12002400084c30a9a34dc40f84f70b9213bc0618d67199206dc7f440cb8856136c0008483092a12746cc8cc901fe130c0618d3711160662061c08f001634240048001024a07bc73484a905c61d2c4d5873110b6359a05dcc5f0a9210ac0058d09007a00246aa80bb0906125424e8d990332332407f8d370352032c05440bb8f9e0f0c2f288572036102420386eb00c2440203bcd37003307840058d09024a01a40d580fb00860254004800117da213c0e0874b1cfe38742e387310e8a1db442d814f090612242958d9300aa113c2048aa30772366c13f8018809f134c000804f18be114c284404f809e36540058d0900ee040405d87230e521ee43b780c3034606ac6649083122616046c9828302b9030e26980010a1600242e385d7041e07946cd40bb8202002c684803d09a60024000807b08561422027cd950402002c68480091aaa049c0d281df009e317c01e810101761db43b587270eb601ec0c380f7050502ee1008d95009e317c080800b1a1200f46aa81df034a134c0048001041e171c283842b089a01ec6c987230e4e1ee43a480d11e823de469b81fd1a9d013e6aa84d30016000422990970a0e366c2f080bb1992013c44a80c2820f002c68484830932216c66440d18002134c0058d090eba3c8c0688d8f13661dca068c1df001203446c840f78ad637d2068c1071df502ee0058d090086023c266806d0b8e002409381eb035217a46b380fb1146362c7ad876b05560b8c3ad81871e4615ac1b2828109fa32946c6407da18e34da020c56d1bd1009615a80010d361a546c781ff1b39005e225808a801f3d5c7678f5e8017002c0e4800b0b8e00240d1800f1992015c0e281bb1ace35540ef80171b2600946cc8109041e1db43938f5701ee317a012c0171b26003c66481c51ace06ec6aa81df039e002c0d185c7001200045f5889318be0104080820f0eda1c9c03d842b0506135428484ab0589005e0078cc9038a359c0dd8d5503be073c02b81a30016000400b84a7004a01f4041cdf718bd01f62e3800917d60404107876d0ede1c9c03e8d8102ce363c69482c480fb2aec2538beb18ae0b0416a8d8f1b1a353c5774017801e33240e28d67037635540ef81a30016171c0048d990212083c3b68727002e1e0c62f84351f09005e00080171a2e317a00bc00f199207146b381bb1aaa077c00585c70012068c6cc8109041e1db439380171f09011e241849d097e13e200bc43f1b31003e0078d93002e355409689e8807703e400489a701a21ca46cd876f13d500962209058802f00946b3801718be00ec07c800f1b26002c0d185c70012228c3b6876b0e4e1cc44d380a90856120c0ad4025802e317c01d800f1b26017c0d1800b001206d46aa80251a6e17a46cc8217033204bc2419028804b00240f380250bbe366c7a0874b0eb646342b5856d1bea365a012c12903ce00247968d9918be00ec07c872f208602a46cb8483078640a200bc00f0f06364a007c00f01f203ec00b8c5e801f068c00585c70002003c69b8047112600947568d991b2a10ac26088d8808f068c2e3800918be35346cc85e91ace1c4c3b687271d81003e00581a30b8e0024000854b1b36020c62f8d4d1b3217a46b381e5041e1db4393800f134d002e05d800b001210ac0af81a300fa120c0918499199204846c98047025e224c62f412f934e03e4757407d801601f4091cd970242364c00580bb0012224c2238c5f1b2a)) (q (ReplayFast.packedGroup 6 0x19c2b78d5480d300546b381f7000201da033c06d0022365c04a800b1a1204941df80490e1a00546b381f70f8e293c2b5842b000236440f6806700d201de2ed822880d3002c68480490e6200546b381a3036e332412780ae80cf0e541c783651702007c043404f9a6e002c684800901ed012e0058d0900121efc70e80f6807734dc6ca80111b2e002c684800918be00f42688067217d00660058d091a6e00446cb8d95098e002400c8d990076364c2448cc9009e317c141804b1ef2019e3df87c31c3a1cb44fa84a8809f00547ae8d66808f177c551403b9a6e00646cc8483002a359c2268faa8033120c0088d97002a359c0008487090a33246c9805b11ce41cc46881a31aaa00640828e0718bd00660f3800b1a1204946ca80151ace00446cb80190e9639fc3ad8f7f030e0b8c2b68d9b03ee26242728d9d05d60bc46c782bb1b1900660f3800b1a12002425440158032029c664803b002a019c3f84015802a00646cc85c9021200446cb84c903ca02540058d090012013c7468f5b034606946aa80770032011c6c98d99021200446cb80150992079404a800b1a1200241e08069219a34da034c0010032029c66480471b26016c0608ff7143a3f12027c04f1a6e01a42a68077807600640538cc91b2a01dc4fb843480ef00446cb83bf1d1600645878d9880d300640538cc9008e364c02d8097002a36642e4810903ca1694008800b1a120024000876d041e084c0d181a5061203044b68d551b1e0aec16581331fee333c1258584809f0b8c00c80151b32172408481e5001200040278d8f00d239fc3b68e6480d3002c4278d08809f002c6848125002a00646cc85c902120794004830904261db473f82ce808f00ec00c80a7199200546cc85c90022365c004800f0fe100ee00a80191b3217240088d970012011c6ca803b1b26003c2258c5e808f10ac023803b1b25011e0088d97077e005400c8d990b920424264848509f21f6c7458b0e807710ac00c80a7199200546cc85c902120794004800108a202043b687db008e083a00cc01503ca00446cb800b1a1200240278d930096006401d842b08a6111c62f8d95020201ec3938f7e8077013c6c980150022365c0058d0900763324244885b0e661cc473f807700d6365201dc04f0076365403c887f050500ee00c80111b2e005426481e5012a15340358d371c3a01a401d8f0080f3006400a81e50022365c0488e291efd01de00c80111b2e005426481e5012a01b40488eb2807704043f84019819a002c684804f1b26012c0088d970012006469b803b18be15346ca8283011d00ee22980191a6e002c684803b024e35540fc8084807700ec1798d908077006469b8a811b1e026c04180111b2e0054264800b1a1201943d181f90b8e35540d2865c803300446cb804f1b26002c6848015109e01dc62f8019199227dc0058d09024a00446cb84c9001210ac224803b1b2901de70e8729001601e4684404f801634240278d37109e38743948df700f2317a027c04f1bee01dc62f40858132000417180f509b2020e6ce82f71b2101de21b8130809f013c6aa809900ee07e404180111b2e00540058d0900120004033803d020201ec39187b9026e0b8c07a84d5018901de0058d09001234dc03b8c5f007a040403d8c370e4501de22680111b2e000402a80771992129c0428504809f00540088d97001634242b6870b0105011e0d180471fd100566cd8549009e005405d80a7015a10d205dcd9b009e000426b8f58815b27dc6644015802a366a053c00b1a1206ac03e409181f604043f88cc8802b15246ca80111b2e002c00a8d08809f15246ca80111b2e002c684842b002b152c85f80d31a6d004600880910c5500460088cc9015a359c0058d09035601f400a8d930096002402784831f5e317c141812e812302b46b381e5002233240058d09035601f426980fb00120004223854d00d634dc3a581c10e62171c08385068023029c24c8d99015a359c0488d9b0022365403587530f4e29f2048c927002302b46b380a709323664241800b1a1200546c980111aaa02440ef80bb01a200041718d9105ee0bcc1748d9d1b1e199415d8ddd054503460058d09015a359c0088d5503be024405384991b32127c24180151b2635140ea83810176364417b82f31b3a19946f340bb885a13041dd806d0212012c3e28e8d0f663a2c1f2863f092d004606880bb014e12646cc80151b2610b426080ad1ace042404e8009000207ec07a82e30a9634dc0f0801081a3029c24c8d99002a364c21684c1015a359c08484831b36172418a40bb814e12646cc80151b2610b426080ad1ace0424241800b1a12002426e84691b3603440f285c9041e13e40d181a50fae35544528ff71a6d029e05d8d99015a359c00a8d930016342405385490a96365469b84c1085a3de4069ce1f109d029e0568d670176366408480151b2600246cd81e50b92034410781a310e2317c7ab80a70e4503460538768817702b46b3804f088e485a056c0010176332405684d3093217a428540ad815a3662065c56b0901024e0778d9918be041403380011b2207b40658093136642bc6c640cb89963662056c0151b26002405387231eae02b462f40a7802a364c3dc8749141e029c6ca40ad815a02ee00a8d930016342405d80cb1b2a3ebc6cc807d01fe122c50784c1085a) (q (ReplayFast.packedGroup 6 0x1894362802518e2319c63b842100820abc4d88c6b12323562012c0190002158c0c1826f1506189c3128ce300220ad46598f8b067a1b1421580251b5636942108041136224646ac8da31f2a0eb44bb4041847a154c70a403d8032004415a8ce30d8a01643ea88bd1ca6289455c8350804b3d3c4bc4019856a1b1400c85f9002208e41eb800f1516403414c842307e622f448c888f0abe11540128e531d3e156c37586ed09b240448758e931ab633745b88b7d033e2cd44974019802208e42b1907520f6311483880e5007a0d2c0b5871d00b2017412b855b04de2854533801912ad00f60088c4520e2039411c89b1153a2cb48cb8616804b0d2c55c40198292000c68782af1a2100463338e4d187a158c54286d500322a0c0088d6f202a1442008c6671c9a158c012861f0dd6156c533861b0d7a1aec61e8a8500322a0c34185f700222854074817d007a1fbc1438a32807b393461e8a850daa2e6c0d889be804b158c3338e4d187a2a1400c8a830d0617dc36a8011142a296c15a83d507fa0fe41f58a67004a00f44df90f908ae3efc4268a78807b14847268c3d150a1b1448385950faa03a4526817d0326288c1938a32804b296c1ea8a850d0617dc50a8a71004a35bc289897301da027c5cd85110b4a05f44098819102e1f943d787d30a66202c09f8a7903a217bc1008849148500662b186671c9a30f45428a5b056a1b1414c916b04e617e40c1830307aa0fac00c85211ade2a1436a855f0c8229e200ccad51b4d00462b186671c9a0ad461e8b8d015642ec8f6867b07aa0ff41f985f10bf22a0c008809f0032357c4838025950a296c6b786830822195200cc09f04fa2a1452d91b1102e1f4c248849308ae35bc2798fbf14f1004633d80ab23da17e472685f1187a0b7c13e8a851bda2a0a007c2b508a200442b18363001e187c375855b0cce42ec61285631c9a1bb436f861b0bfe1af40088c3d004a3824794801f007a0e9400c837300821d3c5bf4041932e010200cc01f054e339400c404184021af41b9887b21b22aac4e08a9107a22684559403d876600ee7cd8318804b17fc2fe8e4d01be038408c8117022a0a8c23d8c251eea05644cb890510f62a9200cc7a9043e3cf47df91ea8023003c00884510c36187c8b585ff0dbe2a7437b40178156397a008cf19001e199c7268c3d0ac6060c54180111c121f0430d861f21761bb42ad8051002e255c5428a67142a1a0c0a484031a4221ea00bc659062d004654180df01c20464349801114b611148708c1a801f003c318818300a61b1470480d901be03843ea88bd08a2246430b86930dbe1bd45648258801f114400740118022005a00acda10c4e373a008c625195d003e00789190066014c2b18f191c12038408c8b290cf6140c23d8f19091e306c52d400f8ac6003c0b5835e801f014c019802b0c62158c1af8a2506a9002e43089d080131b0c3098f6080030004215800b1a12005c62f803d003200446cb80950012111c2218d991b2604147ab800f090a0ef486587230c1e1ec46c08a3b0ef21a6c3288d8f0e1215246cd8d910b4e038a000c03b1b3600946c9801718be006400a8d67001200040358e1d0e523d5c6cc84d51db500ee2a48018804b005c62f8019002a359c0088d970016342400080251b32135401d8d370086332407c854911ee366c24184c903de01ac061874b1aaa1d6c0204043894e416201dc01909aa0ad40058d09002e317c01e80151ace00446cb8095001200040fa85551e0a366c17184c91b2207c437e80651b1e040c6504025803200546b3803b1a6e07d4012403b8012005c62f843f0016342401e810500f61c8c3a4872709ce0ad400c80151ace00042548f4103de35546cd84e1012626aa00bc017003300647d78d9518be10dc0058d09007a00446cb8d950012484485f4019803200ec00a8d67034601f466481cb039a06dc21584350e36388200cc03b002a359c0d1807d1992366400c8049020a010a024c0111b2e365485f87c30e5a00ec00a8d67034601f46648019001634240048acf0087394462f403b8032365400a8d670022365c0058d090012010c6cc803b1c1a317c21a803d020a023a01dc0431b3200546b3801903ea36540088d9700022fac2e3803b0092332407f8487086617b2024c87102de12b44e1403b808636640088d971b2a131c62f84350075010e00a8d670bd200546b3801903ea0004112403b802a359c0088d9700163424004803d020a003c03d8d930e5a1f7c27c8483090e239c6644019807600640058d091a6e04940088d971b2a0efc263806d002a359c04a804b217e013c3a587c70e62293c231856b0ca201246cd856d1aaa019c0d181b71992010c05480fd015e1c346c782ab045e0a148d08d8c80cf00546b381f30856066c00f8e20809336540088d971a6e0064027874b0f8e293c2b587510f4a1cc43ad80151ace00040fb80491266363403380691b2201dc6aa819b11c2007c019837d135901de177839503ce3e22033c1a300ee019c6aa4077834600546b3800b1a1202640db8ac71992363c02180fd0151019e00a8d6703ee00044998d8d001634240928f7d1b2101266ca80111b2e0efc2638d370032012c20e804f0e961f1c23185f7149e1d443d290bf085600ec0058d09024a01b404a800117da367434286291e063604024870d046a) (ReplayFast.packedGroup 6 0xf435e8f070a320a242ac805500c2014c2ad835d0a0a13aa02ac677034a1af401e80230a320a240dd806305221574194810d003a15640558a0300aa02c4438805b0a82156c3708189057606ac3348ab1108e0d1c2ab80d716460ecc0c241aba21213f47c6406394a219aa02ac03d0cee02ac17080550a76156c442806280ab146401e8289034a0ca40868a03037615742ac80ab0d8e156c2a0818900aa06f411381aa837b19dc17083a70a0a2b320d5c03d0a32150402a855905120694194810d140615740dd855b03121af40118677015606140de8669035628b20ded10909fa449c1a38af083770694194803d021a16445d6902e821b007433b80ab1f6602e474091430e6a04343c741b792ba22fc8d141b5865a0ca412288bf034100f601e81ad8ab632d463d41ab8f4633c2043c9f71cc2021a094c12913e500f60d286bd035648b401e41ab834a1af433b81ab0c2e06b20d8cb71007506b6195825c83570694195832d09fe09720d4c98d033e232a0d2c8cb131a156c2ae819f8bf600320ccc037235a05520c4cb4900762c045a68f9313dd061e0b5832d1165061610289a283071b1477a8cc482ef16ec2c6902e82df2a444e08d0d1c762aca0b3cb9505b9000e15a80028023385c1928a32800700442ad80030bf617e435e856302ce1c0c84f854b0d3d059e2fd824d02de059c051822702b209bc4cb833b0f321b6c36a88451775059e8a58b1102ce21844ac897082df17fc12b83631e61000e001909f0e9e158c36285430d820c84194826f049a0cd43cc8b0d0db505a637086e308c1059e4308b068007158c1b1800282cb3b8c051416386be19620afd09f1f021a345c2404d842a01320aecbc10de1035e0fb80d682af456c02c82070acd053e0ac8f191e563dd20a1c0df1d7104de27a8d308267101c206805b13fd04c609a8f90825f12942824129931e2d840d68b02824f48145bd41258c922a0a091c2fd1a2504867a88e96823b05244e640a9815206dc63a411982920fba01dc0a70dfe1b0c08c813f020a254401d89490aba252c68a88b5226e14bc296894d100201640d78595070e253c60b8b8f10b2255410086d50e1d046677389570aba04144a8803b129634544e6403b8076029e08e8956807700ec2b0894e80771b0c08286ff00760874790894300b2218201dc03b0b8e226c0828951118a1b5c36a894d12aa19c431f89528077215408c892f023a255c38280a7127e0e0c01d8879110625044a6894b0dae337a053c10512a2094408e8957014e250c36182ab023232444a091110f3218fc36d89530daa1ddc4aa40a7820a029c4a8411d820a19244a84119820a254408c87e10c92255a08cc105023201643888861128504662478f2112ad041608e8561001304844a5811d024a19e4091813b020a255461e891907aa002489b894d02321842082c125024604ec49f8679129e04844a5811d0ca21b540518943104a204420b900d111e038c1ea84f5020a259477f41238242252c08e894f125e048c4aa86d5024e226c4624123987a048c48c41278242252c094811c824b253c090894b023a2e3c092892f024e255436a8dad128a04a63698cdf1281049e0928121187a246412683d5024e1aac134412792320f5461e824d024a24bc4a78b8f024204746d689450da625041918268824b25244a78121129604742b180e307b60494339867b12aa24fc05186d5128604144b29188824b04742b1812101c625244a7894b0dfe04944a6900512490496881922112562202091c24d07aa39ba090c55d023b255c726824d2296255a08ccd5305e9045e3818f8e815307cc054410d8cee35ea084ccb31da1011e08e8046820f181438a41058daa3332081c97f11c1040604d8e7081ff0e7c72a40fd8cee38f207dc5fb081503e6470893081ef164c23640e3928e03b42b08a4b01c628d407686ff1f3203da071c0e30da603b2071c0e301d903de2ae8a4681db294c06a826f091e229c50b80e9a47630f2071c0d5142e15745238add128d034e1c091bd15ea0dd2068c32f12c5033637f8142818b0314128830d056e1e5419d81ab11e10316128878481871b1c5b980c1a466058a05dc57f244901160228226815f186400c40ad932e192446940a9836e151a053c25110c102560a68af281270514500409187f237ba047ce390dfe3ce462682790692271c339869e810b1bfc89f83290aa1020e38190c48103052c4e6407f82e230fa03eca0513fa117c4f9407b933e26a203cc05d233501de59e861880db0ca4649406b8bfa1872034ce531d6a310a033c1c317c101665398950809f265c676404b8d8a231a024c057025a06ec0aa40438d76184c2a040418a261f9a01ec02d0136007404e825f0cee19ba01dc3571d7900e64479101104201847b14025911e110c4104019803209bc1ad83170c9228445f8864904de264a00cca15062e25dc12d81c31b0a0d6c5ef86db1bc2218452187af0f121e6413e8a3310920adc19d832903560dcc1c089be801f1c0c01d40038032060c008800f0ac61b14215833d19c6000415a803d04de32cc5418627008600946658c1519a2396c0208e73006e1c8c01c805d00fe156c001814914cd010e00c8ce300220ad40c18cb31f1608ec4d8891918d20a9a012c01919c6004415a800f030632cc7c5826f0ac628540008a830c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x84055805f00ba015c02883b10c1639147c040318016001c63f401b800e0d7c00d402d935a2b7c1bb401b8156002c38188830ab2156c00385190d8e277c6fc8b9919fe172c282802d23d23bcc11291eb021e006c8e8867b06ba318c2a09191079a211a016cad70a0a0edc9148d5d1b8605b401e8cd4803702ac8f48ef3193d002e2ac855b000e0d84113818502da001c1b08559044e0614005801b0132156c28c86c70b3a19f4651802d0062055401b863b17a2346c70a8247111a3122018cca3166214643638031025a04e45e886c10c1602dc2dd8984816f23844c2402d994602642ac8227030a2f5c4f6802d025a2c6467d8fbb0126253a016c6c70a321b0461387d50019006e2ac855b0a32008400f802302da167433e840101ae02f425d91411766227a005c559030a089c0038361223e006c01685590ab605b433e800a805b006c2ac8185044e001c1b0855b0a320a240b6401b8ab20614113800706c2156c05586c7005a006c35e9191016e27b4651816c816f15640038361030a089c67d80b7028a25a44bd8bd7073502de1b089cb13ca27541c58d6c805b089c0178097005a2cd4444401b8d8e1464360911f0ab2001c2ad813d02f6328c006859d0cfa15642ad801b0faa0ffc09590bd1a5632a405b8e130b861434287417b830a089c1b085cb1b9235ca09ecc270ab634e41ae86c70cae156488f800706c2089c0c28bd7107a1c840b6859d0cfa0624273813d0b6242f44fb8c4e827b139c2ac8519027a05842a684f5221e05ec4a741898d8e195c69c8559223e0d84113818517ae35d40c484a70b622cd45ec8a008313167441e8765217a346c04f813f17b206cc500416d8a0a2b5c6ba41679d6e0b82016c02d0056066201ac035025d02a6016922d015104be33b8609052a018a07cc03713da47da003c55b000d010e0b58354800f001c63d400b8b3a2652003c0070cf602ac6a4800b02d613fc30f400b815619ec00588cb000e17fc28c909114920d52003c00b1196184c02580430bfa1464848855d000e02ac1b18167025e150458d86e101f23e2c0728c8c81f30ab407c8ee082cf184c33d86c70b3e32dc6068ee4825f010c2ae83630a7a39da025c5650005010e2ad800b119617f42ff80ab069e05ac02185970b3a012c6588e86809719ec00e80d901ce37646a489030a0e184c4754043801614641a7816b119619ec055804b0a82010c6a484fe809702ac00588cb0bfe17f433d8cb1025e3a1c0258d4a825f002c1a7816b119617fc2fe867b015632c4743909d033102c666e807b1b85002e35e800b22ce016e2ae80458ab6229a01ec1a700f9002e196832b00b6002c04b803709fe0fa463d400b8ab20cac196805b153200f419486bd000e02ac28c855b0aba14fc29d81db0b7a18ec058800b17a214748478a2480170cac196805b15320ca435e803d015614fc29d81db0b7a156c2ae80070a3218ec058824d07aa1414194826f15ae2714005891b008902c648d83d51a4e19f40978a030161016e1ea803d065a0cac19486bd000e02ac28c8f070ab2035c02f806107f6016c7b986eb0aba04bc0ed880d140616f431d8b1101632b5c4e289f3008b280403e8640807b0cac1948007015600f400e804500c2016c7b986df105a21cc16b4045807a15742ad855902ce015c05880b9163e01120b3c329007a156400e80ab0a321b1c0b3805d02a6089c6c18b531b99059e01e855d0ab6156435e8f07003a146402285410e062d4c375816681af02ac28c867d017a0a2402e8d26807b156406b8b87007a1be40b6867b06560ca40038b9501ae0ad471281f7131226bc67c416d81ae00f47d9822681af157406b832b065a0ad401b80ab007a220c1008329000e3b4473d8b1114f22a5452d416786560ca400380ab0a321b1c7d989631b0639d206bc2b5015600f4441832d06521af4003867b15ca13fc30e8f8301ae0e946c1816681af0ad475e40a98dd609746a4403d8ab21b7c055803d144a3b941d580d6807b1b1c37086df1c4e0cac017803d0dbe0cb419486bd000e02ac3638227015206940e2818901de05b40fb8b9506a6109467941a58dc2089c01e86df0652001c05585190a3a0f2c0db8ef111a20626115877b01be059a054c6e10656089c36f8329000e02ac28c86c71a4e308c1c680a9079606da06bd1ad083100f61d4855d06c5001e3638677034a1af4195832d000e00f406b8189013a2a6401b8559079211cc0aa855b0b3e15740d68e951dde389c1b1859f108e32b41ae41ad834a1af433b81ad0a32062401e832b065a027401b83c908ee06d400381550156167c0eb82c10cd602cc74281a50d7a19dc0d68519031200f4195832d013a00dc1e48477036a001c0aa80ab0b3e075c160866b1f661bcc2ab41ab935e075a0c4c0070a7e00f40d2832b065a19dc35e866f013600dc3528559000e035c05585190d8e05542cf855d0a0a389c0d5835d0312021c1b18b6a83571af433b861683130cb436381b881af19dc02a866f013600dc13683ed123d015604e86b6807b15740d28329000e01740a9803d14062c341908ce8807b16442ad8b571811001e0d2832d06560ca435e86770a3200f40118289021a015406b85bd1636450c0038549189224d437e40d780aa19dc0d286bd0a3200f414485e50cd2138c19480230ab60db42144055834a) (ReplayFast.packedGroup 6 0x422454489911441013e0bd800302be086c84f810302360d7c39c89bf0b76156c027415fa45a057a0bdd22d0442057a081c26f15d6040c73b86cf02f60d7c1da417b82060c4c18887030df20ad45c24103891e040c57585fb23e205ea081c74f02062bac72689111ca629dc24741899d4a29da081c70315d639347ca8103014617ec339816f0e9e01dc034410395d639347ca87030dee427c63286c506fa1d3c0818d2510de38d41988673119a168c5a5891882f7273c5a7417783ae24e40ed416f8df2139437b4133a27604ca0b6c3c71bc903fe4ef81bf065203fa0b1cec706d9051e75190d3157d04f6881907d02ee225c1e685ae80ff00ec03f80e2826b19ec30f8b8d070e04ec5728f73174104c69168536802b005431286231b3d04be7518a2e80ff006c516843f086601fc614412d85ce375c30e412b84ae3932094c67916dd00b6381837d213e21bc3a780a315f217140cd91310059043e3628e7c821b1af48f6410b96e2255a07ec37d11420dca07dc1fb211103b632580868123266c7cc8b6c810f031c04380fd021a03ec07680910052123a07dc0fb0276043c4f390f700162ce207dc0c701da393412680fb04de33848888abc81f71b2c07d836d091d0246048810a821f123c3218c9914d9043604380fd0c9204342478c3b0c862e2a086cb09107209bc573410b94ba43dc4db41099d560ca434840fd818e29c2043c0c7010e29c207bc30d1a59021e07b80c701da0c5c00c826f091e39346f7810914420d6c1fa84fd0406021a07dc6c9028e000c57440f7818e035e538848f0c8647c453640d59f2a1fdc64840c78ac6031c2ae8b3913021bfc7cc8f951681031e58986d30aba2ce44c080d515ba2b2a061c69d1419030627a8b3e817b3a9423c40b782921ac2058c20911e102a62a68dbe813315346bf4087810e371c6d840878d2a1a5c6d7407d81c63f2c275407b9446190c50f404f8346080409480c702de0294027402d833a066c00f802c80c70f545c9405f8d9a2142028ca3d10c1012633a846b096219a201ec1590d8e464201bc14914bd00d636780188063360c862402f93e62c741048b62805702fc44f8d448037339c5bb400b8ab6001c05586c70ab2002c33b801b018200ac2cf8c8f005e00c459880351e4a043405f82bb01f60e644588062806b00c4055802b0ab2167c0058677191e2d7c36380070036030428c815302a201240cc88a9052a3122018c0ab005615642cf800b0cee323c5af86c7000e006c0608519101e447c0188151033222a440e812e8063167c2ac803c805f02ac01585590b3e002c33b8c8f16be1b1c003801b018214640178031101e447c01a803702a200f62b8895d18f2030c37e4031801619dc0158c8f0d8e001c00d80c10ab202ac28c803d0062475201ec15302a201240b38198806300bc055802b0ab2167c0058677191e2d7c3638007003603042ad810d01f6318c465813906663e2c14a8f42805f00ac3638519144e04ec4678f688057002c01591f50a9231e2015c01b166e02ac005802b1be600bc00386c7003a03042ae85590ab60d84113819f119646440188037026a02240d840318d8e001c005801b018202ac28c812f00a2346a015c0070036002c363801d0aba19dc2ad80ab0a3200c401e8b3700a20d8429d86f1033e232c199802b001619dc2ac855b11962d1c6078135224e17142e186f3021645cc3358dd5057230f2028ce150c1203f201ec02f003a1b1c003800b003603042ae86770ab2156c0558687073233ac3008937057200dc098895f06c2089c01e4031805e001c00d800b0d8e0074060855d0cee15642ad80ab0062232c0288687073233ac49b82b9057600dc04381310272257c1b0822716e22cd4501893c80a3001c2ad85590016157400d86c70182007401888cb005e19dc0558519166e0d8411391911a363bb40318333057204d401ec087036100c62fd8601001900be2ad855d0016001c00d8021003e0ccc0d4401d801602ac36386771c4e00742ae800702c5007600e80a88037002c14b80ab0a32006c2ce82c91ba645044d6401b8016006c2ad855d187600a4006401b8016126c80186c70a32385400586bd066238bc06d8c190a821b845b3400b8aba123c00385190d8e002c00d8ca71752233c6118e1501ed006e005859f034615642ad8007015614640178361003638947a2803115ae172c0588dc30f4200f48ea8dbb07260e3474a83bd1aba335460d8c73108e2b042a48dc4807b14fc2cf85711c0e0992018c67d017e42b46a283ed0901006e00d800b0ab2156c01e850500a204ec018403d8016001c01783610b3e15642ad8519007a2b5c2e5816d0162370c599820b172e2e2422f8b6280a315642ad85190d8e23a42829023192e11645138151115206841f683711c8500c6005859f0ab2156c0188505023e19f405f90230a7e227a018c00b005e15642ad80070a3200f456b8361006235d201ed0230a7e3512018c03b06c2172c6e18b3316ca082c4ee402f8016167c2ad8e77114d006e005859f0ab2156c05586c7005e039c43588f316be3e94486892d234e3f2c73b88bb228e374449088f907ba2f0a005c5590ab602ac00587031106141400385190156002c38188830ab600c45cc85cb0036008400f83330d8e156401e835f15ae370c68c807d028a01ea01ec6c10046)) (q (ReplayFast.packedGroup 6 0x229c01686dd0df100b622386c50d6a1b0c0168635234900b6223802d06060132016c6c50d6a1b0c016404d89ae0ad436e891d23d21b0c00086e90dba0ecc15a804d0d6a1b9407a811305c202ba026c06f00ce1b1435a80dd009a01cc900863923b6020c5dc407380ce0374026807b08561b1435a80bd02062e7a026c2b500021b1435a86dd0d861b1c8d280ad225a18e403984d904e20d8c5a2804d01e902f60778109017a2f12084c6c50d6a040e8ed8639240103be361835f02c21b0c137895702e603bc00086c50d862f1c5de8fd50e461ee461980fd8c424692077c6c50d72476c1aa40dda40601ea05ec1730075020e00086c50dd21b9411c834922b2258c12d40738d6a44b43fe863880cf019c5fd806f80c2000436286e90d8e1b9412d8ed11fae103c253816680cf0934362825b174e2e740008bef05561b1436186c71faa1c94398806704de29fc53383df06f6296c40d89bf017e2ec2033cb9d0d861b1c0028065a00e288a016c6392349003e3618a5a8003003c00092010d6a153431c400f80022c9400740018d860004007802d04de255c1a483a524021b1435a86c7114e299c211851702922ed4272806504b6350c65f81c317a62e8c5e48be90e322f9a032c6c3001e09bc15a80010d721ba458b91e7207628ca016d201001e000437386c50d6a1ba436e86c30d8e1b9415a826f005a0c4c4538a670846145c4ab814902ba056482786a700e60194037814f193900b636286c304b6019a007c0011af2003c18883131bfd003e00086c50d86096c03481c317c20e94362825b0d86070c5e98ed50002480437386e90dba3e547c0900b001e1a1c088802d175e05dc67f89bf034e2f32000c0830d861b1c00080051445000604180bd0dca1ba4361835b24021b745fc86f91d4e3c2c14680010682152c5e540bd8d860d6c36286c704b62f8400281c281071ae4361808305f62d62041cea924021b1436180191f3e3c2c4fc82ab114e188436186c70856108c1b188ab11ca2f545ff8bfd09820c6c38c841b17f62f2c3dd816b0e62259c6ab88b680fb1ad40c0807b8d861b1445340698d8e001202ac16d0b5901066108803026d001624780410c9229840208649000a43dc4dd404184de010461e824d0d9e434c03d404184de123c02086731d99010613780050c92272400290d3049a280a01ac32f06f100160028035091e040c36780190ce617ec3628381123230f403b8a8914422ca475a829d22421a2c7648df0806b123c0148c3b233d0016020838704de192401a8069000a123c63c879c800b09bc2478677000a01a42ca8ea10c9200d436888290f26015403e86fd0d1a452c12682df01661e3a03ec6650df9015624786770b2a3a842c48915031a1aec37c86691c0a051c02a90ce80d316ec0024055849a04fc39a404180d200d6002848f0bf619cc01a804108e2341461e4041800a09bc24785fb0ce600d47268d0508ea1b1402091e31c290106594825906661b042be858302d21be201ac48f0256393412a85bb0329001600289091c990016002826f0c92123c5848837107a3fec3f687e90d961e746808ae700820db2002c6cf02060064137848f0bf61b140028e4d1bde058c1269057134a29dc4e790d30c9e2b42002c26f091e037c079868d00fa020c01a86c50bf64204487829b017a1bdc2d08ed70dc601544af85250d8204e40ec80051d6a119a01ac103091e1a3403e8035010703cc33b8937052221dc3368d451eda198203ec48f0d1a03cc07780df00fa040c65c850d0b42020c37180dd017e2e1c0bb40dd8856021c2d0848f00fa16dc06e9081121e393411d893b102a2ca45bf40dd84de19243ce89f08107123c34686f6809319cc2fd86c51d120a7c1c09113031e0ca432692350b420d0c61a804901ea02d47278b7c80fb123c4be864f0c86157c5688987198e191a034c1030069013e00a8082808f00546f5401d810e2acc59589fd09ea0c3442040159f2a005400e800b0059007600e810312ae005410087032016427c80785a5008e265c2b4842b010e013c5008a5f23821e7a027c5cd10021f8c3cd916513f5011e00a870318ca2d4c0168109003b158c00e909f0bb600540238ad90aba427c369802d0a9237f46dc401d8ac62b6471c801d2112176c02780150e060e941d08d13191a152c1808d8300d2056c518807d026a038c082854f0c8a284a03ec6c30c2a184c2ae83c505ba22843604069a112176c576854900f9007684485630a92011c1ae8ad9003a13aa027d0891a7e013c36986c30a86369a027c04f06ae20d2027c5db1ea2344c5768d5b06d61a3c2b181150a9242dc00e8e40802b1c0c88e804f002a4692027c0150ac60bfa00ec55d080d005600a8d13245a00545a98f51009e05ec2fd86730d161a3470d8989043600740348c3d00ee3ad407e406982f6013c00a8f51245a2d4c346868b1312386c10d801d0ce61b1438180690de20e8484485fb0ce61b1460f85430a9646648c189d906a60622034c55d033100763628703070639dc08b8f35185a157409e85a2802b05ec02785050bf619cc081870315062b5c61e8617046e20bc00a868b00d200742b440698bf619cc03b8c3d0d8a2a242d78068809f057c10d80dd02f61c0c0278383075e158c0cd4009823200220cdc00306bd06663a785a2809f17ec33986c5009e) (ReplayFast.packedGroup 6 0x41b4447801713a6093403240eb805205ec09d83810326084480487cd0446086410d86f31e260ddc1ba827d051e1afc19086bd01ea0884059845721c244a40ec863d01d604fc0f3824d067217dc32d42238422064c1c0822302b6007404e86bb079e091a124c13b0339091e33d80f91f16242c30e42238326084411141fb83f64314384837681e303c407080e711e9091626e8228828b05140e042439b8a15b46ae424180e629d44de803b045a42d211fc1f10df108f610581f10039038e21980e2847710c40714239887e038a11bc43701c508d621c80e2846310bc071422f887a038a116c4f501c508ae2b585a2845315ac23e42258ad611fa0d0c56b034100762c3801c8447162400e42218b16007210fc4710039087623b801c8437170400e42198b7e007210bc57b003908562bc801c8327064c00e42138a4e0072108c5950039083e2c8801c841b163c00e420b8a420072015c55b005501b6775806c840f06fc38842059f2a1762094c59d0251080e2b08756840308c420341ff99fa1a420fec6bb048507e61048e4683931cac00e4095800a02520e3c1eb187601320b3c1f9039101a60a681cc805f071c0e081c9005e059c355806883f3071c0e085b3201107de0de8209036107d662880e283e7020c19941f18b7600720e1c25b03860d8c6c341178cfa045a0f7c4ef01c503461bf80d083db2a4c0e74005800a481a0f5c00514fd0196002806481270014049410b800a042a017c005005d00460028010812b001404a4185800a06120f4c0050615079e0028a82838700140e141e5800a2e6a0f1c0051a1907860028b7483bf001456b41dd800a25da0edc005132d075e002826a83ab001457f41d3800a2cba0e7c00516b507360028ada8397001455241c9800a2c720e3c00516c5071600289be838300144f941bd800a27020ddc005158906e60028a78836f001445741b5800a2aaa0d9c005156d06c60028a96835f001457941ad800a2c0a0d4c0051521069e0028b06834b001454741a3800a27520cfc005146506760028a5a8337001450a4199800a290a0cac0051445063600289ca831300145334181800a27ea0acc00511fd03be3a7801c808f0d7c023406d9e5e09dc38081af06523dec0ac806d1bb603bc646417b800a2a120adc8dd0039047e28d801c81af0ca403c40ad80f225ac06d8b2106fe036c14b80d6800b30bc2ad800480571674513867d06fe1984149815b1a8a02b408f802a82b70fb40ad41798b42063c0c98ed2825f04bc00e41778b0a00720b9c857003905b60a991d482d70f6c07141679e3e45c20b1c67f024905860be827d19b5057e0be87ca82bb19f42ce8c11065202fc02a800102b71004554415986fe2be20a7c1af0039051e36a8a86800300040b6413d800245ea06ac00101a902ee00080ba827300041764137800205e209ac001233104c60008efc825f000474c412b800237e2092c001106104660008cd2822f00043fd4115800221d2088c001104d042600091b4820b00041c84103800230d2077c001206d03b60008ad481bb000479340d780024482069c001231d03360008cf4818f000454540c38002257a060c0010a6102f600088fc815f000412040ad80020b12043c0011c4d020e0008e1480fb00042e9407b80021bc203cc0010d8101be1a28c4080ab000419480a3017e2c5402a40698f560cda033c0010d7636da029c00b00f10106071800f0c8a30f412686730bf601dc48c812f0f2e1fa437f804117c604c44614041800224641ea867314c614d42f389bd003a165466190c31e3a0afa007c00f01c50076029801d00de038c02083db00d200ea020c04100cd01a603d8aa70646286a00ec0670ac2019c382801d070a01a403e8a570a52019c00e87e1010603b404340918c96038a043c91b00f62b9c56e8b6c810703b44cd407d800200740338705107e295a03dc0670da6014e0298a3880e71914071405381da014a034c55d00cd014e029807300d2019c1ca80c700f62ab406180c112b501ee03380c7003a04ec7cb807b00ce1bfc0208f99007501ee52f8b5d13320f6c08e40739706019c37f8069155e002c048406f8ac6019a034c30d010e29ac0298a6901820412029c56100cd007600e8053000a29c200ec5590039014e2b0801d94d20074029806915f6014c04389db0a7225d2034c01d14d226dc10480ed010e13d42e8880107c228a4535805114dd01062ae8a5c803b019c00e804080cf021c3278a70803b29a4137806700a601a44db820900de0f845c88eeb003901be000808709ea0ca40298d13211216942e788090f5e0e740619009141201b4066862f017501a6400808709ea32f44db40679472014e06b86d301ae01062b08a690076158c07189b70082286a016ccb70bfa17fc20280d2801f19143278a82800300b437286e900021b1412d80531fae08ec70c400180f601a401680010dce1b1437486c30dca114c2288f1905c212ec0e18ae1001d00fe0028e32805b480403e86c50d864694000803f174a00b45fa843f01c6188434a8bf70c662fcc22a843f000201bc5ee886d09823bda01fc621005a019c34b869b180e18cc601843701c6115401f806f80c21cfa01fc001243a1b1437486c30dca2fa401f8fe3180a236c5db82e105663ac40e14067805a1a6c5d5404d8c7e0492016c6c50d86))) (q (q (ReplayFast.packedGroup 6 0x7401980510dde082403186d7041e019403581b5035206948bb87ca80d71b8442486f90f5a16947b2406583ae13cc0e7814b005d018e10480330db61ebc0ee839c80ab1b84074804f8dae08fa01ad22f019e036c10e8f8a806700ac00e800b04561b8411f401d8b2e08340cc801d00a2165c10680330dae00ac36d8799006a01240d1814b034d01262fd80ad1056033a01ac6d710461f9436d87990bf6385c19d8321049a02b42338063034d00ce01585970dd617ec08786e10df200ac0cb820d0dae165c2fd86ef0dd6169403e8b7908ae3dc413e8033039606f40da81e312020202019c6eb01ed00b67d1857502fe0602015c59f0312166c108802d005606e436b84e8805b16840ce402b8dc24012014c84903a5005600a802c804f359462d81751a69005600980150052028a00ac0130702009c00a8163003200a68f891a4804f04640164015802619d4388400d8026066a000c673004e000400a91a500262a22000c38106ea0e040098001001a049400a801d0052028c14f86d7107a1fcc0be85730b4a1bf40158663070246f40608077155100a60148457002600540f38381024a028c7b880fc805300a4006801d0dae0e0441e87f3226615da014c013001a00741c0812501462de42d2909f0052181c0168e530c3100b6009801880530034009801d070204945bc85a50dae20f43f9857702fa00a484f809b014600b44f686f902d21b844858467038500b61c0800d003a1b5c41e87f30aee05f41ba402b8dae20dc0f381eb0be60652014c015185a1bf200ec513031100560098381024a028c8f8801900260e0409280a3073243740009239137100360008013070204940518c8f002a00341cc86010d661a1c022863d01e20f240808b6915f900561c091ad0b3e064c08f8221006a203c10e8aa8801b079c2ad80728003004c1c0812501460ca4000898d00020e0460983290ab6232c016800c80030e0409280131826028c744829f0652007437e866302620e040928013003a1bf40518015000231e40f583812226064c36b80a703da00a41ef81888053047409340018702304c194864d1c0a3a24332812521ba012405a8001215a12e427d8ad3040100761c081250026081c00a807b2226064c36b8e8921ba09f40be80a30b4a1bcc00e804903d601d40da8a37061a3b2a00ec1fd01ae17ec30091a4802b0e04889819302fa1b842cf86f90b4a01d40c4401380ca00741c0911302fa064c744827d002600a434086fd0b4a002c0354013803a3a24149828f04fa0e04889818f0652193460980650ca2005433e80bf0b42045c02a815d07ee000408180130265009e0c982110479007600e909f0e060444027831106263c4c5c2401d80ca009c13e828f003a0af415c82bb002600ac2d2800b006605f40c9806b80ea342c0e740338702009c00e82bd1e2609f414782bb0572004c015801503d601942fa80331252117c0ce4033842208640d5402b80d61bf2009cf13002a07ac03286510056004c71b86fc802703340198c9702f2004a019c11b08dd00760138293051e3c4c0328651013e19f405f8a27003a028405985c300662e12050c5a1017e19f41498f130702325c522837100022aa2019c91d014242b401980ca816735445138381022e02fc1478f130166062c5a186fc816716841c0837503b20cc437e8ad311d2156c81f401d8b4219f4149828f1e260e040c98375192e118419880a108de007204fc027051e09f47898065002a07ac1c0806b0daa1bf437b8b8503e21b7c05982e1049a401c6d9845f039901ae00a81eb00ca17d4013827d0d021c7a014c01503d62b0c0324027802a07ac03285f507020ddc1b9817d0326009c22c80290dbe0342014c6f90dee16943408a9f0051009e1c08377032605f400a81eb00ca17d401386df0cfa1be437b85a50d022a7c0ce4027804e20ec1c083730d7a1afc00a806b06b63c2c63089f91d52034c0099099021501ae17e86372349019600a81c702f500760ad801d042603e2014c00b00ea073a00bc45f0daa20f441b87f30ffe19546f186ad04fa44cc6ef40158cf6005c0438211002a427a00bc67b005203ac00a8065002e3a2437e827d00d6025e88081e680d71a04786817a802f0d6c03283810cf600a40bd80171dd20b6413e8e630322079a00bc065070219ec00b809f05c1005e33d80eb002a019404b8029027608a41c08017024a02e4059850b01ea062c4eb806b07d6077c1218dc2813f01940758015005219ec37e91011ab1025e1c0812521ba0b6417e86fc80cb0e0433d8125005205ec04b90dd204a019204bc25704aa0e040758015002e00a40bd80970bf20194194811480cb093436a8064812f0954126802902f61b5413a806506522d6200bc67b01b20394772909f063900561c0867b024a00548d683810cf6005c1ea85a5024a00a40bd813b012e027c89b81ce813f1b5422f903d0c82297a04bc3810cf60494014840507e205945544015870204ec0148703009e0054789816f162e07fc0fd810c802f04ec0148381002e1c0c02780151e2605bc37b8b171ab207ec1824017802e039c07980e11709005e014817b0492117c09d8245070219ec09286d5002e027c04b80b90166086c0ef8c6c84370e040928b8521ba0f4c20f89ac802f0924014813b048a0e0433d812502f60d8c36a867b1836) (ReplayFast.packedGroup 6 0x8e0048a3680430024520401d80120c5a00dc00906b100660048a3e802f01c4004c0010e0a00740048021002e19cc09786d701d1005e0008009003a1c141c285291f2a006c051867b0032005a00dc001000e006c5828009003a1c141c285291f2a297c52a90052311008600080150036001c1ab8a188013000401d801d0036001c7ca8a5f002a0d5c0048a19136a21743cb88050ac600aa00ec0010ac6006c003809114c1006e00e801b0d561aa4854401d950e006e0a4803a8033000400a8357000e00e4000801506ae009200bcaed0271005671c8000800700540718002802b321c641856d188d004e2b180008023018409e400f8dae003c0ab802922b5003e22e809113750036013822f04623172005c22f04623212002c239046a038c63e40038022312a000c007014e06240a48001028e2a1c0bd86d703910006000800703121b6454980a68003000c000819e8007002c0cf80050006011a002c007002605ec002800d03b60dfc812827d0d5e1a040f886fc801b004c0bd86d5000a053c36d8799001a02540078457002a005c0a687610375005e42e818c802b004c36a8825102200fc0f486410a22060480383d507be079c126916b03d5003e10581f122be05da002c01302f61b54002801508be003c0b3800c802b004c36a882510220dfc00c800d002e005200cc37f2012058481240178d0219546f186ad04fa44cc546401580262a8436a883d0fe63e8c04a8a3703f20602002c01302f61b5403680050cf607ac3aa800d801e01a2002c01300da0dfc0bd80dd000a0dfc7978681002d001600281cc8017002c36b800d18761b6c3cc8049234900360058007034e47bc3f288fb014d002e00581c7033d002e0cf922d0bf600d2001c37f06520aac369800d21fa235c001800b0586021c84f8f810e06219c10b80bb1d8a18bc021400b8da60aac00682048007235c14781bf1d05000600180010e21000e005801500363e5400381890032000c0ed831703ba00644e683d502d600bc8eb824d0efa2efc7e74015802a006e06a800a802b001c0da81bd03623e540d981f702be002c7ca81b3000e06d488986e31f32029a005c00b1f2a005400e81a5031a06bc0dd801b0d5602c200ec00b1f2a001c00e81bd036a06cc0d881dd1ea5007600580150646071400dcf95000e06240a588510ec61b5c36a820b03e208f40bb817b02fa087c80b80a5005d00560ca8323000e062400a885103890056370804e800b1664002400b801600540a68194802b1b5c077400f839e052c0e0400b83b6001e2ae80450aba001c1af855d014e156c005855917a2077c282800f04ca31cc11b80a8801f156c56c855b13ee1574053800b0ab22f440ef85051a3230040038d7502e234ec598854b0a9a35740e881731b8a36fc04981450ada08c4320400b8aba00542ad800b003a054429f8559056a246465580a30036003a00ec053002b3c242ac855b003a157429e85190042002c06481e5002900862ae800706bd007600e853f08cd00762ae80a7001605ec00e8559004204fc36a8032804305440a9801d0016001c046853f05b5007600588068037001c28c8d39018607ca008cc890ada322a003c55d00b61464008800707e20fe400785f9017a06dc28f400780361564008802100b6146400386eb0ab6150401e85f90039001e02d8519000e004409e861e8043016c0038519027a32d200dc0070a32004409e805b0a3247540a882b505b5004602d8519080a05b42ac805b0006016c202801b1232004200dc55900b61014010801b000e146401686df0dc2450430f4011804604fc0bd86d50021008e003855900b6101401180a70a322f442a085050dd6083c112801d0bf234e430e819d2232306c1a3812d0b6900760bd86d50481006e02d80070096156400d805d00ae054c018801d09ce04a40ef401d830a1014233817b0daa1b6c3d7801c8037012c02d84050ab214642ad8bd123aa089c0c2801b00a20d8c7d78d748037016c02584050a3215648ea8185044e2f442ad80a70a0a01446be8c55003608ec04c404b80b614640258559009a4754477818709fd013602d804b17a215640188227030a0132028c185044e029c3b3814503de024a026c0a70a0a077c5ed8d03028a2a54049404b830e016c003804b245a32d472986a2809705540038711027e15640bd86d5000e029c019d03b0db606a451581d50f5e116a018c04b00b500b646b81bf01fe00c4151402b845a34c2014c22d17b100765ec8029036500560ef850519a900060008014800b0834002801d03d50016191820d0dae00ac016800510a20702002c02d07be083436b85c7200e209412887d1000a05ec22f848d0d2a245a016c323041a1b5c2e3802b0dde1bac0c08a3702b2073c41b80c5200e209470b87ff000a078c12682530fa205040bd83690bea117c855823304fa0f6445c82de803b1b5c803824d106e1ffc375801d02f600b40e7845f0a22025a016c3230a26232404b4005803a07ac0158005041a1b5c36d802d0f3207040e781cb1c92017c0d640058056297c00281e1139900b6015883710461fb43f2802d037a21f40da402d809a1b8437586b3185630ec22b85a5042a00b47d181a6803b066400e85fb00561bbc370805100aa019401981a300c60632032ca2b035e018e37c911301764092019c0550056)) (q (ReplayFast.packedGroup 4 0x31c4f480170006068400080450a0a129c25181d1006601ea001c0c7004e48d4194803f015e040a000c0150042184c00b800700c2002406389e9004e041430a800100260b9c01281a1056a000c04180110256014405585570f9a0b74014807e8007004c03982b505ce148c2a2854300ce3e2c001804f020e08dc00c8db4802f07c40154009813a00bc1e180cb041603b2003c013007a17ec021803f001100060108013000e00740238001002e00d412b8b8d00ce008c0248037123217ec33781831101012630185f901d900de00080251919008661e8f95000e00ac2a585490a8607c400586d706aa00ec0108321006e385a013c02523d1008e00a8135009a002a010c03b0042008c53286d51535008601d8025016e052443181470041002e00a8137004d0016002800a807301240d080391d8900b62e184d90059014600383c100c23ddc0c1913a809f08e4001401994260c3400c404b8a9200aa005c00b009501361a281088097320411b8dca8083012c02c400182460002004c0090081012e0048890809303ec00040478012424a022c00902420002021c08f000100fe0428000807b267400040398406000201ac009059900ce00483888063002444d402fa3760002016d161000100ae8448000805300242ea40279a260002012c6ff0001) (q (ReplayFast.packedGroup 3 0x6c0258001000a002a000c02500021af47074001809618e4001801300020bfa001c003000b150c0154003802a004c7ca80050a0a002400b80c70072009c082804b1f5e01140fa8003005a143408980790656001c7f381d10061002602586bb0d7a002c55a802a800f012c0098025000a3ebc02281f500063e54282803b006200340668040800b012c01280050d761af40058e0e800b0054009804b000a0b9c0108089003e022c06f888511822b6478c80271f2a009400b802b0a86035c03c81a100de0744646803304f6003a001c001000e004c7ca80250a0a050c49185f919190006010802700263e5401286130c2a) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30930 : (runProg 6 (evenMask 217) (s30930,get4 s30930 0) p30930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h95 h107 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,Z5040,Z758,Z758⟩,⟨Z1756,(R Z6551 u28 28),Z1756,Z1756⟩,(R u121 Z2544 121)⟩,⟨⟨(R Z166 u20 20),Z4084,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1025,(R (R Z5183 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1923,Z6858,Z1923,Z1923⟩,Z2825⟩,⟨⟨(R u7 Z339 7),Z4584,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5530,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,Z7076,Z2069,Z2069⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z615,(R Z4841 u76 76),Z615,Z615⟩,⟨(R u126 Z1536 126),Z5784,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z7491 u28 28),Z2336,Z2336⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R (R Z5098 u20 20) u84 84),Z804,Z804⟩,⟨(R u107 Z1796 107),Z6732,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2613⟩,⟨⟨Z263,(R (R Z4160 u20 20) u84 84),Z263,Z263⟩,⟨Z1070,Z5252,Z1070,Z1070⟩,⟨Z1960,Z6894,Z1960,Z1960⟩,(R u57 Z2939 57)⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨Z1235,Z5611,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7152,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3337⟩,⟨⟨Z651,(R Z4885 u76 76),Z651,Z651⟩,⟨Z1644,Z5962,Z1644,Z1644⟩,⟨(R u126 Z2394 126),Z7626,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z5123 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z6758,Z1845,Z1845⟩,(R u52 Z2669 52)⟩,⟨⟨Z294,Z4324,Z294,Z294⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z6936 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1358,Z5680,Z1358,Z1358⟩,⟨Z2187,Z7267,Z2187,Z2187⟩,Z3388⟩,⟨⟨Z686,Z4935,Z686,Z686⟩,⟨(R u65 Z1689 65),(R Z6130 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),(R Z7753 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5151 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,Z2757⟩,⟨⟨(R u71 Z322 71),Z4422,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,Z5468,Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z7038,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z493,(R Z4800 u76 76),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),Z5730,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7377,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),Z4986,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,(R Z6362 u28 28),Z1730,Z1730⟩,(R u108 Z2491 108),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R (R Z5060 u20 20) u84 84),Z774,Z774⟩,⟨Z1760,Z6713,Z1760,Z1760⟩,(R u121 Z2551 121)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4116,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1044,Z5211,Z1044,Z1044⟩,⟨Z1931,Z6869,Z1931,Z1931⟩,Z2864⟩,⟨⟨(R u7 Z343 7),Z4641,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),Z5560,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2079 u120 120),(R Z7097 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3317⟩,⟨⟨Z625,(R Z4845 u76 76),Z625,Z625⟩,⟨(R Z1547 u90 90),Z5821,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2345 u125 125),(R Z7530 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5107 u20 20) u84 84),Z808,Z808⟩,⟨Z1814,Z6741,Z1814,Z1814⟩,Z2630⟩,⟨⟨Z269,(R (R Z4170 u20 20) u84 84),Z269,Z269⟩,⟨Z1075,Z5271,Z1075,Z1075⟩,⟨Z1965,Z6900,Z1965,Z1965⟩,(R u57 Z2943 57)⟩,⟨⟨(R u1 Z398 1),Z4703,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5628,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z7181,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z657,(R Z4899 u76 76),Z657,Z657⟩,⟨Z1651,Z6002,Z1651,Z1651⟩,⟨(R Z2423 u43 43),(R Z7647 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R Z5130 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,Z6773,Z1851,Z1851⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨Z1113,Z5444,Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z6961 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7293,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3422⟩,⟨⟨Z691,Z4960,Z691,Z691⟩,⟨(R u65 Z1698 65),Z6178,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z7777 u95 95),Z2463,Z2463⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5165 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z6822,Z1899,Z1899⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z327 71),Z4451,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5483,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z7053,Z2035,Z2035⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z519 u43 43),(R Z4811 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1469 u30 30),Z5748,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7416,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),Z4995,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6382,Z1740,Z1740⟩,(R u108 Z2498 108),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z782,(R (R Z5067 u20 20) u84 84),Z782,Z782⟩,⟨Z1764,Z6719,Z1764,Z1764⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4136 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5233,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z6886,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z363 71),Z4665,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5582,Z1210,Z1210⟩,⟨Z2083,(R Z7118 u28 28),Z2083,Z2083⟩,Z3321⟩,⟨⟨Z632,(R Z4861 u76 76),Z632,Z632⟩,⟨(R Z1578 u63 63),Z5833,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2380 126),(R (R Z7588 u28 28) u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5111 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6748,Z1822,Z1822⟩,Z2655⟩,⟨⟨Z285,Z4196,Z285,Z285⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨Z1971,Z6909,Z1971,Z1971⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z422 65),(R Z4737 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5641,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7203,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4908 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1655 u95 95),(R Z6062 u28 28),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u107 Z2428 107),(R Z7696 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z882 26),(R (R Z5134 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u108 Z1859 108),Z6785,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2719⟩,⟨⟨(R u7 Z314 7),Z4356,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5449,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z6994 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z473,(R (R (R Z4762 u20 20) u76 76) u84 84),Z473,Z473⟩,⟨(R Z1391 u123 123),Z5694,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2228 107),(R Z7310 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3428⟩,⟨⟨Z699,Z4968,Z699,Z699⟩,⟨(R u65 Z1704 65),Z6271,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R (R Z5170 u20 20) u84 84),Z961,Z961⟩,⟨Z1905,(R Z6841 u28 28),Z1905,Z1905⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z331 71),Z4507,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5490,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),Z7061,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z547,(R Z4824 u76 76),Z547,Z547⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R Z2316 u46 46),(R Z7446 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3498⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z6495 u28 28),Z1746,Z1746⟩,Z2507,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,(R (R Z5092 u20 20) u84 84),Z794,Z794⟩,⟨(R Z1789 u43 43),Z6724,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4146 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5247,Z1060,Z1060⟩,⟨Z1954,Z6890,Z1954,Z1954⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z367 71),Z4674,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5596,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3326⟩,⟨⟨Z646,(R Z4876 u76 76),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z7592 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u65 Z840 65),(R (R Z5119 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1830 52),Z6753,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨Z1103,Z5299,Z1103,Z1103⟩,⟨Z1975,(R Z6922 u28 28),Z1975,Z1975⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z430 65),(R Z4745 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5664,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 Z2166 108),Z7227,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3382⟩,⟨⟨Z682,(R (R Z4914 u20 20) u84 84),Z682,Z682⟩,⟨Z1659,Z6102,Z1659,Z1659⟩,⟨(R u107 Z2438 107),(R Z7742 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z6795,Z1873,Z1873⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 Z318 71),Z4392,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,Z5457,Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R Z7002 u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4772 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5710,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7333 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3441⟩,⟨⟨Z703,Z4981,Z703,Z703⟩,⟨Z1718,Z6322,Z1718,Z1718⟩,(R u108 Z2486 108),Z3690⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z968 u84 84),(R (R Z5176 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R Z6849 u95 95),Z1919,Z1919⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5499,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z7070,Z2052,Z2052⟩,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4834 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),Z5775,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,(R Z7454 u95 95),Z2323,Z2323⟩,Z3505⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R Z6534 u28 28) u95 95),Z1752,Z1752⟩,(R u121 Z2535 121),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,Z5042,Z761,Z761⟩,⟨Z1757,Z6634,Z1757,Z1757⟩,(R u121 Z2547 121)⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4092,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1028,(R (R Z5185 u20 20) u84 84),Z1028,Z1028⟩,⟨Z1924,Z6863,Z1924,Z1924⟩,(R u56 Z2826 56)⟩,⟨⟨(R u7 Z340 7),Z4626,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,Z7077,Z2074,Z2074⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z618,(R Z4842 u76 76),Z618,Z618⟩,⟨(R u126 Z1541 126),Z5817,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z7502 u28 28),Z2339,Z2339⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u76 76),(R (R Z5100 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 Z1799 107),Z6735,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u52 Z2619 52)⟩,⟨⟨Z266,(R (R Z4162 u20 20) u84 84),Z266,Z266⟩,⟨Z1072,Z5256,Z1072,Z1072⟩,⟨Z1961,Z6895,Z1961,Z1961⟩,(R u57 Z2940 57)⟩,⟨⟨Z387,Z4695,Z387,Z387⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5615,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7153,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3351⟩,⟨⟨Z652,(R Z4887 u76 76),Z652,Z652⟩,⟨Z1646,Z5974,Z1646,Z1646⟩,⟨Z2396,(R Z7633 u28 28),Z2396,Z2396⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5125 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),Z6759,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨Z295,Z4325,Z295,Z295⟩,⟨Z1109,Z5437,Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1359,Z5681,Z1359,Z1359⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7273,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3390⟩,⟨⟨Z687,Z4953,Z687,Z687⟩,⟨(R u65 Z1692 65),(R Z6131 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7754 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3651⟩⟩,⟨⟨⟨Z87,(R Z4004 u76 76),Z87,Z87⟩,⟨Z917,(R (R Z5152 u20 20) u84 84),Z917,Z917⟩,⟨Z1894,Z6813,Z1894,Z1894⟩,Z2758⟩,⟨⟨(R u71 Z324 71),Z4424,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z7043 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z514,(R Z4801 u76 76),Z514,Z514⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5736,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7378,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3454⟩,⟨⟨(R u7 Z713 7),Z4987,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z6363 u28 28),Z1734,Z1734⟩,(R u108 Z2493 108),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z777,(R (R Z5062 u20 20) u84 84),Z777,Z777⟩,⟨Z1761,Z6714,Z1761,Z1761⟩,Z2556⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1046,Z5216,Z1046,Z1046⟩,⟨Z1937,Z6875,Z1937,Z1937⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,Z5562,Z1196,Z1196⟩,⟨(R Z2080 u120 120),Z7100,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3318⟩,⟨⟨Z628,(R Z4847 u76 76),Z628,Z628⟩,⟨Z1554,Z5823,Z1554,Z1554⟩,⟨(R Z2346 u125 125),Z7547,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u76 76),(R (R Z5108 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1818,Z6742,Z1818,Z1818⟩,Z2632⟩,⟨⟨Z270,(R (R Z4176 u20 20) u84 84),Z270,Z270⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1966,Z6903,Z1966,Z1966⟩,(R u57 Z2944 57)⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5630,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,Z3357⟩,⟨⟨Z663,(R (R Z4904 u20 20) u84 84),Z663,Z663⟩,⟨Z1652,Z6010,Z1652,Z1652⟩,⟨(R Z2425 u63 63),(R Z7651 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R (R Z5131 u20 20) u84 84),Z859,Z859⟩,⟨(R u108 Z1853 108),Z6774,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u7 Z304 7),Z4340,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5446,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6972 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1381,Z5689,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7297 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3424⟩,⟨⟨Z692,Z4964,Z692,Z692⟩,⟨(R u65 Z1700 65),(R Z6194 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7798,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5166 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1900,(R Z6829 u28 28),Z1900,Z1900⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4472,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5484,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),Z7054,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u107 Z535 107),(R Z4813 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1470 u30 30),Z5761,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z7437,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u7 Z720 7),Z4996,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R Z6410 u28 28),Z1741,Z1741⟩,(R u108 Z2499 108),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R (R Z5068 u20 20) u84 84),Z783,Z783⟩,⟨Z1765,Z6720,Z1765,Z1765⟩,Z2596⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4140 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5235,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),Z6887,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5590,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z7121,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨Z635,(R Z4862 u76 76),Z635,Z635⟩,⟨(R Z1579 u63 63),Z5839,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2382 126),(R Z7589 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z5113 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1824 52),Z6749,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2658⟩,⟨⟨Z287,Z4208,Z287,Z287⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨Z1972,Z6911,Z1972,Z1972⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u65 Z424 65),(R Z4738 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),Z5648,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7204,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4909 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1656 u95 95),(R Z6063 u28 28),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u127 Z2430 127),(R Z7698 u95 95),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z884 26),(R (R Z5136 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u108 Z1862 108),Z6786,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2735⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,Z5450,Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z6995 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z484,(R (R (R Z4763 u20 20) u76 76) u84 84),Z484,Z484⟩,⟨(R (R Z1392 u95 95) u123 123),Z5696,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u107 Z2230 107),Z7313,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3430⟩,⟨⟨Z700,Z4972,Z700,Z700⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,Z2482,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4052 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5172 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1909,(R Z6843 u28 28),Z1909,Z1909⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z332 71),Z4508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5492,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),Z7063,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3245 127)⟩,⟨⟨Z548,(R Z4828 u76 76),Z548,Z548⟩,⟨(R (R Z1495 u95 95) u125 125),Z5769,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2318 u46 46),(R Z7447 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3500⟩,⟨⟨(R u71 Z733 71),Z5010,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z6506,Z1749,Z1749⟩,(R u57 Z2509 57),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,(R (R Z5094 u20 20) u84 84),Z798,Z798⟩,⟨(R Z1790 u43 43),Z6725,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,Z5248,Z1062,Z1062⟩,⟨Z1956,(R Z6891 u28 28),Z1956,Z1956⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z368 71),Z4676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),Z5601,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),(R Z7138 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328⟩,⟨⟨Z647,(R Z4877 u76 76),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5858,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),(R Z7594 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z5120 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z6754 u28 28),Z1831,Z1831⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨Z291,Z4316,Z291,Z291⟩,⟨Z1105,Z5308,Z1105,Z1105⟩,⟨Z1976,Z6925,Z1976,Z1976⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z431 65),(R Z4747 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5666,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),(R Z7252 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3384⟩,⟨⟨Z683,(R (R Z4915 u20 20) u84 84),Z683,Z683⟩,⟨(R u1 Z1663 1),Z6111,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7743 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5146 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,Z6798,Z1874,Z1874⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z319 71),Z4400,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1125,Z5462,Z1125,Z1125⟩,⟨(R u71 Z2016 71),Z7009,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4776 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5715,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7336,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3443⟩,⟨⟨Z704,Z4983,Z704,Z704⟩,⟨Z1723,Z6331,Z1723,Z1723⟩,(R u108 Z2487 108),Z3691⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,⟨Z969,(R (R Z5178 u20 20) u84 84),Z969,Z969⟩,⟨Z1920,(R Z6851 u95 95),Z1920,Z1920⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),Z4564,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5513,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R Z7072 u28 28),Z2057,Z2057⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4836 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5777,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2325,Z7461,Z2325,Z2325⟩,Z3506⟩,⟨⟨(R u71 Z746 71),Z5019,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z6538 u28 28),Z1753,Z1753⟩,(R u121 Z2538 121),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,Z5052,Z770,Z770⟩,⟨Z1758,Z6654,Z1758,Z1758⟩,(R u121 Z2548 121)⟩,⟨⟨(R Z189 u76 76),Z4100,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1030,(R (R Z5188 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1925,Z6864,Z1925,Z1925⟩,Z2838⟩,⟨⟨(R u7 Z341 7),Z4628,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5547,Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z7083,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨Z620,(R Z4843 u76 76),Z620,Z620⟩,⟨(R u126 Z1542 126),Z5818,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),(R Z7512 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),(R (R Z5103 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u107 Z1805 107),(R Z6738 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u52 Z2620 52)⟩,⟨⟨Z267,(R (R Z4164 u20 20) u84 84),Z267,Z267⟩,⟨Z1073,Z5266,Z1073,Z1073⟩,⟨Z1962,Z6896,Z1962,Z1962⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z389 1),Z4701,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5625,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7155,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3352⟩,⟨⟨Z653,(R Z4890 u76 76),Z653,Z653⟩,⟨Z1649,Z5986,Z1649,Z1649⟩,⟨Z2401,(R Z7645 u28 28),Z2401,Z2401⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z5127 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,Z6761,Z1848,Z1848⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨Z296,Z4327,Z296,Z296⟩,⟨Z1110,Z5441,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6941,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1369,Z5682,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7275,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3413⟩,⟨⟨Z689,Z4954,Z689,Z689⟩,⟨(R u65 Z1694 65),Z6138,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7760 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4006 u76 76),Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5153 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z6818,Z1895,Z1895⟩,Z2761⟩,⟨⟨(R u71 Z325 71),Z4432,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5481,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z7046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z515 u43 43),(R Z4805 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R u108 Z2279 108),Z7403,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z4989,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z6370,Z1735,Z1735⟩,Z2495,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,(R (R Z5065 u20 20) u84 84),Z779,Z779⟩,⟨Z1762,Z6715,Z1762,Z1762⟩,Z2560⟩,⟨⟨Z194,(R (R Z4131 u20 20) u84 84),Z194,Z194⟩,⟨Z1049,Z5218,Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),Z6884,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z361 71),Z4644,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1197 56),Z5564,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),Z7107,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3319⟩,⟨⟨Z629,(R Z4852 u76 76),Z629,Z629⟩,⟨Z1574,Z5824,Z1574,Z1574⟩,⟨(R Z2347 u125 125),(R Z7568 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u76 76),(R (R Z5109 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1819,Z6743,Z1819,Z1819⟩,Z2651⟩,⟨⟨Z271,(R (R Z4182 u20 20) u84 84),Z271,Z271⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨Z1968,Z6905,Z1968,Z1968⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z418 65),Z4716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5634,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z7195,Z2145,Z2145⟩,Z3359⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4906 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1653 u95 95),Z6030,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7668,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5132 u20 20) u84 84),Z864,Z864⟩,⟨(R u108 Z1855 108),Z6780,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u52 Z2680 52)⟩,⟨⟨(R u7 Z305 7),Z4344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z5447,Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z6985,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5691,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7300,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3425⟩,⟨⟨Z693,Z4966,Z693,Z693⟩,⟨(R u65 Z1701 65),Z6238,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7803,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z5167 u20 20) u84 84),Z943,Z943⟩,⟨Z1902,Z6832,Z1902,Z1902⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z329 71),Z4505,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5486,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),Z7055,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u107 Z538 107),(R Z4814 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1472 u30 30),Z5762,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,(R (R Z7444 u28 28) u95 95),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u7 Z722 7),Z4998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z6411 u28 28),Z1743,Z1743⟩,Z2500,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,(R (R Z5071 u20 20) u84 84),Z787,Z787⟩,⟨(R Z1787 u43 43),(R Z6721 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2605⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5241,Z1056,Z1056⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u71 Z365 71),Z4667,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),Z5591,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2091 57),(R (R Z7128 u28 28) u95 95),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3323⟩,⟨⟨Z641,(R Z4864 u76 76),Z641,Z641⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z7590 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R (R Z5115 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1825,Z6750,Z1825,Z1825⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨Z288,Z4216,Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),Z5294,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1973,Z6912,Z1973,Z1973⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z427 65),(R Z4739 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5653,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7207,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3376⟩,⟨⟨Z679,(R (R Z4911 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1657 u95 95),Z6074,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7713,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R (R Z5138 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1867 u116 116),Z6788,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u7 Z316 7),Z4380,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,Z5452,Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z6996 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4764 u20 20) u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5700,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u107 Z2233 107),(R Z7322 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3433⟩,⟨⟨Z701,Z4977,Z701,Z701⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,Z2484,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5173 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R Z6845 u28 28),Z1911,Z1911⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z333 71),Z4532,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z7068,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z551,(R Z4830 u76 76),Z551,Z551⟩,⟨(R (R Z1496 u95 95) u125 125),Z5772,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2319 u46 46),(R Z7448 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3501⟩,⟨⟨(R u71 Z736 71),Z5014,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z6514,Z1750,Z1750⟩,(R u57 Z2512 57),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,(R (R Z5096 u20 20) u84 84),Z799,Z799⟩,⟨(R Z1791 u43 43),Z6726,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2611⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4150 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,Z5250,Z1064,Z1064⟩,⟨Z1957,(R Z6892 u95 95),Z1957,Z1957⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4680,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5606,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z7146,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3331⟩,⟨⟨Z649,(R Z4879 u76 76),Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5915 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z7596 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z5121 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1834 52),Z6756,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2665 u123 123)⟩,⟨⟨Z292,Z4321,Z292,Z292⟩,⟨Z1106,Z5423,Z1106,Z1106⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨Z436,(R Z4749 u76 76),Z436,Z436⟩,⟨Z1341,Z5668,Z1341,Z1341⟩,⟨(R u108 Z2175 108),Z7265,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3385⟩,⟨⟨Z684,(R (R Z4916 u20 20) u84 84),Z684,Z684⟩,⟨(R u1 Z1666 1),Z6126,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),(R Z7747 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5149 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,Z6799,Z1876,Z1876⟩,Z2749⟩,⟨⟨(R u71 Z320 71),Z4403,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,Z5466,Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z7017,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z491 u90 90),(R Z4778 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5725,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7357 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3445⟩,⟨⟨Z705,Z4984,Z705,Z705⟩,⟨Z1724,Z6358,Z1724,Z1724⟩,Z2488,Z3692⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4076,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z5179 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1921,Z6856,Z1921,Z1921⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5514,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R Z7073 u95 95),Z2061,Z2061⟩,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z599,(R Z4838 u76 76),Z599,Z599⟩,⟨(R u126 Z1530 126),Z5779,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z7463,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u71 Z749 71),Z5034,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z6542 u28 28),Z1754,Z1754⟩,(R u121 Z2541 121),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R (R Z5059 u20 20) u84 84),Z771,Z771⟩,⟨Z1759,Z6686,Z1759,Z1759⟩,(R u121 Z2550 121)⟩,⟨⟨(R Z190 u84 84),Z4103,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨Z1928,Z6866,Z1928,Z1928⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z342 7),Z4631,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z5549,Z1184,Z1184⟩,⟨Z2078,Z7084,Z2078,Z2078⟩,(R u126 Z3306 126)⟩,⟨⟨Z621,(R Z4844 u76 76),Z621,Z621⟩,⟨(R u126 Z1546 126),Z5819,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u125 125),(R Z7525 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u76 76),(R (R Z5105 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u107 Z1808 107),Z6740,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u52 Z2623 52)⟩,⟨⟨Z268,(R (R Z4168 u20 20) u84 84),Z268,Z268⟩,⟨Z1074,Z5270,Z1074,Z1074⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,(R u57 Z2942 57)⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5626,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z7158,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z654,(R Z4892 u76 76),Z654,Z654⟩,⟨Z1650,(R Z5990 u28 28),Z1650,Z1650⟩,⟨Z2405,(R Z7646 u28 28),Z2405,Z2405⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3903 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z5128 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1849 108),Z6772,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u52 Z2674 52)⟩,⟨⟨Z297,Z4328,Z297,Z297⟩,⟨Z1112,Z5443,Z1112,Z1112⟩,⟨(R u7 Z1990 7),(R Z6949 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z453,(R (R (R Z4756 u20 20) u76 76) u84 84),Z453,Z453⟩,⟨Z1370,Z5683,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7278,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3417⟩,⟨⟨Z690,Z4958,Z690,Z690⟩,⟨(R u65 Z1695 65),Z6142,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z7762 u28 28),Z2454,Z2454⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5155 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z6819 u28 28),Z1897,Z1897⟩,Z2764⟩,⟨⟨(R u71 Z326 71),Z4448,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5482,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z7048,Z2030,Z2030⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z518 u43 43),(R Z4807 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨(R u108 Z2280 108),(R Z7413 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),Z4994,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z6374,Z1738,Z1738⟩,(R u108 Z2497 108),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,(R (R Z5066 u20 20) u84 84),Z780,Z780⟩,⟨Z1763,Z6717,Z1763,Z1763⟩,(R u52 Z2576 52)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),Z6885,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z362 71),Z4655,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5570,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2082 u120 120),(R Z7108 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3320⟩,⟨⟨Z631,(R Z4857 u76 76),Z631,Z631⟩,⟨(R Z1577 u63 63),Z5826,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),(R Z7578 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5110 u20 20) u84 84),Z811,Z811⟩,⟨(R u52 Z1821 52),Z6745,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2652⟩,⟨⟨Z272,(R (R Z4184 u20 20) u84 84),Z272,Z272⟩,⟨Z1079,Z5286,Z1079,Z1079⟩,⟨Z1969,Z6906,Z1969,Z1969⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7197,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4907 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1654 u95 95),Z6046,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7692 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z869 26),(R (R Z5133 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1857,(R Z6783 u28 28),Z1857,Z1857⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨(R u7 Z306 7),Z4351,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z5448,Z1116,Z1116⟩,⟨(R u7 Z1996 7),(R Z6993 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨Z462,(R (R (R Z4761 u20 20) u76 76) u84 84),Z462,Z462⟩,⟨(R (R Z1390 u95 95) u123 123),Z5693,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u107 Z2226 107),Z7302,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3427⟩,⟨⟨Z695,Z4967,Z695,Z695⟩,⟨(R u65 Z1703 65),Z6266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7826,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z5168 u20 20) u84 84),Z958,Z958⟩,⟨Z1903,(R Z6840 u28 28),Z1903,Z1903⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z330 71),Z4506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5488,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z7058 u28 28),Z2041,Z2041⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z540 u76 76),(R Z4819 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1481,Z5764,Z1481,Z1481⟩,⟨Z2313,(R Z7445 u28 28),Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z6494 u28 28),Z1744,Z1744⟩,Z2504,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,(R (R Z5090 u20 20) u84 84),Z788,Z788⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,(R Z2607 u116 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4144 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z5245,Z1058,Z1058⟩,⟨Z1952,Z6889,Z1952,Z1952⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5594,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R Z7131 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3324⟩,⟨⟨Z644,(R Z4866 u76 76),Z644,Z644⟩,⟨Z1614,Z5848,Z1614,Z1614⟩,⟨(R u126 Z2386 126),(R Z7591 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5117 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1828 52),Z6751,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨Z289,Z4232,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5296,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1974,Z6918,Z1974,Z1974⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z428 65),(R Z4744 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5661,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R Z7217 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3380⟩,⟨⟨Z680,(R (R Z4913 u20 20) u84 84),Z680,Z680⟩,⟨Z1658,Z6082,Z1658,Z1658⟩,⟨(R u127 Z2437 127),(R Z7741 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R (R Z5140 u20 20) u84 84),Z909,Z909⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,(R Z2741 u54 54)⟩,⟨⟨(R u7 Z317 7),Z4384,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1123,Z5456,Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R Z7000 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1427,Z5703,Z1427,Z1427⟩,⟨(R (R u107 Z2241 107) u123 123),Z7325,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3437⟩,⟨⟨Z702,Z4979,Z702,Z702⟩,⟨Z1717,(R Z6311 u28 28),Z1717,Z1717⟩,(R u108 Z2485 108),Z3689⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,⟨(R Z967 u84 84),(R (R Z5174 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,(R Z6847 u28 28),Z1914,Z1914⟩,(R u126 Z2807 126)⟩,⟨⟨Z334,Z4535,Z334,Z334⟩,⟨(R u7 Z1149 7),Z5495,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z7069,Z2048,Z2048⟩,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z557,(R Z4832 u76 76),Z557,Z557⟩,⟨(R (R Z1497 u95 95) u125 125),Z5774,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2320 u46 46),(R Z7450 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),Z5015,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z6530,Z1751,Z1751⟩,(R u57 Z2518 57),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R (R Z5097 u20 20) u84 84),Z800,Z800⟩,⟨(R u107 Z1793 107),Z6731,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R Z2612 u116 116)⟩,⟨⟨Z247,(R (R Z4152 u20 20) u84 84),Z247,Z247⟩,⟨Z1067,Z5251,Z1067,Z1067⟩,⟨Z1959,Z6893,Z1959,Z1959⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z370 71),Z4686,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5610,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z7147,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3335⟩,⟨⟨Z650,(R Z4881 u76 76),Z650,Z650⟩,⟨Z1643,Z5958,Z1643,Z1643⟩,⟨(R u126 Z2393 126),Z7613,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z5122 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1837 52),Z6757,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨Z293,Z4323,Z293,Z293⟩,⟨Z1107,Z5425,Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z6932,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z440,(R (R (R Z4751 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1352,Z5670,Z1352,Z1352⟩,⟨(R u108 Z2177 108),Z7266,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3386⟩,⟨⟨Z685,(R (R Z4919 u20 20) u84 84),Z685,Z685⟩,⟨(R u1 Z1672 1),Z6127,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),(R Z7749 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u90 90),(R (R Z5150 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,(R Z6808 u28 28),Z1879,Z1879⟩,Z2755⟩,⟨⟨(R u71 Z321 71),Z4408,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,Z5467,Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z7037,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4782 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5728,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7370,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3446⟩,⟨⟨(R u7 Z707 7),Z4985,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z6359,Z1729,Z1729⟩,Z2489,Z3696⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4082,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1024,(R (R Z5181 u20 20) u84 84),Z1024,Z1024⟩,⟨Z1922,Z6857,Z1922,Z1922⟩,(R Z2821 u120 120)⟩,⟨⟨(R u7 Z338 7),Z4581,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5519,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z7075,Z2067,Z2067⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z609,(R Z4839 u76 76),Z609,Z609⟩,⟨(R u126 Z1535 126),Z5781,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z7469,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R Z754 u95 95),Z5038,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1755,(R Z6550 u28 28),Z1755,Z1755⟩,(R u121 Z2542 121),Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30930 ok30930)
