import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 101164197216264) (lf 90117)) (node (lf 6778331173) (lf 1144037459110920203) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 1116994970222805046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 1130496974085505032) (lf 1941709) (lf 1941709))) (node (node (lf 7379382255801213173892) (lf 774702701744422923) (lf 891789697402585100) (lf 7379382255801213173892)) (node (lf 103915728511147) (lf 981868287690801176) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 8486403096093294919738) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 1130493676490096662) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 109955995058183) (lf 855785094605422618) (lf 1812111379)) (node (lf 34638576050203) (lf 136347495350312) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1035953265466703936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 1130507971483648042) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 954873081225707592) (lf 1071961177267748926) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 1026915279751790636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971973) (lf 9371981929517390020684) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457325) (lf 6124949611188743929864) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3457383) (lf 8191246156226359771144) (lf 1138823)) (node (lf 56628540203047) (lf 136347495776267) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344237589254090412032012) (lf 109958276907062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718415) (lf 1103463281961631756) (lf 17114718415) (lf 17114718415))) (node (node (lf 5167489029) (lf 83572212711448) (lf 828752501322055700) (lf 5167489029)) (node (lf 8707709976289488437388) (lf 7822338305145354944536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023647) (lf 9371927876426256826426) (lf 2023647) (lf 2023647)) (node (lf 1007675) (lf 1130494776270176282) (lf 1007675) (lf 1007675))) (node (node (lf 172051) (lf 139647305891894) (lf 855785095276511268) (lf 172051)) (node (lf 9224227824150620029082) (lf 136347495432232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 9150503904843137646664) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 134703329247300) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 981896878281670732) (lf 891820483728162884) (lf 1302559)) (node (lf 8412670172896167502018) (lf 8043681230626878980140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 1026937270387376212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 666607518621007880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 26940786647049) (lf 1116976278524985368) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1008926169741606966) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 1130514566540247052) (lf 1007699) (lf 1007699))) (node (node (lf 647179) (lf 123154362794024) (lf 7305793440084505690132) (lf 647179)) (node (lf 11215841098488869093392) (lf 9150566928849641881624) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1646745) (lf 981894675969933376) (lf 1646745) (lf 1646745)) (node (lf 2007277) (lf 1130500274499485732) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 102263910383674) (lf 101166210482214) (lf 30238650343447)) (node (lf 96114251522628260181950494) (lf 1117004865827602472) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 1008916274808094792) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 138001460822078) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 1026937269984591883) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 8412670155297269645356) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 9150612001129799385178) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 693629116385280008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3473789) (lf 693631313797922828) (lf 188423)) (node (lf 837764100167843978) (lf 1026904284635512856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 1144050653250650166) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056403) (lf 1103478675661520916) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 855785094336987158) (lf 1140957193)) (node (lf 20669825044) (lf 94561624227880) (lf 20669825044) (lf 20669825044)) (node (lf 51133398212635) (lf 1026937269984591936) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 137999715991588) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462613) (lf 125353386082368) (lf 909820588586516522) (lf 101715094462613)) (node (lf 6644392003) (lf 1144037459110920232) (lf 6644392003) (lf 6644392003)) (node (lf 6510338129) (lf 9150539935839179931724) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 134703731048522) (lf 3309861) (lf 3309861))) (node (node (lf 3422904355) (lf 119853881704459) (lf 3422904355) (lf 3422904355)) (node (lf 13490495625) (lf 9150611975841031946284) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 9372063005305799114848) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211601) (lf 8191102041038283653128) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 7453340364479616499720) (lf 155659)) (node (lf 125905692565667) (lf 125351439925259) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 119852807749686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 1130507969201946632) (lf 15906480301) (lf 15906480301))) (node (node (lf 900803498022609028) (lf 83567178874891) (lf 76972793921548) (lf 900803498022609028)) (node (lf 103915460059277) (lf 83569997774872) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 8265060181606887161914) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 134702523662358) (lf 2089207) (lf 2089207))) (node (node (lf 5570256915) (lf 112159514787894) (lf 8191210137324945391642) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 1008908577555300392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 126450951569472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 138000118448170) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 1035937874518523976) (lf 999906881764573252) (lf 981871590588432522)) (node (lf 117111747289283) (lf 8264979109117012951084) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422340206660) (lf 8265123246295321624660) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211569) (lf 7305541231908302716936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3309929) (lf 8191264170624869285896) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1144050653250650123) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 1008918473160097846) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936113) (lf 1103466580496564236) (lf 17248936113) (lf 17248936113))) (node (node (lf 112709673787525) (lf 1143997877296545816) (lf 828753600833699860) (lf 112709673787525)) (node (lf 7449485359) (lf 918817893981454360) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 9150593969139103825978) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 138001058578458) (lf 1007725) (lf 1007725))) (node (node (lf 172037) (lf 918836587893719098) (lf 8191237164420267802660) (lf 172037)) (node (lf 12685107373) (lf 981894675969933352) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 8486457146985404858440) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 138002266783818) (lf 3326221) (lf 3326221))) (node (node (lf 778271) (lf 1035940071326973963) (lf 107759119499332) (lf 778271)) (node (lf 8412670172895966150788) (lf 900814490588217388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 9150621005030519259220) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440955) (lf 7010438362724686807048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 8191020978444014092300) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 7379472332187444281368) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 1144034160575987766) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130525561656688652) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 125353654517800) (lf 891794097059708948) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1008889886529028120) (lf 1466419) (lf 1466419)) (node (lf 15101239449) (lf 109958276907072) (lf 15101239449) (lf 15101239449)) (node (lf 1941693) (lf 1130507971080994852) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 1144016569262653498) (lf 7305793449980110340134) (lf 10256632915856606773254)) (node (lf 139650796044446) (lf 1035944469373550632) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101321375) (lf 1026930673317609544) (lf 15101321375) (lf 15101321375)) (node (lf 3326235) (lf 134703328395332) (lf 3326235) (lf 3326235))) (node (node (lf 204817) (lf 1035944471856726100) (lf 204817) (lf 204817)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1117012562409242714) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 828752500516749320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3383707) (lf 8191093036038052151308) (lf 1237127)) (node (lf 102266058326154) (lf 837753097870065688) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396644407632502292496) (lf 981886979388473402) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 1103486372243030036) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 1026915279751708683) (lf 7305793441184017317910) (lf 139273)) (node (lf 65425170161703) (lf 1008900880973791272) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 1144030862041055296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099734106302) (lf 134702523793446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416393367) (lf 126450682822667) (lf 101166881767472) (lf 12416393367)) (node (lf 15235326147) (lf 1144039658134208552) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668572) (lf 9150566957436944203852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 1130534361910591562) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1116987273641803820) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 1144039658134257764) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277139) (lf 7010528434717234380808) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 8781505937789120135176) (lf 548883)) (node (lf 1026915284114751620) (lf 1144039659006836836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 7114063926) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1130514566271811592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 918817896196046872) (lf 8191029990041315360788) (lf 352267)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531274456545656852) (lf 8412670162993851039802) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 206716307161192) (lf 1130512368188047382) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 119852807667723) (lf 8191264180520473935898) (lf 14161191059)) (node (lf 105016045559963) (lf 109955995140136) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 139646433312832) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1130507971886301232) (lf 3449251) (lf 3449251))) (node (node (lf 221205) (lf 109958276907019) (lf 111063023091786) (lf 221205)) (node (lf 125907840344261) (lf 1008900880973955116) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 9150566961834990714964) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 630578721601978376) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3457387) (lf 5534689831825006821388) (lf 1597587)) (node (lf 15436406918) (lf 900803493189976088) (lf 15436406918) (lf 15436406918)) (node (lf 990904631520952460) (lf 1144026463994478646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753462198448) (lf 1130494775330652172) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 918813498284261508) (lf 102263909990440) (lf 855785094202769428) (lf 918813498284261508)) (node (lf 4228243495) (lf 8265096191712208519192) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 9371972912422530613306) (lf 1843413) (lf 1843413)) (node (lf 2105595) (lf 1130514567479771162) (lf 2105595) (lf 2105595))) (node (node (lf 83572884127876) (lf 1008908577555300359) (lf 828755801064947750) (lf 83572884127876)) (node (lf 69823350956091) (lf 109958276907048) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 8265123239698251857992) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 138003608961118) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1117004867103031372) (lf 108858631127110) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 8265060173910305767468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 9372062998708729348180) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244351) (lf 8191029983444245594120) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 6051225687487578062860) (lf 10000375941)) (node (lf 58827831877675) (lf 774702705905336344) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1144037459110920246) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 1130534357749841932) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 7113867275) (lf 909808495569223700) (lf 1695889)) (node (lf 3959873587) (lf 1026904285038542872) (lf 3959873587) (lf 3959873587)) (node (lf 15101141145) (lf 1008918473160097856) (lf 15101141145) (lf 15101141145)) (node (lf 69826975227999) (lf 1130512369127571492) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10671546515) (lf 112159514787904) (lf 8781559997477323096102) (lf 10671546515)) (node (lf 175926223028272) (lf 1008926169741606952) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587355) (lf 9150620998433449492552) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 1130534361507938372) (lf 3490077) (lf 3490077))) (node (node (lf 794641) (lf 1117009264881107028) (lf 794641) (lf 794641)) (node (lf 57729259986953) (lf 9150566939844758159404) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 1026943867457142880) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 738665112659066888) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 7453250294686092181516) (lf 40134926082057)) (node (lf 59926672416811) (lf 8264979098121896673304) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 102261695447098) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1130512368053829652) (lf 2007253) (lf 2007253))) (node (node (lf 663569) (lf 94565113888779) (lf 6272631660065350516762) (lf 663569)) (node (lf 11437512780695877238806) (lf 102258474139688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825607806998102042) (lf 119853881704512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067257) (lf 1130514568285077542) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393353) (lf 9329000512) (lf 891809488611885104) (lf 12416393353)) (node (lf 14161633475) (lf 136347495776296) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1008918473831350348) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 138004682096720) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 1035951066443415563) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 900822184887795766) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 1144050653250650218) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 765686708812726280) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 882780300735184904) (lf 1138821)) (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 954873077803057206) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538449985582) (lf 1130525561388253192) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 828747003763834900) (lf 1400971)) (node (lf 8707709976289488486564) (lf 8486403077401597247512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827027) (lf 8265123232001670463546) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 137998776467478) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 126450682740747) (lf 828755800930730020) (lf 12013756563)) (node (lf 105015911276699) (lf 123151745286184) (lf 105015911276699) (lf 105015911276699)) (node (lf 794717) (lf 8265060189303468556360) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 138000521297968) (lf 3211529) (lf 3211529))) (node (node (lf 172045) (lf 1144024265844047944) (lf 7453376422963449479230) (lf 172045)) (node (lf 125908377247941) (lf 1116987273641459756) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1008922871877861460) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 7231790284410349322248) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3309935) (lf 6272559594774731063308) (lf 872488965)) (node (lf 57727112241189) (lf 1008889885857480728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 1035944469373550646) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 1130507969470382092) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 109960491499560) (lf 999900282278887444) (lf 139275)) (node (lf 35737416622125) (lf 9150539907251877609496) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843401) (lf 1144016568390074426) (lf 1843401) (lf 1843401)) (node (lf 2105589) (lf 1130534358689366042) (lf 2105589) (lf 2105589))) (node (node (lf 116558232961156) (lf 1026922978950807610) (lf 855785095410728998) (lf 116558232961156)) (node (lf 69823216705591) (lf 1008918473160097832) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 9150566955237920948296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 1130512370872401982) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1008922873824018516) (lf 12819095707) (lf 12819095707)) (node (lf 13893181639) (lf 9150503889449974857772) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846502) (lf 9150593986731289870426) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375425) (lf 7010456377123196321800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 7010456379322219577356) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 900803493190090776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1144039658134208566) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 738671711003901972) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 139647305891880) (lf 1071938082557460500) (lf 1695879)) (node (lf 3422855189) (lf 9371981900930087698456) (lf 3422855189) (lf 3422855189)) (node (lf 1794139) (lf 1117004865827602496) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 137999715794980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 13745439023113) (lf 119856096297024) (lf 7453367404769078444074) (lf 13745439023113)) (node (lf 5570601027) (lf 1026943867054456872) (lf 5570601027) (lf 5570601027)) (node (lf 17114587343) (lf 8265096220299510841420) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 1130525565549002822) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 1008926172627337306) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 9150593961442522431532) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757367775272) (lf 9150621011627589025888) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457357) (lf 7231871349203642138632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014209030) (lf 125353386082315) (lf 855785093665898508) (lf 79791760605869320014209030)) (node (lf 11068532859376786292772) (lf 9371783742546483036184) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 7822320309438543102010) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1103503964429336596) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 102263909990454) (lf 7231889373497756303386) (lf 11879456905)) (node (lf 16644513944) (lf 123151745204264) (lf 16644513944) (lf 16644513944)) (node (lf 121510733373595) (lf 1035951066443415616) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 1130534359494672422) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107127827) (lf 136348770959424) (lf 909831590682116158) (lf 6107127827)) (node (lf 46734412161093) (lf 94562295398444) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 9150611993433217990732) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 5460866824533992112136) (lf 3326251) (lf 3326251))) (node (node (lf 2751766563) (lf 1117015861950873696) (lf 2751766563) (lf 2751766563)) (node (lf 99740291233317385788735498) (lf 1008908577555300406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 1130485978969063432) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 7305703361494888349704) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 101164197412872) (lf 155653)) (node (lf 6778363941) (lf 1144037459983581280) (lf 6778363941) (lf 6778363941)) (node (lf 927853687049044106) (lf 109955995140150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941677) (lf 1130500272620437512) (lf 1941677) (lf 1941677))) (node (node (lf 900799099506311300) (lf 83566507786251) (lf 891789699013197836) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1008889885857677336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 900822187169611834) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 1130494776001740822) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 109960223064118) (lf 882806692369694746) (lf 5570207763)) (node (lf 32439015923739) (lf 139646432886824) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 125351439925312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 1130511270018580522) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 954873081494143048) (lf 891820490707484740) (lf 120409073901723)) (node (lf 97926681115943860034904068) (lf 94565113970732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 59930430971941) (lf 1117004865827848268) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506477) (lf 6272523563778688778248) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3178857) (lf 891787499989942280) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 136348770959466) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 1117002666804314166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452495) (lf 666609718919331852) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5167751181) (lf 1116976279532273688) (lf 7010501419716539875348) (lf 5167751181)) (node (lf 3288719403) (lf 8265060162915189489688) (lf 3288719403) (lf 3288719403)) (node (lf 1826967) (lf 8412724206189379584058) (lf 1826967) (lf 1826967)) (node (lf 2089211) (lf 1130496975293464602) (lf 2089211) (lf 2089211))) (node (node (lf 204821) (lf 102258876825611) (lf 909828290805055524) (lf 204821)) (node (lf 9224227824150619963546) (lf 139646432968744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 8043735289215570313288) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 134703463465030) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 1008918473160097803) (lf 8191246189211708604484) (lf 253979)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 9150611997831264501844) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 6124994647185017716744) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 7305577262904345001996) (lf 4630618117)) (node (lf 57727649128485) (lf 1143997876691861528) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 1026940568519524406) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 134699570298892) (lf 1007667) (lf 1007667))) (node (node (lf 385031) (lf 123151745089547) (lf 8191237155624174780436) (lf 385031)) (node (lf 11215908654132681310224) (lf 9371927857734559154200) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2039961) (lf 1008916274136809536) (lf 2039961) (lf 2039961)) (node (lf 2007261) (lf 134702523777060) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 1116994970222805003) (lf 999900283486847014) (lf 84022336846697872777953286)) (node (lf 140200551866527) (lf 981901273039798312) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 9150593976835685220424) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 1130534361105285182) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459926) (lf 1026937272601968724) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 8486457131592242069548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 9371972930014716657754) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 6125057697579801018376) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3506557) (lf 6272631652368769122316) (lf 319495)) (node (lf 94569476931722) (lf 1035911484024471576) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750363153) (lf 900822184887844922) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 134702523645972) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 954857684640038923) (lf 909828289865531414) (lf 139277)) (node (lf 34638307680295) (lf 900814488306286632) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 1035944469373550656) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388927) (lf 1130534359360454692) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268893333) (lf 125351036977163) (lf 8191264189316566958122) (lf 10268893333)) (node (lf 13356277955) (lf 1035953265466703912) (lf 13356277955) (lf 13356277955)) (node (lf 6510321745) (lf 9371900864724097204300) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 138002265931850) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 119856096428122) (lf 6644129827) (lf 6644129827)) (node (lf 110514207752328) (lf 9371972904725949218860) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076604459) (lf 9150621013826612281444) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244369) (lf 747672311913824264) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 855758701360300040) (lf 286731)) (node (lf 125905692565637) (lf 125353654567012) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 123151745286198) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1103489669972656136) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 900803497418096664) (lf 5682272796012252938260) (lf 1138699)) (node (lf 103915728511141) (lf 1116976278525181976) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456545771588) (lf 9150503897146556252218) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023655) (lf 138001058545686) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 116557292929078) (lf 882790196339834906) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 102261695397928) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1117019159478976576) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1130525563669954602) (lf 3326211) (lf 3326211))) (node (node (lf 981886983952621706) (lf 1035937872303685643) (lf 107764488405060) (lf 981886983952621706)) (node (lf 125907840311491) (lf 900814488306450476) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568226422340206628) (lf 8412697198885266473044) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244337) (lf 7453115184498247565320) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3359083) (lf 909801898499457032) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1144050654123114616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1026932871938015286) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819116) (lf 1130488178260787212) (lf 17181819116) (lf 17181819116))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 8781397857995132813332) (lf 112711552868493)) (node (lf 3154468903) (lf 9150503878454858579992) (lf 3154468903) (lf 3154468903)) (node (lf 16577716423) (lf 9371954898024021098554) (lf 16577716423) (lf 16577716423)) (node (lf 1007709) (lf 1130507970409906202) (lf 1007709) (lf 1007709))) (node (node (lf 696341) (lf 954865381221548043) (lf 891802891542118436) (lf 696341)) (node (lf 12685099180) (lf 1008916274136809512) (lf 12685099180) (lf 12685099180)) (node (lf 14832804045) (lf 954873079279550536) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 16443179088) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1035940073810214988) (lf 999906876395864132) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 9150485875051465343020) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 9371981933915436531796) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 7305586267904576503816) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 666609717644263436) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 7822194189957278826520) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989319) (lf 1026943867054456886) (lf 6375989319) (lf 6375989319)) (node (lf 13651140118577370775602) (lf 134699570495500) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187979) (lf 126452897726504) (lf 8781541973183208931348) (lf 1187979)) (node (lf 450611) (lf 9150593950447406153752) (lf 450611) (lf 450611)) (node (lf 14295834777) (lf 1117002666804314176) (lf 14295834777) (lf 14295834777)) (node (lf 1810621) (lf 1103489671851704356) (lf 1810621) (lf 1810621))) (node (node (lf 87421443301523) (lf 109960223064128) (lf 7453376409769309945894) (lf 87421443301523)) (node (lf 17047216286) (lf 116555346772008) (lf 17047216286) (lf 17047216286)) (node (lf 140202833862863) (lf 9150611991234194735176) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 138001863278660) (lf 3375389) (lf 3375389))) (node (node (lf 532505) (lf 116557293109332) (lf 532505) (lf 532505)) (node (lf 40136939708425) (lf 8265123224305089069100) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 1144034160576118874) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 7305649318299359805448) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3408255) (lf 828753600296828940) (lf 1368199)) (node (lf 1417261) (lf 7379535382582227583000) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1008908577555349562) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 1130507970007253012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 891795194960723990) (lf 3288473609)) (node (lf 65425170161687) (lf 1026915279751708712) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961242) (lf 1008926169741606976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099733975230) (lf 138001058676774) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094446217) (lf 126453166161984) (lf 7305766433879904206896) (lf 101715094446217)) (node (lf 13624729795) (lf 126450951569448) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 9371927886321861476428) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 138003608223824) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 1026943869403299936) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 1144008871808679980) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261412394) (lf 9372063007504822370404) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342675) (lf 7231889363602151653384) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 7305793433487435923464) (lf 548899)) (node (lf 125355399856260) (lf 126450951569419) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 136347495432246) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 134699301863432) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 954846692946640920) (lf 6051225691885624573972) (lf 614411)) (node (lf 103915460010125) (lf 8043681219631762702360) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 954865382698156090) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 1130514567211335702) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 119856096297014) (lf 828753601907441700) (lf 10403111059)) (node (lf 103916399648923) (lf 112155286831144) (lf 103916399648923) (lf 103916399648923)) (node (lf 761947) (lf 1144050653250650176) (lf 761947) (lf 761947)) (node (lf 3547567) (lf 1130512369932877872) (lf 3547567) (lf 3547567))) (node (node (lf 221197) (lf 1117002667811340360) (lf 12348883024) (lf 221197)) (node (lf 112713432342661) (lf 1026915279751872556) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099008066820260036) (lf 9371927890719907987540) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391797) (lf 5682263782215928414216) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3506539) (lf 5682263784414951669772) (lf 1597603)) (node (lf 126455045701766) (lf 918817891967893528) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062962225558880396) (lf 981901273039798326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17181819056) (lf 1130496974353940492) (lf 17181819056) (lf 17181819056))) (node (node (lf 7527046280383705464964) (lf 9060220968) (lf 891813891221798932) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8412670144302153367576) (lf 7449468967) (lf 7449468967)) (node (lf 1745097) (lf 1035930175990972474) (lf 1745097) (lf 1745097)) (node (lf 2056429) (lf 137999044706330) (lf 2056429) (lf 2056429))) (node (node (lf 954846693886673028) (lf 1008908577555300363) (lf 7453250308979743342630) (lf 954846693886673028)) (node (lf 69823350956087) (lf 1117002666804314152) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 8412697192288196706376) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 16443179112) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1144026463994478603) (lf 999907975907491910) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 8412634126500250615852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 8412724223781565628506) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 675614717875765256) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 6125012663782550487052) (lf 11074117765)) (node (lf 58827831894059) (lf 9150359763266782461976) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1035953265466703926) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130485979774369812) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 9329000488) (lf 81370840432660) (lf 1302667)) (node (lf 12550824099) (lf 9150611964845915668504) (lf 12550824099) (lf 12550824099)) (node (lf 16711950489) (lf 1026932871938015296) (lf 16711950489) (lf 16711950489)) (node (lf 69826975227967) (lf 1103492970386636836) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 711652314142883974) (lf 116553870213131) (lf 91266445082662) (lf 711652314142883974)) (node (lf 1597507) (lf 119853881704488) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 1117002666804592712) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 1130514570432561222) (lf 3522845) (lf 3522845))) (node (node (lf 794689) (lf 1117009263874179083) (lf 794689) (lf 794689)) (node (lf 57729796874309) (lf 8412724198492798189612) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 9150612004428334268512) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342667) (lf 6272640657369000624136) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943604235) (lf 8191120057635816423436) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 8412553050711841521688) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404363979179180050) (lf 1116994970222854202) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023543) (lf 1130514567077117972) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 94567328989228) (lf 828753601236353050) (lf 5436219409)) (node (lf 1515672) (lf 4295409704) (lf 1515672) (lf 1515672)) (node (lf 122610379350219) (lf 1117012562409111616) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105599) (lf 137999850012710) (lf 2105599) (lf 2105599))) (node (node (lf 828746454143238280) (lf 136347495432199) (lf 891809490222497840) (lf 828746454143238280)) (node (lf 15235375299) (lf 139646433312808) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 9150593979034708475980) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 138003608305758) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 123154362876000) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 918836583665713206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 1130480481410842632) (lf 7315742821) (lf 7315742821)) (node (lf 3473749) (lf 8191120055436793167880) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8781532959386884407304) (lf 1204357)) (node (lf 30239321546787) (lf 1144040757645852683) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 1008916274136809526) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 134699302060040) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1663115) (lf 1008889885857349643) (lf 7010456383720266088468) (lf 1663115)) (node (lf 8707655931444491223180) (lf 900803495471939608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728711) (lf 8412697184591615311930) (lf 1728711) (lf 1728711)) (node (lf 1040507) (lf 1130534358420930582) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 126453166161974) (lf 7453250307880231714852) (lf 14161240211)) (node (lf 105015911211163) (lf 125351036977192) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 8412634141893413404744) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 1130534360165761072) (lf 3227913) (lf 3227913))) (node (node (lf 761877) (lf 954875280248963148) (lf 891817185193279550) (lf 761877)) (node (lf 117111747289221) (lf 1144008871808335916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 9150593983432754987092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522869) (lf 7305577260705321746440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 6493920523659648335884) (lf 1409359877)) (node (lf 26940786663433) (lf 1026904284635398168) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 116555346772022) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103489670241091596) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 112159514787880) (lf 101165002719252) (lf 385041)) (node (lf 35737416622121) (lf 9371900836136794882072) (lf 35737416622121) (lf 35737416622121)) (node (lf 2040033) (lf 9372062984415078187066) (lf 2040033) (lf 2040033)) (node (lf 2105581) (lf 1103473179177041956) (lf 2105581) (lf 2105581))) (node (node (lf 116558434312324) (lf 1035930175722176523) (lf 882806693175001126) (lf 116558434312324)) (node (lf 69823216705583) (lf 1026932871938015272) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 9371927884122838220872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 1130514569895690302) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 1008922871206674443) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 9371864818334892130348) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 9371954915616207143002) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408193) (lf 7305604282303086018568) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 7231817308207136849932) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 918817891968008216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1144040757645852726) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1103473178103300116) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 94562295316491) (lf 7010456384819777716246) (lf 1695903)) (node (lf 20669939748) (lf 1116976278525526040) (lf 20669939748) (lf 20669939748)) (node (lf 52233044189211) (lf 1144026463994478656) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 1103503965503078436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910025) (lf 123151745286151) (lf 7453376411968333201450) (lf 1677910025)) (node (lf 5033746499) (lf 1035951066443415592) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 8412670172889455689804) (lf 17114587295) (lf 17114587295)) (node (lf 3326241) (lf 134703462809670) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 9371954890327439704108) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084331) (lf 9371981940512506298464) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490125) (lf 7305658325498614562824) (lf 3490125) (lf 3490125)))) (node (node (node (lf 84122371432581) (lf 9060565003) (lf 882806691430170636) (lf 84122371432581)) (node (lf 11068532857727317475340) (lf 900803493190172696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 8043681238323460374586) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130525562193559572) (lf 8523800679) (lf 8523800679))) (node (node (lf 96766755176584) (lf 9060220982) (lf 7305676349792728727578) (lf 96766755176584)) (node (lf 16644513944) (lf 125351036895272) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066955) (lf 123152416636992) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 1130500274902138922) (lf 2105569) (lf 2105569))) (node (node (lf 6107389979) (lf 139646432968715) (lf 104465953325118) (lf 6107389979)) (node (lf 55530505183301) (lf 900814488306368556) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 9371972922318135263308) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 5534653800828964536328) (lf 3375405) (lf 3375405))) (node (node (lf 6778298403) (lf 1117015860944044043) (lf 6778298403) (lf 6778298403)) (node (lf 113813212455107) (lf 1026922976333217846) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 1130488177992351752) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 855785093397463048) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 7231979435594699227144) (lf 286725)) (node (lf 6778298373) (lf 1035953265466703883) (lf 6778298373) (lf 6778298373)) (node (lf 981897982156300426) (lf 112155286831158) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676941) (lf 134702523547656) (lf 15906676941) (lf 15906676941))) (node (node (lf 900803497552822404) (lf 83567178874887) (lf 909804097522712588) (lf 900803497552822404)) (node (lf 103915460059301) (lf 1026904284635594776) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 9150485882748046737466) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1130496975025029142) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 109955995058187) (lf 909828290133966874) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 102258876825640) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 1117018059967332416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 1130512369530224682) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 981894679258415176) (lf 909834889216999492) (lf 120409073868947)) (node (lf 112713432342723) (lf 1116987273641377836) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 1144026463994724428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 6493884492663606050824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3211625) (lf 8781541966586139164680) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 139646433312779) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 1144024264971190326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630414) (lf 1130484879725854732) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 81000834017446539126980612) (lf 1116976278524854283) (lf 8191093040436098662420) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8412634115505134338072) (lf 3288719399) (lf 3288719399)) (node (lf 2023623) (lf 8486511182484352008250) (lf 2023623) (lf 2023623)) (node (lf 2056411) (lf 1130500273828397082) (lf 2056411) (lf 2056411))) (node (node (lf 5704458261) (lf 102263910039610) (lf 101166076461092) (lf 5704458261)) (node (lf 9224218816401005428890) (lf 918844280247222312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 8265096218100487585864) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 138001998348358) (lf 3195149) (lf 3195149))) (node (node (lf 253975) (lf 1008918476045942860) (lf 891820485338775620) (lf 253975)) (node (lf 8412634141899923931268) (lf 8412616112101741101100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 9371972926716181774420) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 6272568599774962565128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7453151215494289850380) (lf 2483200005)) (node (lf 57727112224777) (lf 774702702415675416) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1035947767908483126) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 137998105182220) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 123154631229480) (lf 882786897804951572) (lf 385055)) (node (lf 11879686289) (lf 8412724187497681911832) (lf 11879686289) (lf 11879686289)) (node (lf 15101239497) (lf 1026930672914726976) (lf 15101239497) (lf 15101239497)) (node (lf 2007229) (lf 101166076616740) (lf 2007229) (lf 2007229))) (node (node (lf 10256524826167014998022) (lf 1116994971498381370) (lf 101166210678822) (lf 10256524826167014998022)) (node (lf 12819316894) (lf 1008922871206674472) (lf 12819316894) (lf 12819316894)) (node (lf 15101321423) (lf 9371954905720602493000) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 1103490773510832196) (lf 3244315) (lf 3244315))) (node (node (lf 253977) (lf 1035944471588290644) (lf 253977) (lf 253977)) (node (lf 1646665) (lf 954857686116761644) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 9150621008329054142554) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 6272631650169745866760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3539325) (lf 7305649320498383061004) (lf 581639)) (node (lf 102266125508746) (lf 83569997692952) (lf 102266125508746) (lf 102266125508746)) (node (lf 101553310987325458780586000) (lf 918836583665762362) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 101165002874900) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1008900880973791239) (lf 101165136936982) (lf 3288473613)) (node (lf 34638307680279) (lf 918828887084204072) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 116555346772032) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 1130496976098770982) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462601) (lf 125353654517824) (lf 909820590197129258) (lf 101715094462601)) (node (lf 13624713411) (lf 125351439925288) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348688) (lf 8265123241897275113548) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 1130525565817438282) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 1117012562409111563) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1035922479409578028) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 9371981942711529554020) (lf 58830516477995) (lf 58830516477995)) (node (lf 3293521) (lf 8781397851398063046664) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8191210127429340741640) (lf 548875)) (node (lf 94569074278532) (lf 1117018059967332363) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 125351036977206) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 1103490769484300296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 900803497686532120) (lf 828744804740546580) (lf 106507)) (node (lf 97318390243469) (lf 1143997876692058136) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456545771540) (lf 9371864826031473524794) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2039929) (lf 1130507970141470742) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 116553870131211) (lf 891797393983979546) (lf 10403094675)) (node (lf 105016045559987) (lf 1116994970222805032) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321755) (lf 1144040757645852736) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 138000118644778) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 1035937874786959432) (lf 108864000032838) (lf 981886983751221386)) (node (lf 125908377182403) (lf 918828887084367916) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 8486484175180238897236) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309873) (lf 630578719991365640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3391851) (lf 74773770665992) (lf 1597579)) (node (lf 11208507526) (lf 83566507917336) (lf 11208507526) (lf 11208507526)) (node (lf 121509793849485) (lf 112157300195382) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753462198448) (lf 1103472078054785036) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 8191120062033862934548) (lf 112711552835717)) (node (lf 4228243499) (lf 9371864807339775852568) (lf 4228243499) (lf 4228243499)) (node (lf 14966907031) (lf 1026922976736215098) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 1130511268944838682) (lf 893021) (lf 893021))) (node (node (lf 117108257235091) (lf 954865384912748602) (lf 891802893152731172) (lf 117108257235091)) (node (lf 1564735) (lf 1026930672914726952) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 9150539933640156676168) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211535) (lf 16845832272) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 112157300195339) (lf 909835983359918150) (lf 4228112411)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1117009263874359380) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506491) (lf 7453160220494521352200) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8781316788803793485836) (lf 11074084997)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 123152416636982) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 137998105378828) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 126453166161960) (lf 909808493958610964) (lf 1187975)) (node (lf 483379) (lf 9371954879332323426328) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 1144024264971190336) (lf 16711852185) (lf 16711852185)) (node (lf 9445858999802391134396) (lf 1130511269615927332) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10268893331) (lf 109960491499584) (lf 891803991053746214) (lf 10268893331)) (node (lf 139650796044446) (lf 1117009263874179112) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202833862815) (lf 9371972920119112007752) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 1130525565414785092) (lf 3391773) (lf 3391773))) (node (node (lf 794649) (lf 116555346771979) (lf 794649) (lf 794649)) (node (lf 57729796874311) (lf 8412697176895033917484) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 9372063002007264231514) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293511) (lf 7453223270889304653832) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3441023) (lf 7305658327697637818380) (lf 1630343)) (node (lf 26941055131685) (lf 7527109335172172431384) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 1026922976333267002) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040053) (lf 1103489670777962516) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 891795196571336726) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 94565113888808) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 1026940568519524416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099197104318) (lf 1130507971215212582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10268876937) (lf 9060565056) (lf 7305793455477668479024) (lf 10268876937)) (node (lf 14161600707) (lf 1117019159478976552) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 8412724216084984234060) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 16442523728) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 1026943867054456843) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 9372062976718496792620) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 1117019159479009382) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375445) (lf 7305676339897124077576) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7453367386077380771848) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 126453166194790) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 139646432968758) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 137997836746760) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155211) (lf 954846693215076376) (lf 6125012668180596998164) (lf 1155211)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295802005) (lf 9150539925943575281722) (lf 14295802005) (lf 14295802005)) (node (lf 25233924200) (lf 137998776270870) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013723795) (lf 123154362794038) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 103916399583387) (lf 116553870213160) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 7822338331533634011208) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 1130514568956166192) (lf 3383707) (lf 3383707))) (node (node (lf 761883) (lf 1117002668079775816) (lf 130854232637544) (lf 761883)) (node (lf 125908377215173) (lf 1035922479140831276) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260004) (lf 8412724220483030745172) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424565) (lf 6124985639985762959368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 954846689523728408) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 1008922871206674486) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181802672) (lf 1130500272888872972) (lf 17181802672) (lf 17181802672))) (node (node (lf 918828891648401546) (lf 4295294987) (lf 909828289731313684) (lf 918828891648401546)) (node (lf 7449600047) (lf 8486457120597125791768) (lf 7449600047) (lf 7449600047)) (node (lf 2040021) (lf 9371981919621785370682) (lf 2040021) (lf 2040021)) (node (lf 2056413) (lf 1130525562596212762) (lf 2056413) (lf 2056413))) (node (node (lf 116558434312338) (lf 1008908580441292858) (lf 828759099599880230) (lf 116558434312338)) (node (lf 69823350956063) (lf 1144024264971190312) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 8486484168583169130568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 134706147819630) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1144026464867303500) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 8486421102795223040044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 8486511200076538052698) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309887) (lf 6125012661583527231496) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 6272586616372495335436) (lf 13221601413)) (node (lf 58827831861283) (lf 837753097467379736) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 125351439925302) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130488178797658132) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 136347495235595) (lf 1071938082557263892) (lf 1695883)) (node (lf 12550824083) (lf 9371972893730832941080) (lf 12550824083) (lf 12550824083)) (node (lf 16711753881) (lf 1035940071326974016) (lf 16711753881) (lf 16711753881)) (node (lf 69826975096895) (lf 1130514568150859812) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1253401) (lf 116557561364544) (lf 7305703380186586021930) (lf 1253401)) (node (lf 4765294659) (lf 1117012562409111592) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 9372062992111659581512) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 134703462613062) (lf 3178785) (lf 3178785))) (node (node (lf 6510092313) (lf 1117009265149542484) (lf 6510092313) (lf 6510092313)) (node (lf 44535120437257) (lf 8486511174787770613804) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 9371972933313251541088) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 828753600028393480) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 102263909990407) (lf 7305703363693911605260) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 837753100688637976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 1144016568389730362) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 134700107169812) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 7453232287984164061210) (lf 9731940489)) (node (lf 2031801) (lf 109955995058216) (lf 2031801) (lf 2031801)) (node (lf 122610379350171) (lf 1144034160575987776) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 1130525563401519142) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 136348502523968) (lf 96764003221552) (lf 1269787)) (node (lf 1613893) (lf 1144050653250650152) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 9371954907919625748556) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 1130534363252768862) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 123152416636939) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 954865381221548086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1103463281693196296) (lf 7315742797) (lf 7315742797)) (node (lf 3490133) (lf 828759097586614280) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 7453376393276635529224) (lf 1335429)) (node (lf 56628003282983) (lf 1144040758518464614) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928551661581) (lf 1026930672914726966) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 137997836943368) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 7305604288900155785236) (lf 1155085)) (node (lf 8707709976289488486540) (lf 9150485864056349065240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728663) (lf 8486484160886587736122) (lf 1728663) (lf 1728663)) (node (lf 1007723) (lf 1103472078994309146) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 9329000502) (lf 828759099465662500) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 126450682822696) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 8486421118188385828936) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 134702926594110) (lf 3260681) (lf 3260681))) (node (node (lf 761869) (lf 954875276826345483) (lf 8191246185913173721150) (lf 761869)) (node (lf 125907840311429) (lf 7527172396562072010796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 9371954912317672259668) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7453151213295266594824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 828743704692031500) (lf 2483101701)) (node (lf 57727649128487) (lf 1035911484024356888) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1117009263874179126) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130512367516958732) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 116557561364520) (lf 1071957876316946452) (lf 647185)) (node (lf 35737416605737) (lf 8265123213309972791320) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843353) (lf 918844280247222336) (lf 1843353) (lf 1843353)) (node (lf 2105565) (lf 1130494776941264932) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 891813892429758502) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 1035940071326973992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932668928030) (lf 8412724213885960978504) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277079) (lf 138001460625470) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 1008922874092453972) (lf 12819095703) (lf 12819095703)) (node (lf 15503794375) (lf 8043735273822407524396) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 8486529214475047567450) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440961) (lf 7453178234893030866952) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3416479) (lf 7305604284502109274124) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 954846689523843096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 136347495776310) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 1130494775867523092) (lf 2023603) (lf 2023603))) (node (node (lf 927828394321723526) (lf 900814488306286603) (lf 8191048005539336503318) (lf 927828394321723526)) (node (lf 20669939732) (lf 1143997876692402200) (lf 20669939732) (lf 20669939732)) (node (lf 51133398278219) (lf 981901273039798336) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902398014) (lf 1130525563267301412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677893641) (lf 123154362794048) (lf 891806190077001770) (lf 1677893641)) (node (lf 5570617411) (lf 123152416636968) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 8486457149184428113996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 138001997692998) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 1035947767908483083) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 8486529189186280128556) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930565173323) (lf 1117015860944126048) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539277) (lf 7453232278088559411208) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110510650499205) (lf 136348770959367) (lf 909828289194442764) (lf 110510650499205)) (node (lf 11068532859376786243596) (lf 918817891968090136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 8265042167208377647162) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 1130534358286712852) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 4295409675) (lf 765696604417376282) (lf 1204243)) (node (lf 16644513944) (lf 126450682740776) (lf 16644513944) (lf 16644513944)) (node (lf 122610245001371) (lf 1117015860944044096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 134702523826218) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 139647305891904) (lf 999903583229689918) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 954857684640120876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 1035940071595622476) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391789) (lf 5682227753418909384712) (lf 3391789) (lf 3391789))) (node (node (lf 3020234789) (lf 1117015862219309152) (lf 3020234789) (lf 3020234789)) (node (lf 120410416455883) (lf 1035930175722176566) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 1130493675550572552) (lf 7315497005) (lf 7315497005)) (node (lf 3440987) (lf 882806691161735176) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 7305766411889671651336) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1035953267949748324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981896882577490058) (lf 116553870213174) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 138001058430984) (lf 15906676909) (lf 15906676909))) (node (node (lf 900803498022609030) (lf 83571943931928) (lf 8781559983183671934988) (lf 900803498022609030)) (node (lf 95119232770189) (lf 1035911484024553496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9371846811632964010042) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1130500273559961622) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 109960491499574) (lf 7453340374375221149722) (lf 3422773267)) (node (lf 11585104751532957909018) (lf 900822184887795752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 1144039658134208576) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 1130514568553513002) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 1008916276754251848) (lf 107764488208452) (lf 837756402512576650)) (node (lf 125907571876035) (lf 7379535393577343860780) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 9372062994310682837068) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 7010393326728413020168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3228009) (lf 909801896888844296) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 139647305891946) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114897932) (lf 954875276826345526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960177) (lf 1130485979237498892) (lf 16040960177) (lf 16040960177))) (node (node (lf 95117487743109) (lf 1116976279800709144) (lf 8781388850795878055956) (lf 95117487743109)) (node (lf 4228259887) (lf 8486421091800106762264) (lf 4228259887) (lf 4228259887)) (node (lf 1630359) (lf 1008908578226700346) (lf 1630359) (lf 1630359)) (node (lf 2056379) (lf 134702523695130) (lf 2056379) (lf 2056379))) (node (node (lf 5704458261) (lf 900822189384204346) (lf 1071957877390688292) (lf 5704458261)) (node (lf 9224227823600260169882) (lf 954873077803057192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 8412670170690432434248) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 134703731900490) (lf 3244301) (lf 3244301))) (node (node (lf 516127) (lf 1026932871938015243) (lf 909834883848290372) (lf 516127)) (node (lf 8412670170696942895236) (lf 8486403088396713525292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 1035944469642133588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 828744803935240200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 666609716033650700) (lf 4630814725)) (node (lf 57727649128457) (lf 774702703086764056) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1117012562409111606) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1103503963892465676) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 125351036780555) (lf 891794095449096212) (lf 647215)) (node (lf 11879678096) (lf 8486511163792654336024) (lf 11879678096) (lf 11879678096)) (node (lf 16711950549) (lf 1035937872303685696) (lf 16711950549) (lf 16711950549)) (node (lf 1941725) (lf 138001058660388) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856673923078) (lf 1144016568389681163) (lf 1071957877524906022) (lf 10256632915856673923078)) (node (lf 17047216314) (lf 1026937269984591912) (lf 17047216314) (lf 17047216314)) (node (lf 17114603743) (lf 8486529204579442917448) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 1130512371275055172) (lf 3277083) (lf 3277083))) (node (node (lf 532511) (lf 1035944469373550603) (lf 532511) (lf 532511)) (node (lf 44535120453701) (lf 9150539918246993887276) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 9371981937213971415130) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 6493992579054663139336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3359103) (lf 7453223273088327909388) (lf 1122439)) (node (lf 837764100167843978) (lf 1143997876691976216) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396576851988690042896) (lf 954865381221597242) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 138001058529300) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 8191210135125922136086) (lf 5435957261)) (node (lf 34638307581975) (lf 954857684640038952) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1117009263874179136) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106334) (lf 1130500274633703462) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10268893321) (lf 126452897726528) (lf 855785096081817648) (lf 10268893321)) (node (lf 14161584323) (lf 1117018059967332392) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 981896876067078220) (lf 15101321437) (lf 15101321437)) (node (lf 3260711) (lf 138002266128458) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1117012563684425818) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 9150620983040286703660) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261609034) (lf 1117018059967381604) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342673) (lf 6494019600652427411464) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 855758702970912776) (lf 286739)) (node (lf 125355869642914) (lf 1117018061242564708) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 126450682822710) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076833871) (lf 1130512367248523272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 918817895927611416) (lf 7305586274501646270484) (lf 221195)) (node (lf 103915728511117) (lf 7527172385566955733016) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200348022960848916) (lf 8265096210403906191418) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161192) (lf 1130511268676403222) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 116557561364534) (lf 891797395594592282) (lf 12013707411)) (node (lf 105016045559979) (lf 1144016568389681192) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 136347495776320) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 1130534359763107882) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 109960223342664) (lf 1071965575314260038) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 954857684640202796) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134568224772871192612) (lf 981901274113589332) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326257) (lf 8190984947447971807240) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3441003) (lf 999873891047030792) (lf 1335443)) (node (lf 126455045701766) (lf 83567179005976) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472097464516) (lf 1117004865827602486) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15973843120) (lf 1130493675819008012) (lf 15973843120) (lf 15973843120))) (node (node (lf 774698310208405636) (lf 9328574504) (lf 828759098391920660) (lf 774698310208405636)) (node (lf 7449468971) (lf 8043735262827291246616) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568218308758) (lf 9150611983537613340730) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 208915397443676) (lf 1130512368456482842) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 117108257235077) (lf 981886982677020730) (lf 90166933454884) (lf 117108257235077)) (node (lf 35738356244535) (lf 1035937872303685672) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 9371900862525073948744) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 134705074077790) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 8781560015069509140550) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 7822338316140471222316) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941383) (lf 1144030862041235540) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522875) (lf 675614716265152520) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 5682272791614206427148) (lf 13221568645)) (node (lf 58826892337187) (lf 8412490000317058220056) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 1117015860944044086) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1103512759985618956) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 7113867271) (lf 8191264177221939052564) (lf 1302673)) (node (lf 417811) (lf 8486529178191163850776) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 954875276826345536) (lf 16711950537) (lf 16711950537)) (node (lf 2089087) (lf 1103490771363348516) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 112155286831115) (lf 891803992664358950) (lf 10671562903)) (node (lf 4362592305) (lf 1144030862041055272) (lf 4362592305) (lf 4362592305)) (node (lf 14967070927) (lf 1035937872572366920) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 134703328591940) (lf 3440925) (lf 3440925))) (node (node (lf 532497) (lf 116557561544788) (lf 532497) (lf 532497)) (node (lf 44535120453641) (lf 981879283881033772) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 8486529217773582450784) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 738665111048454152) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3473791) (lf 7453232280287582666764) (lf 1122313)) (node (lf 26941055131661) (lf 7822257240352062128152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1035930175722225722) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 882786899080019988) (lf 2007269) (lf 2007269))) (node (node (lf 401425) (lf 1035922481624170540) (lf 82470352060438) (lf 401425)) (node (lf 11437512784544503578646) (lf 1116987273641295912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1035947767908483136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9408965512754617893054) (lf 1130512369261789222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416393365) (lf 7114063883) (lf 7453376415266868084784) (lf 12416393365)) (node (lf 15235342531) (lf 1144040757645852712) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 8486511192379956658252) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 16845176912) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 102258876825654) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 1144040757645885542) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391829) (lf 7453250292487068925960) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 882780299124572168) (lf 1106053)) (node (lf 125355869642884) (lf 1117019159478976523) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140421) (lf 918844280247222326) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503516619794991923246) (lf 1103503963624030216) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 981868290979348504) (lf 6272586620770541846548) (lf 1269899)) (node (lf 6936768500368374268044) (lf 8412616101106624823320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 9371900854828492554298) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 1130525562327777302) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 123151745204235) (lf 747687703466000420) (lf 14161207443)) (node (lf 105015911276715) (lf 119852807749672) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 8043699260418551283784) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1130525564072607792) (lf 3178761) (lf 3178761))) (node (node (lf 1812111373) (lf 1144024265575612488) (lf 7305793463174249873470) (lf 1812111373)) (node (lf 125907571875973) (lf 94565114052652) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 8486511196778003169364) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473717) (lf 828743704423596040) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3285391) (lf 6124985642184786214924) (lf 1089541)) (node (lf 22542605918217) (lf 981868287690604568) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1026937269984591926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 134702523580428) (lf 1007735) (lf 1007735))) (node (node (lf 918828891447050372) (lf 9328656424) (lf 101165002522644) (lf 918828891447050372)) (node (lf 1450033) (lf 954846691000483864) (lf 1450033) (lf 1450033)) (node (lf 1745049) (lf 1116994970223198266) (lf 1745049) (lf 1745049)) (node (lf 2056381) (lf 137999044902938) (lf 2056381) (lf 2056381))) (node (node (lf 954846693886673028) (lf 1026922976333217803) (lf 7305703377987562766374) (lf 954846693886673028)) (node (lf 34638576148527) (lf 954875276826345512) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451359) (lf 981894677043822664) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 981901276328181844) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 918828889097732140) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846534) (lf 1008926170412744794) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3350935) (lf 6272586614173472079880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 828747003226963980) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 83567179120664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1117018059967332406) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 1103472078591655956) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 136348770959400) (lf 999880488116797460) (lf 1302663)) (node (lf 102266595197074) (lf 9150620972045170425880) (lf 102266595197074) (lf 102266595197074)) (node (lf 1117015867118911640) (lf 112157300195392) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 69826438225983) (lf 134701180911652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910037) (lf 119852807749643) (lf 7453277332776530870314) (lf 1677910037)) (node (lf 5033730115) (lf 1144034160575987752) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612319) (lf 8043735291414593568844) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 138001997496390) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207314849808) (lf 1144030862041055243) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259970569) (lf 1008900881645305900) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1035951066711900256) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440973) (lf 7010510420318724866056) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 7453277316283856453644) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 9150422813661565763608) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 7527172404258653405242) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 137998642053140) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 6494019610548032061466) (lf 11879456909)) (node (lf 16644513944) (lf 116553870131240) (lf 16644513944) (lf 16644513944)) (node (lf 121510733439179) (lf 1026943867054456896) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 137999850209318) (lf 2105593) (lf 2105593))) (node (node (lf 6107160603) (lf 136347495432203) (lf 891817192172601406) (lf 6107160603)) (node (lf 55530236715075) (lf 837764092583657516) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1026932872340865100) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 138004682096744) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 123154631311456) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 981886979388424246) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1130484879457419272) (lf 7315742765) (lf 7315742765)) (node (lf 3539285) (lf 7010555456314998652936) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 891787498379329544) (lf 1597573)) (node (lf 56628540153895) (lf 136348502524010) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 1035937872303685686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 1130534357481406472) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167521805) (lf 1026904287253135384) (lf 7453178241490100633620) (lf 5167521805)) (node (lf 8707709974640019669132) (lf 9371846792941266337816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827015) (lf 981886980462428218) (lf 1827015) (lf 1827015)) (node (lf 1007707) (lf 1130493676758532122) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 136348770959414) (lf 7305703376888051138596) (lf 1220629)) (node (lf 9224227824150620029098) (lf 7114063912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761933) (lf 918844282260521032) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 138001461477438) (lf 3293449) (lf 3293449))) (node (node (lf 1279072873453092876) (lf 954875280517398604) (lf 8781650082664010203198) (lf 1279072873453092876)) (node (lf 125908377182341) (lf 7822320301741961707564) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 8486529211176512684116) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 666607517010395144) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 7010429357724455305228) (lf 4630585349)) (node (lf 57727112241161) (lf 83569997578264) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 1144030862041055286) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 1103492968776024076) (lf 1007715) (lf 1007715))) (node (node (lf 385035) (lf 119856096297000) (lf 855765300040679444) (lf 385035)) (node (lf 91880723694654925561987088) (lf 8412697165899917639704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2040009) (lf 954873077803057216) (lf 2040009) (lf 2040009)) (node (lf 2105533) (lf 1130496975964553252) (lf 2105533) (lf 2105533))) (node (node (lf 30238247673875) (lf 102261695397899) (lf 909828290939273254) (lf 30238247673875)) (node (lf 96114251527134608856825886) (lf 112157300195368) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357382577569822) (lf 8486511190180933402696) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293463) (lf 1130525565012131902) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 1026937272333533268) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 8265096202707324796972) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720617126) (lf 1026940568922259546) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 693629114774667272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3441021) (lf 7453178237092054122508) (lf 73735)) (node (lf 102815948431523) (lf 1008889885857595416) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 139646433312822) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056419) (lf 1130496974890811412) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 900814492802809900) (lf 828753600967917590) (lf 1187857)) (node (lf 169328146415636) (lf 9372062965723380514840) (lf 169328146415636) (lf 169328146415636)) (node (lf 51133398278171) (lf 1008922871206674496) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544365527102) (lf 134701181108260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84122774184073) (lf 123151745286155) (lf 891806191687614506) (lf 84122774184073)) (node (lf 5570650179) (lf 1117015860944044072) (lf 5570650179) (lf 5570650179)) (node (lf 1843297) (lf 954875278302806092) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1130534361642156102) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 1035947770391609434) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 1026915280154820652) (lf 13490512009) (lf 13490512009)) (node (lf 59930564976683) (lf 1144037459111002208) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178833) (lf 747672310303211528) (lf 3178833) (lf 3178833)))) (node (node (node (lf 684626317392527492) (lf 83565568262155) (lf 101164465651724) (lf 684626317392527492)) (node (lf 97318390292645) (lf 954846689523925016) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 8412616119798322495546) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1130488178931875862) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 9328656438) (lf 8191120065332397817882) (lf 1543675923)) (node (lf 1531963) (lf 7113981992) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1144037459110920256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 138001058709546) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 918844284475113544) (lf 104465953521726) (lf 102815008776339)) (node (lf 55531042086981) (lf 1008900880973873196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9150621000632472748108) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 6051162634893771505672) (lf 3440941) (lf 3440941))) (node (node (lf 55528357437477) (lf 1144037459715145824) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 102261695397942) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941733) (lf 1130494775062216712) (lf 1941733) (lf 1941733)) (node (lf 3473755) (lf 891813890416492552) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p40989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234434c88cf1e020a8c9998e6b01fe1b7c3d784f10f8221c429a46df8d4e2c2c34c93288a6b1b6c36f867d0a6a4af2467c6a716161a8c5b98699049a0c243d787c110e213c436d867d15fd13c63d787c110e2200c3528b530d462dcc34c88cf089e112436e863b09e1233e15488d1119e4bc29a2c4091e754d061348f00a67f1a9c9a0933f23d54d0e3538c7126831a8c9a0832f067234429a0c6a318be0cc4608523f86a248fc3d2533f86662ffa99ec2cd05b54cee79d84491e854ce604b86a704c94cde2b693358b86474a10bc1b7042d4cce04b93318d4a1a9c996532f812e1a94353803b1cd64cb6086818ca6570b4419c8306a6530b34183486790d2219c92453279d46178c75851e1a3c237ea992c2a3054a3b92982c44b088e4c12991c6a30d4e06f41a652b581ea4ad2990c1e5041949be06780d324dd395672a8e25032238aa72ac1990326395298fc6b1263b1acc31a531b80d206f40a95319859a4c0a98bc1a10346069475182171d094c5612c931381924a5c3b8476f90aa1dba988c0f500fd4c3e3528f0724263c12986c8450ec94c2e422871aa5eb018c11d92f4a61301840a253078d4a112422693059de2484c77752bd80c24af2981c2db246e0c1a980c8690f494bfe1b28438a5fb1a949098f56a5f70b6c97cd2470d211e263b8878905814bde35986b10c594bd601d80728f271e4c16d52f39de216947a9472590ae1c92978d27305814bbe3528ea11d6216949098eaea3af192c35791d7107d1c5638a86dca5db1c5492452eb9eae12b47b552e990ae1dc2973c06325ad4b9639588550e454b8e02a80b2a56b025495a470d889211347a947098f9e032438687348dfb1d8c3b486fd0e121c5c3e692baa5c31cbc064470381921cac39786fd0e061c5c3e492bba57601da96fc0c907621cbc96ec8450f914b6e03180651ddd4b660ec8268a5af077c11252d58b4a4b4e1ad83b6a5a300bc13452cf8d4a11242268f1524263c4a10bc097042d4b369098f589cbf01fc0258e5ea5973abc9098eb0a59301cc00181428f13215c3c452c7809601fa962ce3303263a8a960d2c101914afe95f80c8a587211439d52c18e76211439752bf8e6248040a152bd81921cbc381873b02911e36384878ca577001c1d852b9811e024475152b790aa1cda95ac049015d4ace2f184e516a54a460309290a563018401e80e902b601cc938c0c924e21c5a957c06b04591d1e41b87469d9b3b346fe83cb1da14a169428762a55b06ac0a152ab8dfa1cdc0a252a990aa1d8a953c06700fd4a9642b8742a5470a84950c1e704d14a7e42a87c4a53b10fc03281af2537032439787030f920eba94cc0c90e864a5e42b872ca52b1a9c949c6a306911d5693887549cfb39f40c980951ca14a46082928f81921cbc946c7030e760512945c053015d4a260a18073250f1cdc942c8550e2d47e604d91f8a5071c243b45281809201fa93fc86b105b217441652778ed203243848732842f1a9c3529276841f083c00e8216a4fb1a9c352927b812e062a93cc1df044549de089818ea4eb0afc939c0c90f0e49c642a872a9cfb06440c98e7d1ca249be02880aea4db1a94225844724d73d7c9098f68a4d3498c77152678d4e1a8c067834ca4cb01ac931c1e5045902160338084a4c3125409b525f8d66197c327804d009e166292ec6b30d6218aa92dc01f24b300cc10652578cf6495636d871590ce1c5442cc8590d5d494e35386a5012e063a8e2c6752389494635386a3068d493e35386a30c4a036c1a447a38de6187437447138e261e8a387c3070f4a1e9c38a870f0f22211c3cf82db0d2208e41765237a46e1e92926c1ef03e219aa925c6770b921a3a924c675247548b691687a4a48f2124922c85d0f251c4642587110f7a0d42921c2b706a149060f58034a47f1c543dc523d8cfa1b723cec8690f3948ee34d86dca473219c91bc8690f2147ee16e87958d5e47ec3ca48439086192a3f8c84d0fe11fe63fc88690e9548d635186810dd148ce40088130f5948c643487f8a45f1fe4916c869108d48ae275864b0ffa213442152298d4e0c8419182d304c5489e2be866aa44b21343ca457d805e00c42be522383ea098a910c6f10d2d487e33e833305d9487600d80310745486e0f481e72411486690482858132079c131426183ce0a141305217895a12a408e521580ce03e403f51e386d6478a909c09b08a20dac2045211966e35842e88d5aa41f04c40178212a41b0b04905c76310aa1e1a192c6a706520c92904c6a70649481e036868b078548160a292038f96480641b873ca3ff035406c8034a3fb1abc40c91fb909a217a0f5c1e903d619aa8fcc453081147de31591f588b603728f9c529086947c621e8468900b215440251ef8a5210e28f6cb99065231ca8f5c6a30d4e32e28f4c06701f2020a8f3c7c523cb21543ef51e38136114420051e19c22139470c51df8d5e0d4442d885d0f754776288869f07da17d48edc4e923b31abc3fc91d790d221628eac69f0bea0fb42f551d38d22162c8e8c849102f217440b51cf8d5e1e0441e8860a39b14a436651cb8d3e14d427884490db1472634f851107da13ba8e3c50d09d5471634886db2387211c8e0c86910cd46fe332865b045a16f28dec5d50d2946ee33c8692a37311e423d8034a36f1a4c31e82daa36b1a84168832f0609) (ReplayFast.packedGroup 6 0x4b649828ecd2576056c0dc8eed01d2068402f8091055a032439588550e2e3bdc03a83d91de54c1601d93331cb93b3635293049d7f036c06986a50d461a9c75f8447089e112c93686250b664cbc7a94ebfa5763b343e588370e7a4cc475f803d1d9a1f1442a871726c24aec02f939301d2056c9c58072a72b0ad478753939d9a1f24422872f0342017c9c94ebf9d9a1f24422872f0372068402f937f1d7e3b249c9c091055a4e4607480c8a4d30d3c1614ecd81ae49a49c8926301b6034c02f806f0d4a3b5490984091da20d4c1b28ecd075d3afe9b0937f1d7d4e469349361257606e40d080db01ae034c352822d0066102479d8f0701220ab495882451ecd49a69b092bb02ea0ae40dc81a1012649a42f18f01056a4dfc9c6cebf25624e2e1228f0ca6ff035c931526981ae017c9bf938b271a167496992690b66498c768526981ae49a29c6c0db01ae1a8c119862503ca3b8a9c5c09326c24aec0dc81a101b61a8c9c6862501264d8402f859d25a616cc79c938b1e094e367a18f0f27170ab4958537f81ae017c116823103ca167496993731dc609147bb53738b663b441228f5ca6070f2c1d852bb842e06ec74b937503723a3496c8e8326c23a1415680e90342017c04880c90e66203441c872f108a1f2439588550e2e05d415c80db01ae034c352930325763a6c2f18e93081200cc9b993798b3a08ba95dc0db00be1a8c31285b30b3a3a4474c83d125754c0e10b81bb1d2e4dd40dc8e8d25b23a0c9b08e85055a03a40d0805f01220324399880d10721cac42a87df01ae4c0c74081e5045e16749b98e9b0b663a647488e9507a24dde2b0846aa6e71b5c30d5303842e4c0a997c40900620632981c2451d314b6610b80d30d4a1a9c981932f26ee4de4713527981a61a9c93c822325b23a12997c21703724c0c74682b101d24dcc02f8e8704760d3c47e937ea60703a4997937302ea0ae40dd81a101b6017c981823b046e4e2c7605303a6e6068498182b102b64a2602f92c9101a1da4111800f000a4a22997d37303760684069805f0d4e4e3498182b101d24cbc0ad92c9101a1da493c8223271f4b6478552c980be1c7c39f92c8a65f4e3498182b126e6068406d805f0d464cbc41b87310ece088c114800b0b3a03243129387889e49b2997d373270d4c0e9b981b90342017c99780e902b64c0c039538d846e08fc074937302ea0ae40dd81a101b6017c9c2938ba6da20dc9c353898d4a1a8c3538c4906622fda9c3c73d0342017c0ad8146a70b3b849c1d35f1e194dee41b87b2a6e706e49bd82e726e64e0611f8f408eab03243aa81d6a6f706e410b805f0d461a9c74680e905624dec9b7823b069e4dfc491833912f54dfe10b81b91d1a0d3c0dd8e9726ea06849bec0c90e5621543c382c2a6f7085c9bb8e2701a61a943539379831a085c08681991ca54dde10b81bb1d2e4dd40dc8e8d056203a40d0805f26ee032439588550e2e4ccc729803b02ba01cc11b928b1d014dde048808d1d0a4d9c71353758d4a111c2258e9324263a429b9c1b900be0b9c99780e902b601cc38b88550e6e4cc29a9d35304d14cc60dc815b0342017c99893719cd603fc0a2533181a64cc29b7cf1105ce3a1a9b6c2ab03be024435187310ece0324115859d0c1e18949368f74a6d74cfc6385297802a032494b86fe8eef20343bb4ec18d4e3b0477d92a181324a829afc1e726bd4da63db87cea6cf0254353828304c94b9697280c8a6cb079c10653638e5a03228f2c0c908d6479439553618132499a9afc6a7013209fc133535d832638c29adc1931c4d4d669858726a6af04140a153558602095a9a9c02f03194d4604882568f2721743c9418b812e1a9435382c7019e062a50fc0970d4a1a9c50f534f86620d42933c6a724cd4d36238850f09154d2e43587a790ba1e9a9a4c7e7268f1edc39453038e2e215439b8146a58f3a7c945c09501ee0a34945528d847e3ada933c1ed04d1497e091812b156d1a4634891eb8d5e212442e885a96a71e5c3b6c83d0ed9287e00d818c8ff7033c06b92c685730ae499f934285730ae492888cf1d561a9435389411e3e1fec735818b0d4a1a9c64f91eb03763cfc2988157194e12f453a47fb8d4a1a9c64f91eb021a494c0dd8f3f0a62329c0b784bb05f10ae65a982b918211e9633a869085731a6416882b903ee4c0a387d28d0ee51b7642e87fa85734d2433e82d105721a6438783070f4a1ea43d78869109a1f043c887a110e20b6c1768201046e4d2c50f8de70dba4d1c17c8f1f1c0e499c92f807ea6971a6491e864f0cbe1acc2ca86a51b7e14c425d8dd08e1f19f415c869905a21c3a9a4c2d105721a6418387a510d21e44327865f0d461acc16d81f7040216546f453478d4637c43528dc90a6212f46ee53298cf21a44176823d06a14bde9618772a47f0adc305862c96a71a8c353834705721a6416683070f4a21a43c887b905b60d441218f40909721344254b0b8e660322467ceab042e3a3215cc6a716161a8c5b982b906622c7a3f7c6750dbf1a4c238850f1092123429ac85d0fdd0ae692882b889e30b3416e42b985720adc58f86a716161a6491f932885733aac10b8e8d034a1a945a986a316e6234434c8f11163e03bc27882b9266639ac07f86df0f5e1f0443885350c164bda278cf1101de3aac10b8e8d034a1a945a986a316e6)) (q (ReplayFast.packedGroup 6 0xcfc271c1d31955136e79e8f390ac20f3c232435f811e113c0d086a50d321a8c35384db1dda3afc79d84e50bc6327c12c8dcb07ee0fe418186d106bd136e35286990d461a9c36b830119420d0465c84e509c6136c2f085db1de20ba417191d68f63178c64f4361806e08cc73f860f1d2e034c06d86a50d4e0d8474282690066102474984e51d06079c74082370d6a1ac474a85690ac22d423b1d27704490d8601b860f1d2e4dd474187b1046639fc04781a101b6017c35182ab06c23a6c312859d0ec608943b4880d0e6603240768e9486c300dc74182ab0c1e3a5c9ba87b1046639fc04781a100be1a9434c86a30d4e3a1c74984e50bc6372c64f86d1060603a4064872d10ae1dc43e8825907ee0fe41afc5fd06be0d840ca91d69d0f08cc73f808f0342036c069805f0d4a484c2048e9106a60d942d28e8f07960ec43e488450e5e4e42307c037037e3a0c3078763847e3a62307c037037e3a0c3d882331cfe023c0e08e8d056203a432b81a101b6017c352865f0d46183c99f82e50ec63a6c312859d044a16f474a8769242620347498733087a03223b1c7b1046639fc04782b101d2068402f87630ed2203439980c907de110c22692fd1d251d8e15886a30d4e088c1978333161d183e01b81bf1d061ec41198e7f011e070474682b101d2068406d805f0d4a1a8c3b182250b3a183c3128e871d36169474892131d261124064872d10ae1dc493c8e850602178c12e460f8f6208cc73f808f01d23a340d0805f2686482c74d860f24e11ec606986a703b2077c1348e848ec7017c01b81bf03823a341198e7f1d0603a477f82b10ec621543c387b105864dba3d8c1bf006e03a41198e7f011e3a0c0e08e8d0562068402f8769101a1ccc0648765108a1ec43b980db0d4a197c32b86a324f23a140ef8301067e09743088e9b0c4a16f474a9213087a3a4a93cc233037e39fc9b3935a9dff023c15881a101b6034c35286a724f21da43b2880d108a1ccc3d880c9067a0c04742826900661024749843d1d293b1e77f935f1d8d49c6159805f01d64df2905c2a501b61a8c312859d044a482c1614ebd87860f1403b484190ba21043254e5d8ed2203439f814898d31a8c3538b0315e30cc45784c09847e3dca39bc1df06021c3e135825685cb1a9435186a727120cbc1998ca0857f1a9435186a7181233d419c8c68806f494401b42bb820a0512113c05f046e00f40394037857600dc11342bb806e08cc15d815b01d2068402f8ea11dda4d5c39b873b1c6206444228e5d0f6249bc15f8ee5055a0c0419e4037827a08cc0e1852f0576056c07481a100be00dc7508eed011e041417582e50e6e38c40c88e5d24de09ac15f8ee5055a0c04938928b1d7a07743878256a4e308cc7508eed1dca0c04156826b011e068402f8ee705ba1e6c3e0887124e2091c77b52718d4e1a8c63a869924ea4c1c36c42bf84d6017c9b382871dce3af41538241007a0afc039930b0f151cde11981931d4100de11982e71d56023c074813d0342033c069805f1c6a3cf478d8037007200f401f8e391d923cdc05780b1251609ac215936f1e7608ec152843d24e90aee0ad80e9027a08cc0d080cf01a6017c35186a705760d1c39b82e71d56023c71a8f3d1e3600dc01c803d007e38e47648f3701624a2c215936f1e7608ec152843d24e201e278dc2331d5604140ad80e90342017c03a92ab0e2d3afe06986a703b2077c9a04e35827a08cc0e18f3d079e1dd624f8f388e6f1a9c35182bb068e056c776832f06663bac53c82331d4206440b78e5c8577056c07482330342017c1138ea1011e4d5c39b873d10aa20dc38b87310eea032415d8ebd007a01cc1228ef6857703a406780d300be0aec0398037007238c494580af1dce0a1c99242bb84663a8415d8ee725164d723bac0db0d4a197c32b86a3260e3b3477c8ef50c4a07047769389267e0fbc77892130b79089e0ad80e90466068496787751d4a089c74f935f1d460aac9469288844f056c07482330342036c02f86a3046e076c94492c90566203475c8769044d1dd60d092cf1d7e056c074805f011e4d5c39b873d10aa20dc38b87310ece1dd471a8f1b007208dc03952cf82b603a411d82a525111dd602f815b03424d5c39e88370ece1cdc42a871701d2036c3518775259e4a2403982b3000a00f495d8227844e4b662ce8624a59f08dc11f9384a58f064c71952bb9e1e4d7c771477580be056c0d093570e7a20dc3ba87670e62023c07480db019e1a8c0ef82ab019208ac2ce82c70c4a09ac12c825726da183c18081c11e853afe0ad80e90342017c75f808f26ae1cdc39e8855106e1c5c3988767257608ec11b823f1e364a2c7704f1b8342036c3518ec103be0aac064822b259e16743128f1aa577056c07481a101b6017c351928900e60a9415582b3000a00f4760822726ce16743128f0e9d7f056c074823303423afc94482a505563a949b38ea29d7f08cc11d8237258e3a921d9c2ad05463c42119d2bb25b206ec0dc81a101b6035c069805f0d4a3afc77a8f3f26c203a40ad8f0b01220ab49bf8edd007a4c1495880730e2e21543e293311eca484c2048f5900660d4c1b282331e9a16741e583b2a663036c351844508923d647ba932f8b661892982cebf03764b6477a937f1dba09147b94ebfa5b2034c35286a71d7e4c149a98ee4a60b) (q (ReplayFast.packedGroup 6 0x3d5a19fc03726c20aec93881bd24ee0ab418082332572068402f86a501921cac396873110aa215c41b87df0ee21ecc114833f1eb23dd4909819103263d9473d8e490bc649bc135825a867f49dc156830109ca49ac36b833f0d461a9c0c881cb14f205a40b18e66a4d71a949354229857600dc06d8ebd1eb23d741148f56a4ef1a9479c8f3f2426139479d5271a61e139478542bb85764972936cf01055e3d0a905c6d70a7d05160ac81449d033a147138e8124de1c3e0ee870ea40b017c0ad8144a3cb033c1634f77806e4d841198f4b85724c9c75c4f1b8bc60fe278cc03726c208cc962473d855a4e52307c44d087e3dc215dc3ad263e00dc9b0823301b6034c03786b50c9e1a9432f86b30d4e0aec2258445087e3dac7848eb31ede3d8c0e083d1080a102479e836506020f8c2c98f4b087231fc2c2928b1db10aee06d86a30c4a167401b823326c24ae40d080d300be1a9430782bb1e1a3dbc15683cf01923bfc3978467108a102c3e4840507620d6c7b342bb80be036c0d0803726c208cc95c86a30c4a167430783d11e323c6c3e487cb108a20dc397873d01920ab47518f0b037e3a140ad82ba9e37017c1da4f1980be034c06d81a1006e4d8411992b90d4618942ce860f07a23bfc06b93771e120ab4381824524c63b6277fc6a50fc61f9c42287b70f921cd41d880c906a60d6c15684091e0d3b061568e998ac24792307c2330c1e4944755460f81b61a8c312859d0342183c7a08f6f037a0f3c7608e988c1f0f4406d86a30c4a16740d0805f1dfe14bc0e0860f02b6041478c920507613c660038f1a9dff3bfc9288f3e9dff0f4406d86a30c4a167402f8eff037a3b8a760c1051d813bfe06d80d30d4a3cf42b0846b0fc621143e483b106a60d6c9a24ee3846649440e14ecda6161f8a760c05f02b6051490183b49d7b1a8c9974c09855a0c04008801302fa0fc412e470380be1c0a384c70907691d769098f648e1b1c347af84451ed1183e79f81bf1d19178639580c886bf0ecc1538f00806f00dc07482331d42023c2f081a100be183c77a8ecd01921cac42a87df1dee3bcc114c56107b211aa01bc5e101b61a8c1af86250b3a183c119805f006e3ad404780e90eba08a406d86a30c4a1a9432f86570b7a3dac909843d1ec91d7601b860f181108a60d080c90e5e21143b280d30d4e1d8c96b938e806f178406d86a306be18942ce82330342034c02f86a50d4e1d7401b80e904523ab4134803303b210243b180931d613ab695c8ea303be1d8a114c6a5088e112c9654037811e1d7401b85e101b61a8c1af86250b3a0684069805f0d4a197c32b86a701d216f41d692131d5a0764007800503be09a4987844709ca0324395872d0e5e1cc442a8857108a20dc38b87430eca202c039817d04520ce40e6853a9d5b1d8c2208ea5888e3d8a3aec03706be183c119823b046e08fc75b875d1e313a3e1e7846a8ebb036c35186250d6a1a9432f86570d621a9c2de8ee10ad23dbc909935f0ac23d9c78684e506c30c0464c40378bc2036c351835f0c4a16741b081bd0c1e00dc0d0805f119e3afc79f808f01d21b449c087628da31a94223844b1e76484c79c45e186c206f401b85e105620a9415588cf1e021b4478845e186c206f41198ea11dda0ab41538ee51dce4d9c9ae435f86c206f41af84db89b60acc15a8eec89b73be41588f4286bf03a41b081bd0c1e08cc0d080d300be1a9c1af8ef91d723d0c7ba926d011e032439588550e2e1d7426d8f0f04d209940ec81e704d63b8c11b803d0ec601dc10385c51eed136e1198eb9011e068402f926d01921cb442b8771019e0c040ef825704d639f21afc0e906c206f430782330d4a0d7c77a8f3f1d6a136c78583010bc211242268e87a59a3d922f0c4db1e16077c1198eb5011e068406d80d300be1a94064872d0e5e215c42287710f9209742f18f65242610247ac835306ca16949818f4c89b708cc75a808f0342036c06b80d300be1a943538269006607640f384091dba3d9411b803d08921d8c064859d0b4a1cac7ac88551d0d0d7e0748361037a068402f86a50d46113c2f0835f1d1e023c064872f108a1f2426d8ea51dda3bc477386d71d593a96752823b046e3b02756c34f09ca33d2752c44f0342017c04780c90e5621543c381bd1d4a034c3538f011e22099413582c09d4b1b5c756834f1d4a0b92756c08f089e1a943518cf524e23a962728f149d1f0d840de844f046606843518ea11d563a9436b823b069e25ec938435f86c206f42f0844f04660684048835f1d423aac752823b069e49c22f0c44f01d208cc0d080db01a6017c35285e105723a8474792b91d464c9c06485e32426102439792ef1d5e0d4c1b288451d5a1f249814e8f8466068406d80d701a6017c353826926ce4d7c01981d91c563a7c0468039046e03243b1872b0b3a169442a8eaf1d0f1c5c75e45e1889e03a40d0805f011e032439788450f920d7c26d8731106e202c1b081bd1d0e1b5c2f084e51e0e4d9c0c98e409d0f3c04368d367032638e22f0c1a10a7d136e06d80d300be1a9435383e5081200cc1a9836504d23c0c77284db261d0d7e074835e89b71694981435f8c1e0d8435886b50ad2034c35280db037a113c0d0805f011e032439688570ee21f4439888370f660d7c202840b24261cac42a87df0d461a9c26d86d70602) (ReplayFast.packedGroup 6 0xf3c7b852fd80be0eba95dc72f108a1d9439588550e2e3c3c04c92671df20cb426d803700be1a9c95d823703b6089c134822302aa009401782e702a63a6a966c1ad011e00dc35286a308b615742af92cb26c23af478292ef259a3c343e283d110aa1f7c2358f08a5130b9c94452efa5ae3d4c971c43d1ead4b5e222843f1ec53b9e15382b11dcd4b3e9628e84a59b1a8c22d805f0e360d6c96c83b6a5971a8c22d865f0cae4b26312849f0b794b1608292ab85ce4af27a6d2ab011e06b47a652ab81da3daa7a6c6a524264aac7ba8f59089a0abc02f80c90e56215439788450f924b1403587df1ed63d3476e859d04613d3604d86a506a63d32962cf751eb2113402f8ef50b4a0ed2955c6a524263d641e78f6aa53b16941db43e9991a0fa40bc5293a4a23cf293cc5a51de53d36203840b08cd323601c80a485773d8c35a86a30d621a9c2b48561195505de92e86a5191a05dc04d921308aa10142048f5908160d4c1b28f4d07960aec7b551e7a6161dca15dc43f01da1a8c312859d08ce479c76e4177991a3d947b5843d006e1a8c35382bb02ee3c2c94981ad24f14a4e3518c8d1eca00dc3538f1724f30d3479f4f43847e1d8a740c43d00be0d6c7404f178d4618942ce843d01da023c02f82ad01921cb43978857108a1d0c3b887c90eca302476e8f591d7a3bd493c8f729dbb017c740c3cf076105de6468f6b01da023c01b805f0d4e0264933826504d23bd4135802503ce037476e82c5046e3c5c152817725e10aee6468f651ed60aec79f8e418d4e00dc949417982f2005215dcc8d08b23d641e780d101aa10f4076817b011e017c0d682bb1e160ab4064872b0e5a215442b87df0ee2119c20583ed081a104412d8f4d1c9209ac97142bb80be1a9c93382691dea079c15882bb1db908ce11980c89c6b21543ef8466991b00dc35a86a50d621acc7208c8d013638d2646c6a3191a139401b86a706923cea720cc8d09ca195c330845908aa3d0c2574c8d806e1ad435286b10d66323404d84551c6b101420480272539323671a82ad1c8213940d7817b011e017c3518e271ec603b422080c90e561cb4397885510ae21143ef87710f921d9464686250b3a49b47a98ebd1de20b9c0ef822a991b3d8c22080ed01aa03646464e3589ca06bc04786a51d0238d404d8455004e1022720c06902f600dc35a86a50d621acc71a82ad1c82026c22a840508124a7606e836508724a3607b86349c8313940d7808f00be1a8c7b180ed0882032439788450f921d9472086250b3a49b47a98ebd1de23d9c93cc23f25ad49b6220805f079e0ed2720c08f09ca3d8c07681af00be1104064872f108a1f2439688570ee21cac42a87df00d20354646c0d108b23d4c1e78e41191a095a7bbc011075d390602f81d90026077c1d893791de1323635a86b304d6323405780b500aa10ba646cf6308821ad435186b30d4e10d472080a3191a14c42324e3589ca06bc0478e811e3238d49874e818d4e3d8c78384410132499c134871b03b2079c7404f43a6463cea78cc6a7013209a401986a508aa1022740c05f0d463d4c7b18ef11daa11640768441056208dc312859d0ec539ee2de86249c6b112c272808f006e1ad435286b30d4e1c6c04d8455080a1024019835306ca10e471a8e7b04d23c2273dc08f01da0f3c94e4e358d4e0a9c06e826901ee3bea38dc05f0d4e3c1c7b180e90132499c13483cf1de2079c1588ed50577032411b803d04671cbc985807684533af47ab403781d200dc11980db0d4a0aec1148eaf24263af47bb46119d363d0c082833f860205f2114c71b0452070419f82bb0d4a1a8c3538e7b1c6a3b8c909933b0602328464f86111d013b8e7af870d1cfb110c97e4e359cf61c6c06d8037057608a40e0873d037e0cfc98f823326c24ae40d080cf00be1a94064872b0e5a215442b87170e861dc43e88e7d0e1e484c771810502fa0c0479d8e3502b63c6c00380749dc73a347498c091e351c3e79c83010e1d39ee38d80db006e0aec11481c10e7a06fc9b08e7b1e311c6e06d8037057608a40e0873d037e4d8475e8f051e720c0438d42298452497273ecf431cfa0c04135817d001e095a733c6a50d463c047858f0f0dae14ec0e98cf4845300dc15d8e6704664d8495c81a101b6017c1148ee30fce06f43db873d0e6b1cd40644e279d2e1394749473d8e7a0ab41578f391d7a3d0a39ed3611e023c1475e873c867f0cfc0df817b1c4e031c38d803726c20aec73d80c702f205ec98f8233257206840c881931d02110c22492fd1d2639cc720928b24de3b5413581dd04ae1dcc422873b24093a06935843d1ee139ee98784491e1d1c6e15d931f046600dc9b092b901b6017c35186251d7a3d747488f051eae0f640c9815b0e1e38f43b9928b108a4dcc38d4e27867e06fc0e0803726c239ec7138e538e7a49b2713c33f046600dc9b092b90342017c064872d0e5e215c42287710e7605e40bd81bf263e08cc01b9361257206840c88193240a394c713928b1d011c3e0c881931ce238f4945926f0e1e3b4278cc233006e4d8495c81a1263e3a1478c928b271939ee15d931f046600dc9b092b90342036c35186251d7a3a447828f3903260ab471e928b26e64ac4768433f867e3b8a38dc71b00f10cfe01b82bb067e399e06d86a50f664e1c7ac93310eb91ece75e8f590882)))) (q (q (ReplayFast.packedGroup 6 0x189403692130b3a4a547608e4d1dee3b941ec8301077a31ea726c1ad02ee023c01b805f0d4a1a9c15880c90e5a215c3e88ee107b23d9c78683f308220c04726892f01ee0372770c05f01921cac42a87df08ce3b4411f82371ece3b84208928b1c993b4602f80c90e56215438b8077000a1d8a760c1ad011e017c7688ef51dee0f647608ee4a52b1a9c04c82651ea30b1406e4ed1802606b4047805f056203243b1872d047e08dc42b8f671dc21d0c3b88c09270538f60bc8e3d1e72116492e4e518dae3d926b5c6b50d4a1a8c3598e490dae14ec23083f31ad64c3c9b384349c933d9478583f326ce10447244e3d82f2017c0bb8e3d0876023c0d684db019239447688731106e202c7a881ad08763a3c90584a71d2d394639688570ee21d0c0d6808f24d64aec6048e509ea306b421d8ef524163be2728c72d10ae1f4421d80d101aa05dc047926b07e6102c20684111ea2394402a80b09e8f07342354ed182ee1a9435186a71eb23bbc7af86d719420c04782935f1da208dc5ab4e3d835a10ec06a808f0d4e115422c8f531dde0ac4064872b0e5a215442b87230e861dc43e8873707e6001c6048e319e0a4d9c1328e3d04d6029239bc2b101a20354047840b081a10447a38e3d26ce0154782873701651f3e0d6808f00be001c60480771e0a08dc9af8ed082f3023c02f83ad087e0f3c0bc92c909b638c479f81af0f9d38c61d681792592136c1e7843f011e017c0d687cf81921cbc42287c90e350d8635886b50ad205dc35286a71eea4aec2b083608e370eb41d783b506a60d6c99292f31ed105e60bc8f3f1dda06bc92e843f02ee023c02f84551e760d6c38d8e810b463d0238dc7c70f92215c42287d10e5e0fcc06484110556117671c93671e0105e621f83ad011e017c0d6817909b61174064872f108a1f2439588550fbe1c5c06a83cf087e017c35283af06a6001c203807508160734232417988aa06b406a83cf087e023c02f86a702f2032415682b10e363b941ad936704ca0ebc718826b0f9e10449a38c8ca52710446b2417980be1cb43978857108a1d0c3e483af035a05dc047801106b605f4180871a82ef03a401b9295252605dc0bc8774a5d70d4c1ad93251ec54a4e0bc9293006e1a940bb86a325d615742af805f079e4974983c43f0d4618942ce9306a4f311341d6805f24f20d4c1ad932525e61c341da53258d4a4c8e04d8408a4f3113402f9279076d4c1e98183b4a60b4b2492e53038f8a21543ef846aa5fb0f3c02f835b075d4bae0bb92d788b649720bcc0e902f14b5622b8f56a59f01ac06e52cd9c8a4d9c78452c98cbe195c3518e7a82f31a940bb86a3006e05e4229855d0d621acc0f086349e870f5423241e181361a942048365004e101435980dd01ee47ba0bcc17703c24b5c962817903c20c041f786a726d50ad632f86570d464b220f0c179055a06b40bb808f00be032439688570e861dc43e882b51e860784962c49f1ea53d0e15a8179055a023c0d6805f01921cac42a87df02ee1b4c73e91db1e263d0c7478f53095a3a4a8edc6a50d4600dc2ae855f1ebb08a475e846b07b23d727a1c6a502ee1a8c01b86d30aba157c0bc82ad011e06b402f80c90e5a215c3b8872b10aa1f7c180852f1e26077c12e83ed1d1e47c474dd2eb1d293a3e0d6808f258939f624f8f5e9c5f017c35186250b3a3d0c7b746d388ae116c7af42b582f20ab404781ad00be032439788450f921cb442b87d10ee21d0c18081770a5e1a6415a81e10e1a1b4c1d7470d879e3d8a369c771011e004c1ae825d0a26176c8ed41e381a20b1a0f0c301055a06b404786990d461a9c27384e11812178c1fa825d04b632e42fe81e303c21b4c8eb42b582f20ab404781ad00be032439588550fbe05dc01b86a50d460ad47b4845b0aba3d8c2af8e8e856b05e4156808f035a017c064872f108a1f2439688570ee21d0c0bb8c09056a183e02f86a307d20edc2ce86251ee10fa622d8f70856b017c1f4417982ee05e41f282b50e1a3c643078e7d24d51c361f2930f087e3c2215ac6a508a6026c20480330d4e09a435286a3006e114c2ae855f013610241b28353080a102c1f2930f1e0638bc1e587c510aa1f7c2328f0882f305dc9668179093e1c320bcce9b056a06b40bb808f00be032439788450f9205e49b08f071e2a4a7624f8f049e2b4d841ad8e2f80be3c241f4c3cf075d05e674d82b5035a05dc933817907d205dc0d6808f1c5e3c4e24f8eee9c5f0ad402f80c901321a9c132826b093e1cac42a8787056a3c4c11d82c087d30ad404781ad00be032439788450eca1f241d683e91de24bcc78a823b044a004c1db43e9811e017c064872f108a1f241ad83e9075e0f3c77943e986b6017c064872f108a1f2494e41798132023c02f80c902ee1a9c9af936704ca09a413581d902f2127c7a9872d10ae1bfc39588550e46023c02f8ed11c7a00f41f44179811e017c064872d10ae1bfc717803d259e3bc41ad8178a59f017c2d282370ec538be39688570dfe023c02f8ed51c5e0d6c01c8178a4cf0ad404781ad00be032439788450f923c1c77292671e0a12b4967526780be4b5274dc177259a1a9c7878f690132499c77c92fd0e1a0fbc2568e9b05ce05ec5ff52fd9e1e02649338ef9065a136c0d6808f00be032439788450f924bf47af84ad258a3a6a97ec35b25fa) (q (ReplayFast.packedGroup 6 0x183c34c840905620d8239bc0e101da4b321b0c0930876017c064872f108a1f241f4836125a5183e08380370d4a1a9c757860f1e091c3608380370d4a1a9c750860f1dc91a6608380370d4a1a9c7588f070c1f4b440c743e9820e0ae41f683e8881306c40da8e97042e3ad21f4c093079e017c19fc0c91c6a1caa172cf0726be3b52083c0e9020d0afe95287c683c30b9415f417780b24982084c30105ce2fda083d31f006e0424083843b067e05dc19f843b088a112c35286a31ed63d8c0f0855c867f10ec35286a3087e110c21e861124d6157475e81e11ea5041e0d180370d461a9c1a6810682ef08a492e4107820e1024084936102ee0cfc1148f3d1c923c243078f70867f4b5419f8f0907d23cf43d8860f8d4a1a8c35383010dae32821f4cf71067f11647ab4107a4a21024084936102ee023c01b805f0d4a1a8c08383e91ca60324396872f10ae21143e887c91e7a1a6419f8e310aba07843ae870d06b632743074699811e017c08493610812041c1f48e530d3203221f4c05f0d461894784859d1e7a4bac7b782ad07a24b7a083c40902124d84047805f020e1b5472980c91e7a1cb442b87d108121b54084936102ee023c4f48e3108a60fa464e8f628dab116c7b54107881204249b0817700be041c7298f3d011e017c06484090d3305dc35286a30d4e1cdc1808ca10dae3dc2083c08f0d4a1a6435186a708aa3d8c79e8f0906b60ab418080c9193e328439685df0bca1b5442b87430fa2041c0be44098346390420444db8ac22762204c4db0212023c02f84090e7a032439588550fbe33bc71e8e490eea3cfa724d36102ee00dc35286a30d4e1ec42ae8e7d03c24a741808c9f0bc64b123d8c6a50d4e3d647858f7524260c043d88f649c7b3af48ed8f5899df023c02f84db0212102439e80c90e5621543ef925d09b604242b08f5c8813136c677840924b90cfe39788450f921cb442b87d10e8604249b08177011e00dc02f86a50d4638c42ae81e1075e1d74008833e9c6305dc0478f751e163d3464e8f6488130f3c1d6810926c238bc2048f3e9c5f0f3c01b805f0d4a1a8c2ae855f260d10260bb806f0d4a1a9c7858f17060210247b24cef879e04249b08177011e017c6774d6b88222682677c52f02f23a62204c92f18f61014204838507c532761ad8f1a89b7136c92e49e9a6c23c2c229875d8e5e21143e493611e2a3c1a39bc731106e202c0bb920b2575041e08383f28da706b40d78f3e82f31ad435885610ad205e226dc10900d6187c11841798d4a1a8c3538c991b7636dc129833b1e01042601b86a30d4e0d240bc8f3d02f205dc01b81090876136c15a86d3093e3b8a369c44d1ee1136e21d86a509b64e1c7ba844d08921d744f444db88761a9496492131d4a3daa084c1ad02f2023c02f81090da60ad426d80c90e5e21143e48f7124f23c4c08481790da606b4047805f056a136c064872f108a1f247b892790a5e3a3c74d46d382ee1a9432f86570d461a9c22b845b07d24b5477985c10b4a32746e3833119dd04260d6808f00be05e408486d309b60324398883710163dc47b581ad02ee482a369c037259201b494a8ef31e120ac40ef8e2e821306b40bc8177011e017c35286a30d4e035436984db01921cac42a87171ed63bcc7b886d719420c04784935f04d23b6400e802f044e055409181311ced041e28f8109020e475a369c1ad02f2023c02f845508b23d8c7798f5706b60ac4064872f108a1f241db83618b463dba0bcc1790e6e0d840bc80370d4a1a8c96b855d056a157c3ba83cf26061b4a69dc7c71587215c3e8436182f20d8439bc43b087e110c21e82b524d50d860bc8361056a136c24f87368f9f026406e4737856a023c0d6805f01921cbc42287c90da63bbc74784a31d211c6e04d84048da7017c1e7871a86c306b40bc808f00be115c22d845309b6032439788450f920d8477792fd1de10d8604781ad00be032439688570fa21dc439588550e46114c22b80d502ee1a9c1b083cf0da63d4c39b83f707e6178c0038e3086c3023c0d6805f01921cb442b87d10ee21d0c39588550e2e116c22b845302ee0d847a987370f9e0fca1b0c08f035a017c064872f108a1f2439688570e8605dc1b083011eee05f21b0c08f035a017c064872f108a1f2495d92670b4a4d7c3818e81046e3b520bcc08f0d4a05e471e861106c23cfc7768f39035e01b4909925d006e1a8c31292950b3a3d0478083d905563b82308c6a5088210f47434361835a38f40bc8177011e00dc02f8e4d09b603243988837101627a41b08ef51df21b5c29dc5610a750d863529213011e06b402f80c90e5a215c3e881770d461a9c1b08ac31a760c046508e49035a023c0bb872d10ae1d0c25386109a771cc441b880b0e5a215c3e881ad02ee023c6b592ba95870f14036808f035a017c0648731106e202c39788450eca1cb442b874302ee1a9435183530022004c1e1817d0b3a0c0411587631d1e4aec19c8071046e482c5618ec702d23a5a1b0c6a524261cb442b87d102ee023c35186a71d8234ec1808ca106c2392678d8e509a771a94909806d0e5a215c3e88177011e00dc35192bb1c921b5c69d9295261e0fcc1ed840d1e053b0639588550fbe1c5c02f80071e8e01d24f4c6a50d461a9c7ac8f5f0dae32844f48301252a3c12726c177006e1a9435186a72592) (ReplayFast.packedGroup 6 0x13490a876502ca08ac1738e7e8577039c3b1415fa4ba057c7768f3b006e382415d8107019e035c06986b50c9e197c35986a71e7a3d04172824d26be4d9c134845d1d92165421a801d082208e40418b3b07ba161479b42e582be3cec79e843d020e036c35186250b3a3d047768ebf00c600dc70482bb011e06841b084db0ec608e4764804d077a47a2084c049019e035c06986b50d6604220afd25d0576041c0d080db0d4618942ce815f1de23d9c2538e9305ce0fa4172823918d22bca1f4c2e7020a0ac403181df07d1057e08380db0d46189415d80cf01ae034c01b86b50d661a9c0af83f126ce09a421a801d0e661cdc39e8dfe8e6f0b9c9ad473383c205ec38643f182be041c15d808f019e035c06980370d6a1acc1b083f10e6e0c043998dff0092042608480b08e67036c3518625019e035c01b873305ce37e4024873d877a020a399c1df00c6036c35186250b3a068435a86a50d661a9c3868bff17ee08ac21783ef0ed201544068733019210141ee91e88e6f3c247728e85087a03c474743f18d6a1acc21a92c706021c349ad82e726b9057e08380cf01ae034c35383f126ce09a400e873702be01fa39bc037032637ca1f8c107037e0aec1d683f10e6e0c040e880cf01ae053c94047378d621ad42b486a50d461a9c78492711e1615846208dbb067232621f8c1bf0d6a036c3518625075a033c06b86b3086a0fc418081d1029e0ef404341d18d621ad42b480370d4a1a9c8f08e1903a23852386c6a50d4e2ffc5fb83ed17e50fc635886b50ad21a947848e3324e23c2c2b092928577041c06d9304820f041c92e415f82be3952083c6a7020e026413480370cae19841f8845b08b20aec3868dfa8577041c1f8845908b61a9c04c8269006e195c33082bb1c121c3639b84ae87e31a9c04c8269004a4a5215dc08f07e2041c04c86a704ca09ac134936726be4b6c977870d0e6e0aea386c0370e1a384239bc02f004a059c0a9470d806e37fc70a8dfd1be60ac4020841101ce102697280a4820f041c92e83f18e1a3aac0d8840907e239fa386c1ad03561b4c74683f1895a0fc236ac04b009239521f4ce5d0455041e083925c821310bc1ee8082820f041c01b86b50d66042415c8eab1d6237ec7508e7f1d66019c07c82e70576116406e80950daa0fa2084c1070e1a0aec03683ad08b2127c35a86a50d66042407c80dd012a10d439b8f3b24ee3cf46b58e388e6f1a94353830111f224bc4a089291c4e0fb41738ef0821300dc35286a71bfe37e470491e102111c3601b86b50d4a1acc7008f011e0e3b94742806701f20b9c15d845901ba025448e89130dab10d41f689088577195c33083f1095d041e083925c84af1b5c15d41d18ac23262083c06906c200dc35a86b10d66041c15c8eb11bf63acc07c80f104ae4b2406e84ad012a0fa42b48eb5086a0fb42b089a4820f041c25392c8820f041c1b0845b04ae136c30881d101e21b52308c0f11ec5074635886b50ad2074226dc0f11e79074627286a50d4e0c040e88c98880b00dc0788e14820f3c1c2028f0f08923b940318ea306c24ae426d8f0f08923b94031872f108a1f2430884ad1e0a0d6c08383b68c231cc441b880b1e1e112478584e51ccd136e06480f11e1102260b38088880b3c2401b8e0101f23a8c783806906c21ad435286b101e2095c96580dd0ad23c2c27284da86c30d8415682ab1dd90d861b08f0084af116496d845b08764ae4064872b10aa1f7c202825705723aac7588eb31d6a07842b083ed08d1095e21d845925b6032439688570ee21d0c39588550fbe116c06882c704d6095c1808f3d1e7e3ce47a0860f879a4dda12bc257001e077c0be8ef109ca3bd2202c731106e202c21d8f071d463c2478584e50ac214e21f8c45b259100de7208036876710ec2228ebd1e7100de01b931e86bf0ecc1af8efa856b1164257414586b64a6a01bc03724b9041e78785a51dc900de0838037056a05140f043e98d6a1a943598097012a026c71584351ad63ac21b0c2b11dc905160838037028a0ad693e8eaa828b041c01b836107e20514083803707d20ad475e927d1d5d0ad635283f1028a4b2490983e90d4618942ce860f055a0244083805f056a102430880c90e5621543ef84051de23d9c1ec8ee0880b0fc408382b907da47c423383d90ac23dca1f4c6a307e20514312859d0c1e0ab4048810700be1a9421f83cf1c5e102406483e90e561cbc42a88450fbe1f2493684671d6a3d94205809708090fc6083803701da0d8693e8eb2828b041c22d840908b2115421d80d901aa183c1568091006e017c35286a701921cbc422873b06c21c341f88eb3042e063c74a80fd021a051473b470d820e00dc35286a71d5e063c37fc02f04590fc6083803700be1a9435383e91d62085c0c78e9301fa04340a28e7286c3183c04882ad020e116c204843b00be032439688570dfe116422a80d507e21c3477983611ec50fc60488107057200dc02f86a50d4e3abc7778f53031e077c1f880fd021a005401d8e708e1b041c22d840908aa10ec06a80370d4a1a9c1f48eb11de2085c0c78e9301fa4aaa307c107006e183c9b0927d1d451a6694f87168c1f1cdc08380370d4a1a8c30792c90c4a01b41d692130b3a4a549878f091dca3c34049843d05620f6424f84091dc1183e39b810701aa115422d84590e1a))) (q (ReplayFast.packedGroup 6 0x25c35286a70766063403386fe8193041c50f80670d6a1acc11680cf01060f84217407f82f2041c0ba803701924d841af807f119e382479d8f1100c206940c5809301de39ac07f8157045a06ec1f4928e80ff041c01b818f02f203249b0835f020e01fc0f043e9888e4cc2116d27d020d07860498217006e380c0778df900c206c49998df701fe055c93e81bb1c32111c94740c982f2041c10b8175006e183c06488cf1c123cec7768f11034a062c04980ef054a39ac07f815724fa06ec79f86d1251d032608380370192063e03f8e108193041c0bc80c900ff05c450f806700fe033c93e418b821a05ac3fd9252819307840ba82b907de024c77382170c1e025c01b86a50d4e37fc70180ef1bf20b9c0d880c90e5e211439d818b265a37da0c5c0ff02ae050a0bcc179020e062c78f80371c12287c03580f90809062e0bc936100d6041c0ba86b70d660fa40c582b924c608b4118829f031e0074017859d01ee020c92983c501b606840dd83df1e5205d415c81e1012e024c1f7845d00c23cb47928f3101e23bfc9bb445d842e025c74a8e971d2203c49bb80651dfd063e0bc9361020e00dc7088e01031e178c70f43e982f20fa407c8107143e01ac202c17100fd0fd601883a887d305e408380371c22063c70f803726c238042f18449055a085c6fc8061034e024c70a840501921cb442b87710fa2062c1358259002607741fa8dfd08224a2c6f9418f834e024c9b0806b012e1a9435186a708ba13842ce8625045e036c017818e86c300dc7034179820e05e479d80970d4a1a9c9a980371c12287c03380f900fe024c0ba88cf034a085c30783611e7a136c21e80c90e5e211439d8f1f02aa069401b8e0902d64dc21d9c3b303c105e692e8107012e1a94353935302f10ece1f68e8b0c220fa20bcc10702f203e403386b70d660ecc163829f00924c4426080828c230b9c77543e987d23012273c20123a50ece083821702f203e41b083b3012205d415c804d242a47a40aa83c50c220b1c945826b1e52193c0f0860f07de0fb474581b10192139c395800310aa10243ef84671c8918460bc804d02e24852307c06100c63a0a273c0c90e561cbc42a88450fbe1cec233814305ce3bca1d9c067042e3c1c77293171d0a3c24049806305ce10f407880c90e5e211439d87650766050c0aa81571cbd0ece03186a301fa003c929822b01b64b620bcc1750572085c04b80370d4a1a8c3538dff1c2237e403182b10126069c17381791c3e11242f18e0126724d7c9b3826904d637f46f9802f01c60104204925307da06ec62486d71c3105e60498063006e1a9c70a8405087a032439788450eca05e411581d903be09a47004179806e1a8c2ce862508b238742d18e0e820f05e4758810726c23d2c22e8eaf06b611147558ea3055a4ae47598eb7079a019435181a701e20324395872f10aa21143ef87c907621674312845b26ee3ad2114c033075105e698f925d02f2041c03580370d46116c22e86250b3a08a47048f3b07663cf426d8f391e8203e4032835b079a0ec43e288550fbe119c20686d31e6d08a608386a302f2116c312859d08ba4d8495c81ad04523c1c7b186111ea63d9c1568065087e0f343844229835a041c351817908b618942ce845d26c24ae427080f9058e1b54180870d09ce0ab4135845d0c1e03e435186250b3a01ac07880e30c9e08a4387804906b607740419355078a1de49b483b08e1f3b641468e448e1b117422d86a700c2019443a8e91037e4b3a273c60f09cd1b56307936100d63c247868f0501e20f34032835b07621f1442a87df08ce103478186d3809e0f84041464f81e2038c722460f888a4b8a273c2ad01f206b403580c90e5a1cbc42b88450e861dc43e48c09045a00740158083259e0f141d8870e89c300dc70084051c2a383c70e82ad087a01941ad81d1879a4b7a0bcc10726c24ae436981d11e763cfc272925d1e7e111c9b0845d1e7a136c79c81790ac2019412bc0c90e6220dc405853883a3041c9b081d11eca3c1c18084e104ae3da2270c0371c2203e403586570cc2117425781670daa01fa0e8c1d124b9096e989825c83a31b4c08393612572074407c845d09c2193c38682c704d6096c79680f101921cb442b87710e861cac42a87df1e6213943998f050c1e3c3212dc0f9058e09ac9b0870d09c21b4c27380c90e561cb442a88570fbe1d0c3b8825b1ed63c24272873386024d54007817c84b71b4c9b087331e163dcc7ac830126aa0f3412d800f08ce0fb40be473389ca0782386c2ad1e163c2427281788c9f10ec22287b289cf03e403580f101c639140b8928089c31ac435a85690d4e01947828f591eae0c042b0893088bb116475e41d1806e380418081d087e3019c026808287d31a8c386833118610b9627384e123ad0aee11a927482bf026435b86b30d4e4a8c13241078d62041c98e41098e620322083c6a7020e034c0d0815f1d563ac4750809300c60ac40848f4b1d724d7c9b3826508923a7c715826b00820aec07184088577104475941099d420ac40318eb10126068406d80d30d461a9c3128eb71d66167421e810926be4d9c1348e9f1c56076411c82ba82133ac4759843d01b61a8c312859d1d6e4b240498ea1006e37ec0d082e501ce042471542e59d46077c1588063006e37ec75680c904721cbc7548e9f108a) (q (ReplayFast.packedGroup 6 0x1b3274dce970ffe1da472288030f461a8c04780910ca6196c366864f0d2e0cb471e8309142617dc49d832911d938e62878e389d2f25a44f88e831d2b151c2b449198d0224648dd8a169d27212c8dd4e458be23912748c12b033d3a3e3c2827a9d1b0c443664e8b8d12193a743c7690e153a16188893a9d07023c049850b0a42149c4ee8e39138d39fe1858e7da6021d2a73bc8ed0bee284a4b4c1d312d139ce35786370d2539c642c82cd26020c2a735c5510c9d399e49d8e5f859a0c2a72ec6051426281472ac09301223902729c84b105d39468f586929c9b0c2c724c7a910961a4a71ec0930122182c71e4e45812602442ff8a05142639062b785ec9c7b17ac5094e3988e213ba36ac6890da938d603187cd25ba4a0c970800b044938ce04984490bc138c600d820c9c5f1b24365842e9c5714942834e2780aa02c21a0c3010681387e38d932306ca47ba70ece1f0356387270fce1f21b606cc8844e1f836206b40da90dc9c3b06bc0d690e69c330d6c1e88e1587621a6634c80769c2301843f3920302910cf6153834f0679383e33782129c1300fc075824707ae01da703c41300861022701c69900e9380602480b09bff008c0c44dfd8a9e11f42804dfb836e044c0c34df98b3e185a6fbc66b03d600d42ba82149be706c417381429ad7039c021841b01490da6136836899df16ac2d7866a99430dbc1b6866a84b70244156830104b5327694282248317062c8bc4c8d8c421a5a634c3df010130c622085e098131e5416f4bf780d206f406e4bf38d121bd42a3864e943f06fc0a949e98332417a4d2c1bd068905ae025816a90530aac0ef809100c620a2498c4d902f924be29586cc921307048fa48cf86aa0eba43ac05b074521a61b383a690cb089400983b090c70b341824861904e01ca42fc3e10109217616d92450f760d4214ad2010e010a4e14a82930d99209e413871690b70d8c1d148578d921afc31a4855854a1684906822490532c2c3bb8828909b0b54098416b82d64a9a414c82904b90c0e18191d6908b4c2c03b484388b20d8c1e1481b8356206a41fc5a3107b0d541d8483b8d121a5a41cc10b02a520de0d5810526110a6e22c80dc852f0a6c364829690631b941a5482ba3fa163a414c2ff0689209e95b87d48f130d8c1d34369854607743c4825886cf0da41b3866a90431bd434485470d2d206e38b92b7261120663ce87909027012c95348118ece48040a446ef82b61bba407c105029120360d7929088130234204476380c61d8a38ac69b0e291bf603286fc90170694958480181224d523fdc0ed1e851fd622093768fd70a9c93447e985623a3a3f3c44725a51f6e34d92ec8fb3015c90747d5834a48123e9c43f1db91f460468c8c8f931a8498c47c58d424caa3e1c69b23891f0634d923c80ef017c03b407380be01ca03ac05f00e901e602f80788bdf1a742f745eb8d3a17aa2f6c69d0bd917a634e85e88bcf1a742f344ed8d3e13b2274c69f09d1088e0318222814b02340524259812209620bec08f02f90ec603283b0875f01941d743b780ca0eda1dac065076908ae031822a844b018c112414980c205220a3c061028d050e030814287e7024c1f943f781260fda12ec09104b90fe604983f88db31a6c36c43058d420c12277c69f09dd13ae34f84ea8f7f1a7c8e3430b8d420c2a184c6a106110c1e35083068db71a6c36d47b7909a210a3d0c84d0f411ed642688188e1b217438647b390ba1f523bec85d0ef91d3642e874c8dff211437f47b1908a209a2f0c8550bc11ebe3e087be8f471f043d7479b8f821e6a3c2c7c10f091d4e3e087528f03204c4084779902620023bac8130fe91dc640987da8ea3204c3a84769907a20c23b2c83d10411d8641e87d88ebf20f440d464b90d2192a3aec869105511ce3db84728eb31edc41d47438f6e203a39ec7b70fcd1cee40688388e6f20344144733901a1d82383c8370e0d1cc641b880a8e5f20dc3ac472d90ae1f0a395c8570ebd1abe43286ae8e1f218c357470d90b61aba385c8610d5d1c2642f86ae8c9720fc32544738fd611ca383c7e908e5005638580148e0b1c1c00a47018e0a005237fc70100291bbe082806125591bb607a8049254d1bae35187a28dd3026491146e78cda4882130c09904c1100604d8400816f025405b40b3812a02ca2cac66f0b29100e04d8402880f026c203422f80d608ba118c06b046109a604c826884c70264131426581320992133c09904cd1b5635186ee8da71a8c37646d18d461ba2190c6a706411a5e35186e68c9f1a8c37545038d4a140a282c6a50a09141e35285068a031a9428043c380da0f0a0a9c06902a502060338080810f019c04340b1812a02c2057c095015d02d604a80b48b2719bc2c9459b8cde166a2cbc66f0b2d16663378598892f19c424b408380ce020a308c66d0d2d0c9e353832686471a9c191431f8d4e0c7a0c4c0970311061e04b8186831b025c0c645098d4a14220bcc3e502f1183e02691e8806f00dc70c44e1806e384226dc0371c1d117637a86cc880b3e740cb8f8a87df1e5c1f4c83d0f010ece07592f486bf182414c42b983260644822422d846a0b0210bc7df08d107862ae847d0a0d063e40687b4831744fc17390e282f3494403f41078f6e1f4a064c04d242901fe03f8f2900fe3c7c083807f06c203240ba82170572) (ReplayFast.packedGroup 6 0x2da93cd131227e178c8a35277843e451293ac57324e30ef42de526d80721022935c11f05bd327664e8076a4d3187431552678a323942931c6850c21498633f857123ad497619686eb8d0e1baa92bc3391e85494e01592aea4a30adc13e50e38a52438a91ec20305bd488e3ba848aa443182c36d5099a132064c81e50db8a42436a90ac849248a13c2871c60121c5483e16e920d8f36214c349520b8a3e144c4d05205812a006404c802b04260a7a4a4c8ff12260c044a451e98b16479e3af8796a3c30b2c09182dca3b70b2c16e51d5832640d28e8c20323a5471e19c87c2a38b471446485c3119947162e585d1140d284e50986ae9293025404b8949122544263ca933ca1cf2124922933ca1c7026c04a8434a1bb15bc2c550db8136025c2a1850491ff23fc0c988ff012a02640c89038a137034c04d86a3069a01fa722c5150e1e1c243ba8e44a12f11c4246504f8136025c291904e912b048c0958894a1231234845c2dd20a71e6c3fb504f88ee141a4bec019005608324a4ce0f05ce422c0cc904e82c7058c4a448f982f644020b1c16311f200a40698153098625f2707c095012e42540cc905292fb247c19789789243383c14f48ff812a026404b90550332425a2f4c7690bd1058e4a488f902c625f4490833111fd25f6197833912f9058e0b18949065a1af434484a30c9d38662228e18a11f0a7c00c802b0425416674385e89eeb026c04b8f5788fa15442844f538d421c327a1c6a11e85252606983450052054c04a891302c23d4c04b91009227025404b89491ead058e47c802901a6054c0b181691eea244a7b9c4710a624772489c02901a6054c0b18f691225256633c8f72922723e4489867905a204f40698095068a256419782ef12920c1c3d3879e9eef3dbc1774f7582f6025404b9057033242627b9c2ef1ee31a4c7b7c71310a53dae16691fa9ed3026c04b8f6788fa141a7b2c03900ea4d643e848f9926a23e27b1c7b710d93d7e2388f5d9d561c227acc8ed09153d5e84d819920b125260c88193207d24d601480d302d2054a47cc92511f2034c1a28095129224d47a9c19320f1252604b9101126b074c1978333126a2fcc4a44f4d83da08ba7a5c3d7048a16145964f478d3617dc30692569e8717dc128885926020c127a0c6b90d623cfe0f981f50cd53cf633581f524113cee04882a316153ce60f2822e87f311141ad83b71a760fe279bc5a507693cc620193231e5b14943ff4f29848e4512792c2b1036a4b8278dc1b90636061a78bc67b0db53c5613f81e704cd3c4e026808090cf219c4234f11a3a21a3a787c56f0b1d3c363e780dd012e4822785c411081a4102784d1eb2375380e70183ae9e0f10fc1e786998d320ed21b4c5e306d13c1602b81369e0716cc1174f0181fe04148194eff80c24a3a77dd1e726a13be60ef93509def016c01a4ef583ba09cc9a84ef181560a7250dc45114353ade848849f211d051e0d292c1028d3a6e0dc831b06893a0e18d82669cef12c425c83a285230a4407b80b28f7b48943de4e3d867246ec8e1923a942f15b42c549f18a4e1b324b4c6f70c2104ee0868186826b04ec00d81348843108450b8969097627c250dc36b0785284e3a9819e940b1ed441749dd8bfe18d21d5c5ff0d990e861d0801f0755271e37b86cc93530d941d1498b85961e6c16d48ed8eea1c3a210c42110923a6a210c421140a20b450987b38be63952369c535102e1624322848a884310844f886fb11da3a6c42486dd084227c474187b31352262c2ff866f0da61b324c5c08f01261a9475b89dd0732262a369c8ed1d3621243d386dd084227c43d989a9138e1b4c50d869b1c7a39dc38649c79d06144c28e89dd1de2271a779c477092d0c2619883088f67147c74d884b0da6286c34d87b30e113ade04780930cc21a9424b89dd131738e44e347b38bea284a210ce9b10921b7447687b30842271c3a68515011e023474844218da6286c0478093011a3bcc75b8ebd13ba148c24b8375072a0e644c589a908c21082779c50b0a1a145c4ee89a91de311dc777c399092d3b9e2fb85eb90b21d742f54ee585960ccc1774ea98e161da42f64e5d8eba1dea476cea911da14744e348ed8da6286c33a86931d52147c4d48ee513ba19c4352850b0d5a024c046809110921df43d3882d1cba3b9c3668e3d11da09ec0fb8a131caa17b4502856b1ddb0e642cc4ee79d52146437d89f09dcb144c7544ee38f523b8691284f09dbb14bc2814ed99d6a123276ac7f10f513b2619683209d8f0b2416e4ec18aee00d275fc6c90d7e18aa75ec53109d93ade047809308de11dc27789dc9d6b1dd442886929d6738e4756c4710ffa3aae3f8848c9d53047c047808d1d363a96424874d033d3a6e3698a1b1d2f19d43494e85872210e2733c8490d253916425848d0c761a4a369c6f30da524ee2bb85750069246623b85008fff11f428146d394261ffc4b489f11232277429085431d2e200c3d186a3011e024474d893b0a061a5c369864d065a1b341848e848fff3a5c3ff87691c8938f604780910652399a48cc96913e2151c74b87ff0ed225a44f889190a5226a441d80910c1647545094919923224ec50949199d2e1ff442589190d2d24ee74b87ff0ed2391440187a30d46023c04980910c1638f42f785f70be6191c4768a05061619bc49d8e9f8652))))) (q (q (q (ReplayFast.packedGroup 6 0x125a099c3cb026601b403388871ffa3ffa443c1330796434c4434f9f80da019c7cf9013203e0f4c8114f9f9d6e40641e3902c9f331a2c2de4eb7879a405a443c0671f323e7a1e5ceb707ae0f2c099806d110e01b486990c8a1831a2c2574f9b84ea029275bc06d02660f2c8c190d321810f2e099806d110e04cc1e583d11d6e05bc8624eb782660f2c1e8934321891fa629c87430e8104ce3f48023002e04cc98e8f9b1d6e019c7cf531d9f36019c1e783cd1f413e6e036931d1f354de639a873d08d14c7698e87e8a6ef09448da537580da01a433290b38cb212ba44cc79b05c11fa603680670fd2125444c8f968fd3019c85987e920020f448c947e9a166019c1e787e91f2d42ce03687e921654dce33493718cba12ba9b7c68f26db491c16e536b81ae1bd41a553678bc23bfc38b800300e53d167aa83d51e894d7e0ef8762a5cf0aac973535d856e08ec88a535b90ce1e929acc329030d4d5e0208408a5fb08d497e5355a5f2476a270c027002e19c433783a682f305e427050978a1e425a906d20d09e14c7624a816f263904ce24a816f02653ff680183c91ff94d4e31e82dca6672124863d24523b53e6e0338f9b218e0f64864509da13a064c821530f847623028d4c56313d5462e3e592dd24024b840049308a02f0f2480b51738ade17cc2c551498ae61652874c16f05f9434e0b79342a05f15b42c4502b85624a22777c3cb23513ade1e890d29153491417045bf8b7e19642dd489d834a40c244cd0b307a242ea443c88707ae0f2c8c64887a3060f448c547e98046005c09c403780da019c3f480371ffe0f648c644638332064482e4037913a0f543f483c5110e01b4034803708c64d4c0ad90e8875719bc1d54463806e22743f4806902ba056c75b4037913a1fa42308463006e0f64036806b00d2005c012914f21da432407f87d50e724804392871d044e0ecc8969173041a09ac14687d12105223e23a88738a563bba2b1c68b261d117e33a86d8806f22741ea83d90fd2117c2308463006e221c0b788a3111e226434a8849108e14d48e08873023e0334036806b00d201742b18491112619c42958495234643a421c91491f82465c92488a90de61b94366863120430a3c1634fc185ce0ac40a3489d8fd2019c03690211f82117c231889d02aa05bc7cd806700da01a47d581a501fe01ac7ed80d71dfe0acc15582b1204a3fb480386e506920c6c807c1911f753f06033806d0126023c80e8fbb09fa37fa44ec3c5110e01b43f4806709ae01a47d5846120460f4c80993531f36055c451888f0b9e0e6444e47e9878e0f3c1e6845f08c2118c1e2888701b2035c0358067205e400c7d98fe320324d5499984d702aa40ac2ae86f30c5637fc3728fc10fd2403a999c3cd079e019c44383c5078e40649a98fa1205e3ecc06c80d726661bcc2ae815720554cce443902f00ce0f341e783c720320f149aa8fb326a63e8407f806b1fc6036406b862b034a055c999902b05621574372900ea6ab009c00b86010bfe0e92815c3cd079e019c44383c5078e40649a98fa11f6640ac817535382de125426b502b834a136407f819126123f0439c84fd15864d0481553138d0e4c4a9a3cd3b07e54d161989248a687008c00b8130a6830d6c1f9529183564a426ffc0d71bfd00de06c80d700ce1a8c352855d006d4cfe3c98848a677080499e5215a42a1a527c9d33b1ef2064c7c9533b833206447be53339dfe12dc439533180da019c7ff83cd2005385600980051c293ece036806900ce3ecc1e68faaa4c30b2c2fb9260a4c71bdc931517d866645f2997c40b07514c9e2ff8592913322642308601111d3e660368f99079e0f548604f9980da019c7cd83c71f3105060348067264d04fe0a0813f252d46ce38b929f075d40be0368067205e46cc1ec9020a05f0f3c1e6902ea65b181c3665137824e124242ec2cb10b94456036806b00ce3f6c88a8241226d4cae8f382daa64f4c7c7cb806900ce3e9e0ab8fa6a63f056c0ae908c90232044115531d8046005c09b531986661f041a887af10e14c5e4c3888b03aa252a989c06d00d618742df50ef87a243ba443c4c3110e072c0e98898910f25740e68886a57709fc163512f82464aea88bd05309e13f3e0358067225e4c4c88b823f1f9d4c4e0358067047209147ef512f80d6019c8169153046e44ba373c6810dcd4c4611d823722394c3e036806b260f15cc2de49218d8a2482982c71d0f960f3c1d7800700e90cf60d3833ca5fb0a943b146fd8dfa089297ac32906414bce0ed92ef85660892422c8450fc54bb602480f50101217e027885ea5d747fc1e152e588b20f0a646c6f319194b8e1b28400a5bf493495752db89ca05f2407c1ab101d4b5e03081b316154b5623f83730cd518ce0f682628c5f18bc35d8632a5a714941fe8dfca5a303d404152cd8cd64b2e22a92c986e6100a963c70b258b1da42f352c1824604ac55952bb8256224a95cc849102e1622915c5130d3e0b440bd922aa56318743438696a55b19dc34752958bf24a52955c04b01094a8e2b78588a12318ec31e9090a53b11f42808a1b095d4a561bd85cf0b11122632284890b1d4a4e2b98592935316542c9805b1351109e2fe80a30e161d84213528f8a1a14c42744815902a1d742f35285870e0e5c01a43f580360fd2940c5fb03fe0af413e527d80aa) (q (ReplayFast.packedGroup 6 0x180c05b48e991c2102c30180b49157140c334920890c322ac419c20103fa23a23bfc8e10be2024c046809111e217fc504820304f61e0c3b8842506fe0dec4e684b313211dee04780911cbd189e00f80511de6101a2ddc0d10523098c01984028167238436385f1011e024c04680910a5e02cc47885ff1412080c13d877f0ef61e0c91292310ee213b421289e106ea0dfc4e68477135902ce2f8808d01221a7472a85bb016607dc3578e8f106502ce0498091011a41c42ff88e10c06102c88d80b3052245940248fef048a22aa059c0910126446c04690710bfe2384301840b22ae02cc07a862681670234048809320e202cc02486279fde090445545bb9caa17fc3018093011a18cc2dd8263003a079c31380f7210a218483382391155189e2ff8093011a189c430907720cd189e470840b016d16ee30186331caa17fc82a85bb041e43aa2ddc08f011a024c82f81bb0c6621843139085210e098c2d0802503ea10843e784570b7543ae046809320ce21842ff9077a0ee08d4455505591c2102c05a48ab918e080c4554e558bfe2384301869d081617c405c800d000203040478093011a024422984030e3600cc00f836506d613f410a826320aa43c487c90fb01660a4407a90fd21ee3edc1e3824100ee1c5c94f83b111c715c475448dd8b4a1704210483391c217c4049808d0c0617fc4748e5510661dc4212837f06f6238c25988dc91e3180c47850d38cba0c7a4d6c497023e0b824d3c84b0d1d23862ff88e10c02269a470c6010c0617c4046809111c2080c4d690c984f6397472a50c58b8e07fc2fd8a16a11300bc00d8212a1070c8419383290dd1420600683aea0eb394c349506f8cce16f270ad28700e91bf670a86fca0db116c0e086e50ab941962a887fea04f015c09c502186fe3c3a80bc3cf104d403e904827f243140060958d269c0303d47004fe388ee140a09dc1bb02753f7e2bd803486af0d5c20683f29f673cfc134482588a613f42ae48238c060b1a3d8c68b0b6d02ee0de834a800f10fc2d1858303b6175c41288230f621cac94f92a90fc60ec411280070176081c2fe84669f3f01540574f91a5ba0eba7c6c5f90b113d1633b856d25721a3a43bc2cb23ad1d5e2fc91d2843716949774037806e086c3ab8067006e01a47d98fae8eaf01a41e790ee826714ac24b4037806e3d1417e8037096a44bc09943b38db203fe8e1869280bb076c97e4037843604cc1d98f8d1f220f3403580671fc612f410d813307663e347c883cd087e055407f805d098606940788037261221dc4fc92c31f823bfc3ab82a503ae1c4434a4f9182aa03fc0358067204e3f7c222835b034a4c243a09369076e168c8164f8d9f3e0f1401380171f1a12dc1d14f8d9f3e04cc21581990766086c0338f8d079a3e427ffc4fd03113ff632684ae84c30c3c1304ff9834a3fe27e7c20d0b313e7e1d98f9e9f973ffc30d4861811a024c83743b384360f441e7813302aa01ac7fe9153076603a41e7803b01fe3f3c43043b387660f3c1e89175051a3f2a7fec3cf07a206648444ff981de3bfa7d5c6f30d993d160338f45266240027a2c21b07a20f3c8c94efb834a3be607f93089bff06cc9844827904e0f541eb91b0904f46841ec91a4876703fc41340378abe00da10dcfab0266057407480d7019a01b403580690046005c0cc8191043645348759081221a0694057818704d60bfc1d9928b050644ac8ae822703b60aac77d43b38046035c0c382ff00d201b4875806b229a45c47fc83b304764a2438b919b0ede3c6c77c915c84373eac036806907b243b47d583d900da01ac8a781331f560f647fe819900da086c8414827904e0eca26dc5250869086e06b8023031237fc7d58133019a005c05880af04364a2c14183d907aa01b47a2900f0856136c896915f012608dc810500f87b20f5403691a49e8b01b4220843d09b610ac27e91a289b701b48d6421b834a008c06b818705fe0f640ae80e900da3fe426d900f043610f48d644db9ff2033400b80b1015e182406b8023031214940d2818705fe0f540ae80e900da019c26d842b09fa3d148b691a30d9a08ec2b084412512086c8cb936b10ed403e048809322b645bc18d823b251246627fcc06d00460a9415882ab22d63c6c8aa421b819a005c057826b034a03fc0ae80e9007601b402e85e126c64afc38b92e900e60ecc7fc821b202e4d448aa4ffd832201b48874dff9f5604cc03686bf0d963ff42b490c50322403c1ec8dff221d4086155880aa01f01b48409021221937fe2a08dfe9ffb4194099806d08c6419436586c50d7e3eac036806709b604cc7fe906d006e23048078ff8a0db01b40c8910ca0cb3eac036806b20424314840906d006e41949879074a0cb01ac036906d019a2304163823705164192862c1990265408606b80cd0046005c9ac80aea01f03348104ff9a6ba01b488a8237223d3f2e06682c69f57019c036813303323eac7c440378ac200da7d5c06700da01a47d581a501fe055c984873f0f1a033400b80af04d63fe47e58fec9ff3019c03680691f56069407f815726121ce4974806b1fb6035c01182ab03be4d4417f8187201d3f2e0668017015e09ac035806d00ce3f6c80b82831f963fe411a82a501de0b0280bc0cd002e0a1c0574fff8d9e0d2a7fec017004a0a4c10648878cca125a1e5c52b08ea) (ReplayFast.packedGroup 6 0x4c8c1b2837304be0ca48d682a10b2649b2759ce5b0be633da676c12b21ee3acc676527d887249de35e8634a4db486499149c78cda271a36fc1250dbd486600f8212a35b0a249918031031206dc18d831d06e60dc419486a7242610b48d647f9a1ee1fe490c923583a6365290cce910e9e1d2c42592311c721a4c6e047f999ee341c67087f919d947ae37d8568a35b46947fe86b90cd618bc34586248ff33ac43fc8e90a34b1bcc32791a38c9a1b327fecffd0d99468672f923726790a2629282890ffd219e43386928bdf15c430685eea337079c2cc51998b0e123a8b6c9d122da368a8cbc12b221d460e99991baa2eb37c462f9171859604ac8b7d36d237545b601a916b873a45861058598a17b0e441f1428985760a2285cd0b1217a1b5c85c512b892212f492f51158c8e0b7215dc6fb057543e63d48f1ba44a0b72066c0cd015643e273cc7b7105d0aee2928568851305d412682891cf20aec35f89f30dee1bcc78d8c8f1b3a337c72f83310f4e1f243dd81f706a20adc1504f1b825645840958ca919563a5c424924523b62fe24f9c52507fe026c4f98f1b006e3a144c3510f8e1243ee91291da9e37097c0c28525006a0e7421c49f384be061435f852507fa0ffc126809b07ca27cc87d4e6983ee0b8272dc69d21ee1c247548d95244a191c2f64e4984022d724f9c9f321ee27aa15dce79051214943528e69221e0aea2f6c12b05b90aee04d83fd222a3c6c29283ff0d4a0f9472d82ba85b319d472442bba23610e41d3843906ea446c73f911f222a37ec0ba824d081609ac75182810d9a0bd48a992a70576497c96085f30ade17b441788350f6a1e8c747820105b20c2c5844e5b8d4a13fc342912a828f01840a342bb9c42396c03182ba9cf30a247a08e789d531a74754516586621f228b1c69b0e1a21243d25161859a3b8c185515f9ca64ab28aac67523a54216342866a9e834214292843909fe0ffc8aa8f410cb2457c3178f150b29457e35f862925420a828aec8490d1d456e09582e09e833d041345155a23639fc6fd83e5074e093437b915521ee0bd48a992c1216d45660e68a84a2ab0bd48a99154a2af07345445155a4be42de85b85612171454e1f08172a25b04ac8a7508584be0614292843907fe026c8428391073a00d401b81d31295421629284390d7e0ff41ff809b210a097c0c2852508720ffc126809b07ca0e4c01a81d32259453e248914da0a60b824c0c037130142161d3801700b64214876512d92c243dc4b64e799cd2446c73c50ef998a340c6828c6d1a0e340460685c921dd44ae3368fb2a23f07b4134511b803a09a288ac0cf04d200bc0c3510f8cde443636682810c6943f6340864e9cff043409c4e798512149473486a51cf20a047514e798d9a09a401781391cf2066473f4e69851213fc29283fd07fe1a9404d8329030a097c3668e6921f743b487cc035213710e402d9085858a0a8273cce790ac239d273fce430ac2391a734c64d20cd0aee73c8e751cd2396c6fa844101ce06d4158926c851313fc0ba852507fa1a94126809b013a0a1c141842b051202b4055909b05761ae484290ed1cc2166432c8fb29cc3398473f869d1d22284c3a585f32602397c651508593e626e434e8a130be643e44f542bb813605d4352824d04d61b34337908521da0aec730cc8f1b2a39846cc42bb82ea19bc842812b057539862f98e7085773c6c13480dd005e07b40d081391cb6395c73c8e751cd2398403182b101e211041a782ba9cff39fc65350ed83060372842c9eb13e626e42f99084a1370a1c876859b049a0f9487d869d2136074c67050fb83a6339278dcf1b0372008c06e50f9a6ea166287bc69d213717cc84d50f1a6ea00d2877c60d238d43b604e817502563a443a792250fe243ae24690c98c920b72738c6a11ce1426e2b78ea89c9b0b34726508798e239fe09582cd1cfe067a842c69d142704ac50950839a22343c83bc69b20e319d4728506780d201b42575063a3d61a522f5c69d0bd5417e0db84aea0ab147c2134e3d8cfa38f212dc1ad04b53d162e18f4492431b04490502181da4c127ffc5cb24ed3e6e07982c29e4b018c7924f0781da3c1a708c1b31c210d0615683409bf311346fc4855847a215279bc66721053c662f990209e1f01047cd4eb787a23ada75ec1af25b53ae62268f369d63143475e4eaf8df618d2751c6010c69200615688008feb03c43fa47eb81de1faa3f3c0650fcd0d5e21e8356904b06ec4124ea183763ffa747c5f31e1d395619987c0935b070441847d181c21f4246ec08f0d4a024c75892131d5e024475193611d423c6475c865f0cae23724c8c6a50d4e0634018927b01b64c8c0dc807e91e31bcc95848e980924b42471c6f124692186353909a908b147c4d1462781620154313477f908a023404888e713da43244fa40b58c0618043bf80d101691dfe30186010806007c05b40b381661dfc04680930c0617fc430820f20cd21862ff860310c123861b28496908b239c10189ec8eff1dfc059808d0122180c2ff820f10c2418a419c01d04c51dfe301877f0c66238420582630066100c22a84510d3a17c404980910b7e238c21040b3816623c447480f50c06238420585ff01720004049809124fa02dc00e805304c6458c88d91591fde458441983d5108a1fd2478c8e1081623a40688403003e))) (q (ReplayFast.packedGroup 6 0x43dc0e98d04a7674ecc67d8ddd194e37446a08ddf0b9e32ca9d9d3b903a6343a140c4770a56140c9d583fd0ce21a941348f3f0ce6079c0fa8eed276205d412683e50d9a15a414093b3277643dc9df8e4d1baa4a2465183311cbe1e8c31688712441393672681d318d94efe68293bd83a6374a9ddd3b72773393463881d3194d4ede68793b583a637729d9c6830c4a18b29d8c52b08ee140c9d586a50ce209a43448f3ea75f1bcc74553ad8de243f29d5c3fd07fe1a94295867101360ca40c286cd274611dc00b93a50df6252c9d4c03703a6261a9d3c0371325252e01b894a931f00dc4c753a58a560e3c24b84cb02614e8e0c2825f0a5643b401a80ab073610e2786c3290d4e0364646864f26460c5c1a1837106e60d943358f0d0d8602ac21c53618d3a1c2475492250fe215ac9b053a1805e09a29c1c0db27054e7e08f82dca73b0cb417640d9804e03629ccc66d0df21b329c4c24d21ed39062f98e40a46743dc6f55199a1ee370276cc5d116e532be17e8ec28f7319f419986da81b30364991428985121ee46484cad8d16170264fc69d0ae219dc420915c993748dc4314c938d423daa648c24d07ca4e4c9cb8c9321ee326c64f8c911b4a05ec72f87ad0ef23ac48ad8d94993f4e4c9cb8c9307ca093487b8c9b07ca093487b812b246611c49cb8cb1271232bc33a8ed899374e5488f9213049a0f946c58c9b1b8604ac27887970ed216fc2f78dbc99274e5c12683e5193e32b46498daf02f6397c3d687791d6236648adc52923d532b69c99397193e4e5488f824d271232b2659c3310f4a48b44314cad87ca04ac91984710d3e484c65c8cb7195a456c42487a50b8616fc659515ba48a14d4386919922b548ce0bd8e392466397a64fc24d193e363c6e5812b27314e6e27892470f494e6616682dd0f224c04431833119e14e5e9ca86d504d200cc99180db06894e5622a9382a7274e2c1345391a6464e3e1b9938d86ca164a9c5c1f503ce16529c4c6f704d200cc9c3d323270b1154315538384d200cc9915381866631729bfc33323b648e436d537d87224a4a9b6c1b7022606229b5c6931092491429a90eaa6c3191c16f848f03ee0dd42cc5343a67e1a52763cec725e93aae75487090c8a3aaa4d3c9a7105d4c762b992a09d5b3ab4851530f898604d2968c8ed091d47668ec90a2a5431a0c2db50d989864a8286bc82f244a0b8285fd0d9217e1b5c86b52a186e200c43428153095d48be2b88ea88f730a243dc84550bda45b635e862aa14b22a442450a388e24a3a850d22f0f49420e3448c8c9c9300d416a8ced890219aa3f7c681191917b622a83fb01b6036419486a7235a47ac317827f0d4e0ca44e39213049a0f942f68e49210633b487b923503a6374c6d98dd502561fba676d2a105aa0d2c97a817519d93926141843904fe3924841d0a50b2939261ba92db210604ac0e9914f1c923742841cd03163e04ac100914e8bdb0a0c21c837504fe0adc3538329138e097c909809b006a06241ce80590bda0d2c12f824d01360f9497a865d0cce4abc17a85b7210643dc6cf916d168e3ffc61b5083a1ee4c3c09590b91ba917b684190a3065a42841a887bb248a14d496886490bd94b46095848ea1470bd495c930f214546b664686f323454296332865906960b5497a8113095d420e9688ce49d67120408e4e7b84022dc23dcc2890d4e093404d83e52646009c018801f06e20dcc1b28139235a3acc15b828304fe3d4470f859926661af43618e7b263a0cb418b83430cd60bd433987b9214a43dc9a1812b21311ee684190a122ea0d443dc91c10db64d76305862aa63b4c8c018801f027209341f292f50cba193c9ae82f5214a43dc98e9342a6bb4c8c1b290832572074c85153439b2a362c6d29343186d428e6e88b5d1bbe313409582010666428a9a1c531263139ee991837106e64d0c35392131cf60c5c335868326b318943154e7b84be4bd432e92af1cf618aa9a1c68126614cce9918365050610e2759c28926460d941b985931d654cc635393309d67097c1449323003e084c75953318cd60c5c32752fd8c9e197497a50c38d4e0d0c8d24eb387ca0a2499180270062007c09c91ad06524bbc150842d013602ac06e91eb1d6542be8e08e54a14b4a8409590f7181a460c682508399ca344467d8d0319e204ac2989083214a161c8614eb386520a8412f824d260a070c1968343255e0bd475992a125fa42866d78dad1b1e36646d0933116953ace9998eb321ee074c5ac812b215e42a411a90a0a6674ccc85790b72152428411a8b5ca667497c0b984c111d14cc629885d126b54c1619486a7049a06f48d282f5260a4a8497e92b8a60b4c1475990f7263b074c6ea8c4b02560ccc8584eb39d664c3e09590b6a60b4b440e98dd116ba04ac10090a0a5df1bdc31a51ad85124c8c1b283730d4e0f940ba831d235a0a0c13f8e1f210a42ee2cc824d21764bbc95092fda1ee48d2977d0bb049a33b487b81d31b6638e409587fd244a476c62544e78ba2139a85dc031003e04e485d92db99ca4ae60e98d98a1774ae496882f50256074c6e88ddd16ba174485d52d19a2233ec6818cf1163e14c4095820121494ae6478823105ea4ac40e98dd7189a37747ff8b5ca563343c6848c111ffe2c7a842d32306e60dc43369084a543339487b8ce0a51343dc67b51ad8512) (q (ReplayFast.packedGroup 6 0x4ac1948677221a18342f7882f106a1da4912875310de1b6c1968a2502ea3a4404e8e69054144366ba81d319b543c60ba87fea1df421c9c78402a1771bec2908e9ea10f1154318505f890a06142814e6f849a02e419483e51cde3cb4478905f21ee421c6d68d5f1b4e15b433b85c30eae08045a55087a1ee421c1bf85f920ba317409591db216f1e643cd87750d5e190424750679e8a342282fc8f120be27cc6d0505fa0be367c82d8d5aa0bf1a7482f905b0bea465c6294f2d8de61a9c336868121fa271c34b831709ee4b32737c24d01723bc41f28e6f20ce43dc6af8daf0bf21a6c387877120ee36b425f84bb1a5636641bd8f2ca0cf356c6d28da120b61a6c2fa8d9f1d5217ac2b586390c164a847288da29cdf093405c83e520ce43dc84d84bf09760e84261813524be42841bf85f91cde23b2850ccd703a635c284dd0f7210e0dfc2fc812b09221dd4387869b1ffa37c2843d05d1b05419e12680b907ca27cc25d84c32582419c75590859a06074c6e84eab8d3a3aaa833ccd303a635b24f9d05f13e6418682e8de693e71a742fa8ea90e1e19143ba89f2a0bf35e482ec12b1ff9416e2fa922e9d5717d475548ed91da12427fed09126d53d060958f5c9e5b118420f4ef186d611442014a258a0619a497a49f382561232216c4550c4902e619480b9085a484c51280b9065210b44f986bd01b218ac730c09b08aa0a22678d28b0b353246869864e944b036c991837119e228924f9c42d13e6036c9918371065202e49098c9119e306e40de93712411324619480db26460dc49098a25863e0c8c32e905e93e70ca405c89f30646482432a8e9f0de60d2a4f9c6a7065202e4216818900620b54991831f235a0d2a4f0c1b9031126ee01b898689ff3d443fc8209053110b605c8525065222ac0c1842d137613fc4e6c34b063d13fe1948525115601b403484ff26e126ee04d80b907fa149419488ab03060a22499c69d0ade17cc8fe858a90f30b2c99f47f99ea200d4056829c885b0ca429283fd0172026c86186f31d3e194c326906705110aee34e856f0be64b1a144cf511de2037205cc28901723242144c2bb0a4a1a9414480b9085a19bc37d910c885b10b42f6c95303a626ea216c08f011a17b421689328bdb023c0468e910e964c043bd81d3124510b67488e7d0ef50aee15d828901720f94126808f011a398421690f703a6258a216c08f011a27340e990868173456c05c44298ae60306345866a8173030435e9385018210a4216887901724c8c1b9859904fe49f2060c0b910f217b4991837306ca42da05cc9e110f2484c14480b90bda1fe499180ab25fd02e605c800d0182023c046840b085a10a482e906120b60f1c2338f910fc51fe64f0887901b20ca43538289011e0234126809b07ca17b44e39333264603741b8837306ca430c21c82870c6a1ae44f983170ff127ce9918031003e04e419480d90136037435389c707ca4c140e149e190f221ec43c89e10d7a27cc018938693e72784216887922360c7406c825f0d4e0a24047809b031200d406d89f304fe42141b9842907ca42ea4f9c0db04be0ca493682a093c321e418d831d01b2484c19486a70512023c046824d01360f942f689c7234a4c8c06e837106e606dc7fe86b90ff319ac33987f913ea278451289cd02563ab243dc0cf19e121e612f83290d4e026c1ff85251e5a061443c866f0d9a21ec143842b015a43c42cc487b90f63cb243ccf2d030a14941fe83ff04be0ca4144824d01360f9443c803521da02b484d487b9e8227ca43cc87921ee21ea74fc6a71d3d37ae3518dea995b14ac8f58cac96c717542e48b62995b0a0455f84b3272e4e849ca911f27660364909852b049a0f9423a84b711c207d465690a121ee43bc56ac1d315a942861409213157e447c9ca852b01b24e8425b93b308ea23840fa8cad02624e0c9cb8349272a447c17b90a103a64ac25ffc2cb17fd4ee68528692a763097c04d80d9276646e429586710d4e0ca436686f322f92afe12f809b050203649d991b9157d238604d80350262238255fc281157e14ac12f86710d4e0ca436686f3276645f606c84b7276245f29d9c52b073602b421c517d826245f29d8c03105aa4c8c944d2f501b60d2a8bec09b092e0d9401a82d5023a02ec97a4abf84be0a0406c809b223646e455f50b78b320a1c21c4deb8d1219aa55fc28122360c6c353832904be036412693ab157d33c60c480d100624c8a55fc52b0ce21b3437d89c7234a446c678928907ca43dc88d817501b2484c295809b092e0d9401a8113095e12dc33982f7157e33dc56ac1cb15892afe6f58693216e212436e812315aa3ac455f4deb9b8237ac62b8d050a6245f29d5c25f0a56026c1cc8497021a00d49d2c3730b2533c629586710d9a1bec4e391a5223633c424b9289821a488625b813099e3446c659817501b2026c1f28365264600d422a810d096e0bdc8508cf115a2048c85b50a19bbe2b2409190b899e3074c6878cf11992344475885cf2141446e00d801f1c9b062406d9322996714ac1c793a5021a125a140c4770a56140c9d593a10a561a9433884770a064eac1fe911b2762447c0ba83ff049a0f9413493a503ea079c79f8eed0ce6481c14086fb0dee4ecc87b8e4d2512328c69e8dd31baa32cc72f83310b921e8c6e78871244216fa726d0f71c9a) (ReplayFast.packedGroup 6 0x269c066824d062a2742148c5bb1cc20a424e8cbe91be2360c4e88de69cc31bdc72dc2c7210d0c5612683e503a60c5429089be862b04ac12686a707ca396c4e383150ffd396e87b8eab1af1274610185fd13971a6c05189c5a39e09ea4dfd0c71cb5269e01782629067028c38787710849033641980cd0066242e1b983651f9d0336201938b23fd001e35383e50652001c356850b138e3b1c06686f311e246948618e9f0ca6193433785030d2e0c6c3058e610a3a26fc4e589d1121627142b786790b86269c2f340cd9d8e0ff4003850b06520334455818323d6147428c8329013626e41444e799cc218ba066c0070a323cb4003850b019a1a9c19489c723d6366a066cf2d1d8e026c003850b0652417c1ff825f019a1aac8f5825f049a0ff41ff905f01360f946ce89b91b3219d401a90ed0a0611bc3328c3522d60b2c6ca856f1cf23902796c51d000d3b1e0038ec7192314744b6c5190a3e356227cc51f1ac1009e28f8d5e800f0ca4353809b0172001c4b686f7138e13e419192090cce0b4c648834b0fde100c0138f510c69324606780db0806007c1b280b1053e164c109496d92da0ca405c800721961bcc4788c91065a3b1c96d8f2d19ce465e0e98d9a9e5b3cb434e8ccf232e338a917c6771ca13cb634e83291e5a17d435791df0f36074c15b8c3505323d361658f4ca19725b405c90cb1b5e36b46af8ce50d3619d472885f91b42074c33790bb1b31432e05c896d1de20f948658db119ce074c6cd90bb0c9a19443378da30576182c30685b71b51432e34e90cb199e17d438688491d2e33a2865cec7219544ae15b862ca1971a7479685f50d5e1c343d787131092074c6ce8c35168a0b2c19993289e5b074c6ac4c0584022c8259cc81d103e1e6c3ba90d505bd266e1008b2292db3b1c4b6812b13352c4e15b829893373ff49db496d9d8e266c00383290de602e41f28b3912da19bc74f84f9241219743338c8d271a100a4b6cb1312da33f2589c69d221a1c3c3ba812b21963cb46028b1296731a7419486f319220cb41f2912b0cde3a7c27c9209059219743338c8d08060d942cc81f702560b7c3c8879b248a1e7442986af0f7617d40e98b3918524ca46b951978cee43ba895c69d02564174853896d223f443c6274e6f8b864ab24cdc0070172266c737911f0172344466b8cfb0d3642ec3378d030bf20dfc38787752255447e194911f0df642ec32a866f063e0cb40958ffd1bce37c46c185f90d361abc31a87af2485447e82e8ddca21b17d42f98cd29cdf39bc763c52123d539be34e899b01720f94737812b1d8e35cc6f085f50d5e1c2c3cd876905ba0b8432381f70bce45243068dd89d8f04ac763910ca1a70d2c869510d82561a746ba85f521d71abc387879b0eea43aa877c5f51ca1266e4cd81d31a1e34440958ec69337157c34e8e6f0172074c4cd8cd90bea04ac357870f0f361dd4248848d06ea192416f81f70b35266e34e812b13363b1c66d50bf8c1a1ee2737c007017239bc8658dd11bbe42fc6b850d58c92123a865d0c70d3a0ca4357812b0f360b8416e81f705920a7c192809d02ea284a863c5f50be635b2737c0b91cde074c6818d1119ae42fe09585f921571a6c1bf88ec9cdf001c05c83e51cde25b6853869d0652074c682896d19b1429e2fa85f31af125b6387870b06fe1dc43af842512da3a3a850c1f7053d39be05c869d03a604ac7374f2d8d3a266c6694e6f93362c4a602c37f09212c4e34e8cd30be639124cdc5f51c8925b60fb809d053d14d60fb829889ef183415d4007849a02e419483e51cde19bc85d80070de623c47968e9f09ee13e429a92db12da074c671905b199d25b66ac905b1b2d14d637992fd065a266c1a1809b0a6a0adc589896d21063d42589c12b03a60d4462690c70f75266e12683e5133621bc2fa911a933723c412683e5025621bc2fa90a119aa2c4c4cd8c04a14304ac0e98d6f167230a44cdc6770b964d5229ac6f30cde421c20183730d124cc2003ce6f0cde42ec05c8535000e428474f84f925b6097c8538535049a266c01882d52512100a850c0b904be39bc29a80070cde42ec12686bd20be39a496d899b87ca266c6b0905b1b51266e34e83e5133617d482d8ea91b2e2d7631c926693370f946b18d5d133617bc850882f1a2a212c92545358dee18d413f8595259618aa003ce6f0cde42ec00393b7017239bc003866f217614d474f84f90256097c8538635056e2d746888ec78cea4daa5aec12b03a6377c6eb8b5d0cea172c347884910a649143d78ec7065a0d42848c12b21224ee229ac0b91cde001c29a50a181364a142c9859b06e6082c01a4f4d83ee0b6a29ac6bd0cde42ec85087ff02ea04ac7a68d110d3619d429a4f4d944a1a6c33a812b0a6b394434988490e9a14d40cf841d092128960e98dde800f39bc33790bb0172001c51283e5049a3d32853ce69229200c413f9087080528961f290ef04fe4524512812b049a44342f7882f244a476c60281d31851001e12683e5000e3d362fa886f82563aa43229360800f097c35e905f1cd219bc85d824d1de20f9488d886f04fe18a47a685950b3619942b583730a06100c18d91ff00b23aa4512812b221a183485f90d52156429c86585cb0b92001a88dccd903a635ca734c5730b2a164c105836523fe100a437c86f144b35bc0e98cd490df)))) (q (q (ReplayFast.packedGroup 6 0x293488f869b06262e4467d85f70e1e1c2c3ba8769134e33e4949837509210c4e05b88ab25fa04ac526911f0a3a0f949b090cb0d4e14944e3869b02561474337905f07fe026c23e86850ffe0c4c261866b0aee4dd401a839d0b3607dc170879b0d5e17dc8ab50cb8d36343c2fb86af0e1e1c2c3cd87750ed212344d386491a16432c16f5361800e2e6426181cd148d447e6898cff039a130c5464a4d82561a9c00380b70a4a4bf428e83e526c2074c526911f138e1ffc18984c326664dc60e58ac8a23f1a6c6ee85f7223d4dae8ed8c4e949b2f6426181cb14994d86095851d03a6377c5ed869d0bee1abc3cd91db18a137de1c884390b264ad433390bd00da19bc1c884390b26166c332865900a637da9aec439056e027413e533f9ffa14545eb8c4d25df080c43cc8792375397699f8692944b15bc2f98e8f06ea10e43158635013a182c15b85e71cba09f24e8c0f70c5d22ae05b8007115604ac28e92fd144a340c5cb82030bf630444e88d10944b1494977935d040617ec8f5812b05c214743cd86af0d3628929aecbe90dee074c2b48bd6a5df379c37b8fcf83a615a46e848ab800e02dc28e83e525fa22ac34e812b0a3a14949778fcf0bee43aa7e7cb9303a615a45e948aba1ee0aec126860b0c561a7428e85f30e121ed429288ab1f9e05d41018a131d1e02741ba8438a6671a7428e85f70d5e1d4c384922502560b8416e86471d520934139826d1d22477c0ba832d064d4bbe37d86f7277d458e8ed85f70f2944ae2e79162981314745dbc3e5052103363408696816f001c06686f3139602dc5db8bc51abe30ec2dd8da10406028c5f3879707d2302413e4bb78de60f9418a8bb719c22e3c603820305964ccc3cb82da976f0c5437983e522564bbc5db93558a3e4d52999c56f0ed24cca9aac69d05761c2430592250d2e1a0461e90f1178d2ede2b78baf184e2edc6b052ef862a1a7447886f307ca356c6cf8da30a3e4bba97fc60b258d44ae18a869d11e21bcc8ff856f25fe147c15d860b0daa0cb489591dea5ff2ebc6ae8c272593080c33f9334a3ff0c5434e8d5b1b3e30dc28f867f1ca142de33f85c30d2120563058814976f080c165868125920b6a05bc00725fe4bf42dd812b0a3a0f9405b8bb706fe42dc8ed8b831cb3028c8ff4bb7816e16ec6168bb71b06476c10187dd0f36100c35780330062007c10a81391cb102de2dd8bdf1aee31546f380a323b61f743cd84030d5e00c400f80b70272388a3ebc37f01461f5a97fc007019a0f9497e92fea58b4b143cb5333a6ba179a998d22505bd4b269648796a5ff0c5434e851d0de61abc387879b0ee20a44095851d25fe4c14051842506f24cc48ed8c0ca663074c8ed8c57183a133c6255305a3b62e0297fd1db18554bf6095851d1ff94bbe2b8870b0d024b263b486970c16179a066c007019a14744b686fb13960334003851d12da147c6b18baf004e4b2425d8d60a593356c101856f0d5a1a3433a921123a5272e4858eab080503360668ef1000e272c5e28daf1abe17f4977890b0806115487682791b4e36b433b92c8a5df001c06689cb178a357c0518daf1b42080c2fe869b0d5e1e1413e82b720ee4bbc6d652c98d3639424e5c0cd1de2001c1f2869d1396242c201845521da4b2497e85f70e161da44d38eab19c61bec0e98d96a5fb1a745d7925117854b267558ce90df64a260e98d9c9397033400389caa2d7014c05b49cb87ca4bf494483e5062a1a743858769134e4bfc386886b0d5e1e148b582030576182c96480a313954b267788d5d1ac24a843ee92c8a2d73bc46d18d9f19c21f742018373254245ac61b52ff87ca2f045e382bb0dee4d7297ec31525124b6e33a92cd8d3a3942958c6750d1e174457352898d3a0c5435787851ac62f246d280a304060aec93ec27d24db182c15b862ea4a317d48d2516b8c161ee2878c20317cf0b2c16d40cd819a001c5f3916b1216100c22a827920ba360c5f48df10bfa028c34d90f0a2d7001c5f383e522d547fe101837f216e109416f87610c861c2a8b5c5bb025639848b580a323fe1a6c357870f0f361dc48ed842506fe31528ffc12b1bd2080c1bf90b705c145ae2dd8d771b0a080c855c69b113322643574e618b7604ac5db8bdf21562faa5f3c0cd1de2001c730890b0806115413c90ed0d3a0f9482e8d7f0bea1c2c3b4916b17da269c5f34d7f8d3a2ee46c38d7f0bee46963858769134d45ae05190f1942605d431588ab8d7a1afc45550eda29249942df50cb83ee4522730c00721951f760688e608faf04ac21287d70fba1fc43a9848f1d2211bc0ba8502a19704ac34e831521d53f3e37d86f71e5b2f640e98b989dcf43c45094ec784060b8218ac5f30629242e019801f12153aae0688e5a9397494431749a78ae218342f34291a6ba0aea13cc6f70c55033600383e5049a269c066829113961ab428f896d004e2ebc6ad8e41040620d43c28279056e3aba4e5c51d05230a4400389a7019a09344e58633049a3bc41f28eaa93972f146d78d5f1b4216ec10189ca9d571a7487b8d5b1782416c7738d9f0c1616fa4c5c98b0d5d302615b863493a31a6c1658c088b7716ec2fd85f9176d16ee5ef85fd1aed0c562fb85f517650a460038291134e033412683e520ba0c5466c8d0f1a0a2e642fa856f06fe39041018a050b1d0c56003905d0522) (q (ReplayFast.packedGroup 6 0x372c6f48d850d3e11c409585f906fe4b42148c90b1d564c8a05ac51d016a02e434e800724260f9497e829112164c8c22a87dd1d5643b437d85eb1e5a17dc42c92310eba269c6ec90a31b8917ae095869d0a3a22a2148d2fd0a3a02d405c80071156456c095851d07ca26fc148869d24260f944b687dd26460dcc2f585f70e122164912875d134e27cc30591150bcd27ce9508dbd1d5a373a4dfc12b0d3a147435f86f712da17cc87b870910b209349129231137e080c16f82c9241205d471c8db903a633ca4dfcbd121462f624b6c69d1ba62f846e085f723b122ae97e851d016a02e40958007115630244b649b9840624ca4b6c69d1b862f8c23885f71eb922ae095869d0a3a1bdc454cbed0bee1c2491291db18c121be2fb8b928bd72f347568bd2816b001c38d8407006600c405a826301b6034401383138d7e396a05ac007080e0d941b980310e36036c28e921307ca0ca4013824d016a0c4c84382b704fe166486c90f70d3a429c6bc92331a0a37042f5847123ba1b5c8ef4313825614741f286fb0dee0c4c43785f51b0e35a47568d728627147487b8d79246637047b989be816b1c6c203803101b60ca4013836506e602d205bc6fb0c5502d61f285930d1a147412690f713e5009e0c4834b0645001e1f280070be21aec36086c70c0617fc30080b7004e23c445580b5178a36846d38c3b1b5a080c33f9336816b02d46b093551b4502d647891ff016a147c15d860b0d2e19cc96640b5975e3574613867f1151009e05b80070c0217fc05a86030d8e17c41f283131b5e357c013869b178a028c6d082030e161d8421191eb1b32158410790688faf182c317431386261a7400386030c0202dc2ff86c90be20f943eb89b904062a843008d61199e15bc34e8601166e080c30085f1057a4d8440f86af0b1625b42e984cf1a2926e634e86011de217fc30186c90be20f945e48baf178e147c38690f705764dd43cf824d0c164a842df866704322df418f82cb0cfa4e723ebcbc119c21a746ad851f10b21d746fb81fd168d0c4e05b80070d3a18042ff85f107ca0c4c3eb820313722a8628f80a30e160aec1f4927c93730c4c6b186751153080c2b791d30b9e3454966896d09a21a4c5508849024622a23ebc5f10c0617fc30083130d3a2f245d7851f0e1a212495843139b4a356c33a851f259902de00386010bfe180c36386c10d7617c41f28313115602dc97e8d831bce1f5c5f448ab8d4e1a0487e87ef0d2e100c96583710a060c643354313800e0f9405b86010bfe180c36385f106251f5e28e87d686271474189812b1156080c4dc90ab1b0926e6095851d1cb122ae28e8e60862714746bb8de917be028c34d8ee68623422c24840b7800e17c4095851d0d3a43aa003c6a7016e149418986f3062202dc18989b911e2001c4558bc51b42369c61d820317ce43143cb48ab8a4a1bcc32d860b11e21a9c4558a2587ca2f7461c85f7144a367c7298da2944b17dc2b782030bce28145124e538ae2179c749882e98732f045e38bc30be615bc7378e530bcd2f7661e8b7d186e30e42e185f70ade080c33b91d293730c4c05b85250de61a9c4dc83118cde1b3434490650622193a4dcc313016e001c1f289b90a4a1bcc3538bdd11563f3a8cbc56d0cee4cd27e7c12b0a3a3f3c2fd92fd18ba476c3cc879b0eea1abc320848c9f9f3ff45f44bdd8a4a1bcc7e78d0293731474292865b0c161bcc47886a7137243f44e3830d0622140c2378bdd0d3a0aec5c98d0124c230325eec8f10256147415d93330d3a4c145ee8b810f2215c4325c2cb0cfe192a8b1cde318ae15c496291da9373147415d89b88cb71bcc35386d50d2e196c3268e8d0a0526e634e812b0a3a4bf45f0916318ad22ae87e89c70622419240ac70d109239ba189c0b70a4a47ac18980b70a4a205404d800720be22ac35389b907fa026c1ff89811d821bdc337852504f218d4945862508721a0c1ce803508fa07aa4dcc313000e26e466f8ce719d233945c786750d3617dc93349b9902a0c4c9449197000e432c95c809b000e02dc292905f115626041ff85f71d8207dc4dc86bf13023b040fb869b0c6a0adc9b088530d5e1e9428c8d250baa2d129b0c7850f364d82760c59b0b2a0e7476049b987fe26e434d882f0ed248943858be72487146461a49b987ca1a6c33786a70136269c6fb85191372365c2b991490b26016c23e868b248137de35787af0f360b6c32382c91d52179c126860b063e18bc1969242972314646cb4815816e14948f58313016e149400386a707ca2e4434d8df70dee271c40a8ce519c22e3c66f85fb0406146435782bb0f0a1e6c305862d056e4d8613e819905c1205640a9360a18b1d7c8628b4aa6eb2f0427b8bc2902b1bdc35685191b3236545df82030ade289440a8ebea6c34ae437b869b219617dc385875f246a4d761018a24a197074c5df4df7800e02dc1898b91219637dc8abc51919bd37de6fb8ce70a4a0f94672869b0bee1abc38587850ebe338410189330ba217dc5a3820305763a3c305837526ba18ba88fd1e705c1432e86585191b2a366c5df82030cea1a4c424924503360b82865c69b1bee432c6d08dad0bf641c2865cdf70bee41dc8cb4df78d362f045e28bc70be641c25c8cd9d149b074c67448ab8a4a1a9c6fb4313816e14948f58007115614741f292fd0256) (ReplayFast.packedGroup 6 0x467a436c5310ffa21b4758924902ea3b2205cc7ef0c0202d407f80071b1e368428980b9178a080c2fd8d8f0d3e26fa5e4c0b501fe001c6c785131af61fbe00384070fde2f245e6c5ff12152f2605a80ff1abe1fbc5e285fd000e363c288869f1b42080c4dfc98b18751fbe00380b501fe363c6af8511080e0d941b9871b08aa1a7c30187ef0b2636823f7c60319ca17e44df8dad0dee1fbc3188daf18760adc5dec33323bd26fe384884b1cde369c47890771b5d03fe00380ff177a18045e48bcf17922ef430080ff016a001c90987dd264600cc1b989bf0d064abc2de49bf8c021bdc4df8b7d07ca09e43058bcd21fa0cb434e82bb19c22f045a385f717a30af48ef4bcd857636946708d9f186e2f041998f4684f3180413c4bc9977a180407f86f70cda2f3474f4bc38bfe09e25dec0070e3603fc06d8407242643625a1c5f50be6356a512cbd104c50a2632e85bc84331e7c17682190b7d03fe05a800701fe1bcc5128ce71ca602d460388f119c615c433c800719c217cc2e18c39051247445c74a2581fe1bcc0038e5301fe02d40038c39051230e48ad86f311e230e430083e50e22182c5a18a2496fb144c28c8d889687142c15d92348e23180437986d5a70a1b5227bc7110d1d03fe00384f701fe160e2ff86fb16f903fe00380b509ee2d0c2ff83e5176e03fc6c88db11b3636a428685310172160c2fb8bc6976f17fc909857321da164c22a838b264503fe5db8675016a001c1f280ff0d5a2ef4286896d1b2d2ef635686751b1a25b683a89a681ff17fc05a8007017203fc2fb907681ff19d45df8bc3177a14c407f896c976f17fc34e80b5000e484c6c98d9d0a1a02e44858bc9264617dc22a90ed245e36aa5a1c5ff271e101a27bc0b5000e362c66e851309ee1bec0038b431b7a18045db4dbd8df61c6c06884550c56208c3174d8b9686001c27b86fb016a362c6c88dbd0a52144c30085f30d3a02d41f2870b1af61d7c9ae8bc69b7b36c46c8921307ca1c6c2038d6101b611541b9851121ee0aec126860d1b523afc86985b69b172d0c00384f7016a456c37d83e50e3611546fb850b23d52d0e00380b51b1636946d18b430a2641da5a1c0b50be21ab42fa85f71b7a356a27bc0b5000e13dc5a18ce919ce337c33a80b5000e337428685f325992d0e2f9869d1cb22d0c1f285131c89398604d80db07f600d41a582d5063d39162f9869d0e1e1de438492251ca218ec31e84ef03220b725a1c5f30d3a36246c98519168537b62f98f1125452d0e33a870910961a3c2e88b4289ef001c05a84f70c021a746c58da51b46365428690710bee36f605c8bc089ef484c1f2871b080e036c22a803306e636f42f984f719ba33a466f85310b06338c34585c089ef36f42f984f71bda36446d88d9b0a62160c3d88da89bdb17cc34e8ded1c8a37de2f9869d10b21c243ae884b0c563afc6fb860304064ac45e444f78be61a7427b8e599b2236c46cd85310a1a21648e08e55187913de35f85f300661a7427b834b1bda170432e831f049a43dc722c5110a1a35626f6cd571b1239146c944f78be61a7427b8ded1b5635746cb8e458cea145c7284ded8be61a7433b85c30d1e2124416870d134e14346ce44f79aae36246c98d8d0a2e13da6dec69d1b1636946d18d951ab619d428690ee96fb2df41484d778be6269c2e1915e8b07269c93f896c816b001c05a86f31ca602d43798007242639146bb915b000e02d44788dbd1aee0a242c18e591cc237b462e8dc917d215b433f869f08e217ec43b4e61800e02d46de8d7705123964095933e9cb717ec3864e598b064182729c5ff05220ca4144871b080e036c646908700620dcc1b2865d0312403c2cc481da4462072148c5ff052136f66de85ff016a1bcc0038d7705120a426dec0b50de6001c9098dbd1c8b43f43f7834321b24c8a6dec007016a35dc1448dbd11e20f9436a860b0a3a0aec09592fd22c617dc5f046d5a6460d9401986010de6036404d86d50d2e0d0c32e826301ba21ec318920901ee1b2c21c42898c021bcc00380d90d4e026c1948bcd1d3e46b4861864d1e1a0a226dec6010de63aaa6bdc601017135de05a80071873420c38d4c27a3fa4a8a5eec73b0f9902d600380b50d92180c3008bdc981304ac72245c1a55e17025eec71b01b6101c018803304c6009a5e8c5772335160e28785151b6d16062c0858322512f3e485932308aa09e25e6c50b01712df633786fb06523a7c294871b080e036c843803106e60d94013827f0b312a862fa85f31af527ce2fb870e92db183433d86d8915711c47ac48a98596210473345eb8a1e146c28a8d64816b001c05a85eb1152242c991845504f214741f28eab0df645d409592fd1b923ab46ee48a9816a147400385eb025622ac4b6869b025614741f289bf115242124dfc7dd22b61c6a4b6c51d025622ac34d92fd17d2379c6e485fb1ebd22a64548bcf1d5a2f5a455cdcb1bd22fac34f88a9840617ec44c45eb816a147400386a7065202e438d840701b600c41b98365004e17ac2cc827f210e1bec82e88aa8bd7001c194851d0172101c38d80db016a484c35385eb115222ac37d9087056e436434d8d831bce343c2fc938123bd22ae29689c7276d22a61f28007016a147405c871b08aa17ac0958329080e00c406d8027049a02dc346909b1b7e3ab46e845eb8a3a))) (q (ReplayFast.packedGroup 6 0xffc2ff818320be026c1948281129613fa5bfc00708ee148c28185c1040a0e6424b811f0bfe19c462991eb19a62dfc66ac6a70de63a343274cd38cb219cc7768cb38d2607dc8524b7f8bee32cc33a8693109249140e991db16fd32ce0e98bda98a7001c23b85230a0627ac1fe83ff0bfe060c82f867101360ca485d8281275213fa614c5ff25251706003852320be47ac77882050bfe1a742e08b8d18a6242c4e584030de611548768c2898a717fc29186711d3e0ddc3798c28975b08245d64c298d3a1c2442590711763343433b8692971b3bc42ff8bb11216272c20186f308aa43b45c64bb18bfe148c3388e9f06ee1bcc5c6c1d317192eb612f829e971b41dc72889618cee376a2e0c0070a46417c2ff867107ca17d42fb8961171a0ca474f83770de6170466d869319aa183423b85230a06060c82f8849108e20b48e085ef1e2e0934196831f0cba12cc25b8153253925862fb85f5000e148c8f5896103a62ec24b0c5f50bfe001c291905f0ce23a7c1bb86f30b82074c6ba8d6f0d2618342fa884723821ee461445c18cea19dc6c043778bfe45241048e68843315dc1048594840b001c10c82050a460ddc2e0851923d62f6467e82030a32066c0ce82e10f2e0fa49408b5e91cb47ac6ad45c18a4614648f58dd286ef001c10c820506ee148c8f585c10eff33f43b9c1cd0d2f12dc54545c18a4647ac0e98bd9040617cc29184770d3a1c2491287b50b8116260e58aca86ef001c29182051a0a47ac9de4205800e11dc291850304321a5c4b089eb0d5a0bfc1f2851906ee08142588cf686ef1a5c28c800708ee148c281821912c227ac35682ff07ca314c102c52323d61dfc102820306ee212434a86931cde19d42e78d3f11e235121bbc52308ee2eb2102c56f0a4611dc4728ba30b9e1a544248817248a20b42c585891c82179c0fd820506ea0ddc157849726a2047c3b982dd059e1bfa629c00708ee148c28182190d2e25844f5852323d614645e98d3d18a607f45ac4c5398a618e43238e5c98a7146435683e518a617246e788f11baa19d4349884910a620b49b0926d0bcd314e28c86ad0d2a214c9b082bd16b1258629191eb12c1301688f8e8e975b205c92285c19d1e170417049618fde15bc356851f0a322ec410184b31a32173c3fcd1d30c7a4d0a34bc219000e1a5c23b85230a0627ac30087f910de258429183e50576182c32d869d175a26e42e7907119992eb65cd912b1715258634e8cc50e12212c9258d0111e241c4683486f8be621ba3fcc6010a461a741f287f90e12489442589610576182c32d9077236e1a5410185cf1759258629191eb0d3a1c244258e512376258433b88f118a5258683b80b88ff3148c2f985f703a647ac5e9469784320f94003869d08ee148c2818175062a47ac4b087f90ade0aec3058c050de61a5c3398e50980b1c243da84b320e2336c94a8ccc8ff3334c5c9870f01461d443b887f892c30c54003869d0e121c3c912884b0ea21dc44b081d3236e46ec1018b7e979f41dc8db820317b5258623b85230a0605d41f281d31ada25845e949eb8c020e3c659849700a210e24b0c0a30ff310940cf85c186ea047c24b4219800e11dc291850320be08642e089610d5a14641fe83ff0ce2180c85d83290306148c23b809b13f2374c9d18f510ff215bc14e8299003a10ac0fb8cb3092e2d7c6a1811f0ba647a417049618b8208641fe8603000e148c33890bb08ee140c0c1809b07ca25846828975179d25860e9809b07ca27e45e78dd28b830864003852308ee140c2e0851907fa0ffc301867121760ca40c18477013625849d18f511cf1258600b8cb31375170610c83fd07fe180c003852308ee140c0c1905f195a27ac30186711d3e0ca44b086f301360f942f982bb0c161704306862f058a3d44967806d0b7e259a4b0c60302ea026c4b08f510ff20a7400e809d085632cc24b8b1b198a047c75291bc93d7180c291867107fa0ffc85d84770a06060c82f81d30c0619c474f86f3180a2a843018329013627ac7a887f9053200740fb8cb316b234f42ea8c4b1aef0b2c9a14c0581360f944ff8dd5179f3d443eb82ba8433180c00385230ce23a7c37990bb08ee1a7410c90a71ab62f3c6828709244a1ed46028e8f06ea304c24b82cb24d5356e28f85191ae52f3e853832907ca074c34e8de11ba6313c87b898b066609340fb8b1323bd266e6f089a71bb1086600386710c0642ec10c8bcf000e1a7430185230ce23a7c10c910d0de641c42e0c69d1a0e305438482cb244a266c16d42199de2180c00385230ce23a7c37990bb07ca170407f87ef1aee146410c4c3988aa18ba4dfc0ef00b9086633a851f185235bc165833303364dfc16e860b248a08623f7c519137d170630180070ce242ec3f785c0954317cc83b45c19de2180c00385230ce23a7c37990bb065211dc28181830d3a0f945508709109630e415d90f71cde182c126834b063e197433382d303a617046ed4c39a37631625e7c5190a3e33425e4c99b1266174459149bf8a3e35b23f7c6750d3a074c8638e5081ff146428f8d748173074c6ea40b58a4611dc02d8057092d001e00380b501fe1fbc30080b9179226fc5e78dac937f02d407f80070fde02e45db8da70c022f24485932308aa036c6c7921319ca0a4437d86f31b3236bc2988c3b06960ccc9ad919d0b3e) (q (ReplayFast.packedGroup 6 0x2e5c66485fb22551f760e98d108b8337746e8890b17ad160e19493a3053d0dde25a800681ff036433886010a5603fc99180330062007c1b884cd11c103fe37b8e9f0fb9009e00384b5000e03fc06c80270503149c2648377080e00cc018801f06e22382013c0ff05021c6c8418026817302e4288850d1ae502e66dc85171ad1009e07f82810e36160c19484070062036c05c83e513c2009c12688e521ee429c8cc92331af2374c43785310b81239607f82810e3611542c180db080e00c419480270312180c1b2837306e2007c01980070b3209fc31886bd22f9160e07f8205050303fc05c80070502180433886f30a563a7c14883e50de627849df86010b0521ee6238cf30666373223dc20313150a06003852b0c0202e407f869d07ca27844dc85f305020ca455f83130e22125c08f89e10e122164912923116ba4dac5128531251e3ac431d817511ca1c52140c9e10c020f9415d90f70c160934140847908f64c8c06880db004e1afc163863085030f944f090f7049a0aec30580d910f60e6c1b2932301b63afc1408e6090f714ac300809b092e10e4028926f015e21ec07b834b0c621afc9144b5da3b6311a577c20304022bba4dcc0ff01722784003860113722afc18993bf065214ac38884970c0210e49d980d919e22a8614c82091cc24c8c0189220944b37840e98d128e230e6438849e18a32144c6dc49cd8c02001c9d980d927564ec24dcc007017203fc27f93be9337098c904496d8d8e18aa485c67504064ee23f7c329004d159623085648e9b45b43a644e78b9e2c42189c66908f61fbc4f0832485030b4c4e640b981fe0f9405c85f30ade0a0438d840701b60c4c018818909ce0ca44378c8d0cba4e24192486f804e093475444e781fe0a0420380310e36036c0c4836506e200cc003831308aa02e413184e70dab323432e8ebf2411139e2f9869d004e1b2c3a64281800e0ddc003852b0c0202e42b785f301fe19c414086f311e23a7c27386f30c020f942c1c2bb0c161b52273c5130a322f2c62092c91b690a06295856f0be615fc34e83e505023aa438782bb049a1de4305858306521c4431782b710de2f2433a84e716322c5c2988eb10fb605d4472c32d064521be3a691df065a1fba2c1c2811542160c0e98b9b137212cc2e78ccc8fdf19a423c847b1c9a0c9a3a6c709244a125c08f93531ca1160e2f9869d0e12212c9128bce850315bc2f985130a3236ec33a84e716a102e607f80d9000e02e438d8407050200c43018371003e00cc22a916d0b05170632291dc8b0712dc47043138a16144c28f851923d63592140c0b9080e00c438d80db03120dc400f803301b2001c1f28263040a1bcc64682910cba0c5490486cb23d623843f784cb0b05081620380330e36098c01880db01a2009c36483128173001c33886010a560a0474f86fb0de6081455f85c101721c4433a8e6708ea196a388c3290c020d942159323053e036c84480268cb749143a6852b0872125c04e811f05ba067c164817506491706300852b0ce23a7c37986fb27660ca406c809b07322edc21c8cf1053207dc10491b9092e047c2e08675277117062e082e10f36214c0e98bb08b832d846ed85cb05c2491c956420587ca1ab42898519040a36cc33a8399185225b46da4281800e14ac30086710d4e0a0437986cd0e221154344830da646193c18692d48b071a7438587690e12212c47885830b82182c5ae85e68b831bcc41d45839b9e492c69e4281800e0ddc14084ff01724b6c2fb886f03a62f4a05cc0b91a0d0dde29591ea8503001c29585130a320ddc14084ff8a561804148839912161afc21c932301a2036c51280af0036009a1bbc0070a561bcc1488281a3d636ca102cdc30b0636ea07fc0070a46417c10280ff050247ac47285c10bfe19c474f86f306ee0f9432d81d319b217d427f465b8d3a35cc6ec92511bc1170677885ff0d3a0f9448589cb08061bcc22a90ed1afe17d442c875d1336074c27fcb951a150a0600384770a46140c4f583fd07fe03fc102905f01360a049d384fe85030a041f285c10a4617fc1cc8477092e047c61485030ce22e6468585f70ae22e5432d8cd50c16196460985e71dda0b2c41781f726612e5634e91a51a251706291839923d60f940e985c0937710e402892208b8330a42ff869d17b217dc74385c0850311dc291850313d60ff41ff85ff20be19c404d89bb0501258628c8cfc8503146429185ff073211dc24b91eb0d5a047c61483e517b20a0486b85c19bb215c42f385c113350a060fe8b5e81ff081400384770a46140c82f809b07ca0a0407f83ff07fa2e5429185ff073211dc24b91eb023e1ab4281867119a6335428c8c2918a62124349867512c1314e6149245105a0b8462989a717aa07f45ad4c5397b607f45b04b9588ee148c4f585ff0ce226ee85d84ff0a3226ea2e0c60b0cb503fe003852320be47ac77885ff07ca2e5448589cb08061bcc22a80ff21da17025cac5ff0a4619c41f28e9f06ee1bcc07f85c18cea1ab428f851912da35ba140c205000e1704140869d0e1e1d441cc84770a46125c08f85030bfe05d40cf809d087113fe2ff818306524e8c27f4b7f9ca21c2431e8f1a8503081400385c1073230a423b8523092e047c28189eb0bee2dfc1408b8b172a492c424924523b62de2140c00708ee148c28189eb07fa) (ReplayFast.packedGroup 6 0x37361c484969aeb17ec6ba475b8e7a1d6a6e5c0f1067d219e33a88669b874cac7474d7584061c243da922505c20b6c08f86471aea125a6dfc15505f51ede165867d0f6d36f630084389b7717ec2f98be89b5303cc2334da58406190a6c9c6f324d11b4637986d09b1f174457b4d8d8b8617445ad48a98cf222a26c5c37f06fa34626c2c2f30dcd360616a899a8f7f18ec3df4d7f824e43aa6bdc515024e22626bac3750b1d35ce91c8be69ae318044e34d6d840235926b3c6a71e7a266a613c69d184d207e3c2881e9acb2f9c8f390dc9abf080c6abd32b21b9344634f869d1b7d17a6385856f0bd1169e10f85a6853701b414d45bb97ce07f45b24315862a16ea681c69d23fa3c62678c051026d30b61658c2c99b7164c02d820c93e71a744f94cd78d26470c36d4cd58c1614bc0664cd388fe37aa656c4530e35317e91884ea98a714bc19693ac989b13541794c2d824e422c84b4beba50a164a5ebc05b24b20e8a5e7c34b06412f2e15e931897931a6c34e8df0978b114c2014bbb824e425a5dbc6210c552ec634592708b2f15cc2cb4baf877a1ec25d6c4eb157f14bc32747618bfe45222f5c5ff0b2911862f58abe883f11c41f6837908c2122c20f87610fe52e5e33c8b96973714bc4784b979d6a4d325cacb950bfa17d45e24b959abe17dc5d74b8d88e21efa5bfc47123912d7600e803307452afe55f85170a1a355a55fcd590a223622550cd150a2e3492213c69d084d190e436879b05b6190c31e8e50942f285c2e485cb164d285e69485d5169127ae165867905d9273615e8350939736e42388d9a911700dc44549bb8a2a12424dcc8e1063d263e33a86790cee316a485c3210646026447048e5812e026419148e185a60b5401a48ab8d3e1a746e4486d90a639ca3eec859246247223abc66f0bfe3eaa3a6c39906ca100a388d23905b91b5633a920e8cb719bc35382d30aee19aa31bc6370bea17dc5dd463797d617f46c2453588de192429a45c183fa0b6a2c0c60526f914d69cf849689ff07ac10644278d361a7c6e5437783fa2f9a186c69f11550a461b28406819b1bc406642818cea19e462f420596fe18dc321920e81ff474c42486470f25036631e932a816b001c05a80d9050202d407f8027000e0ddc102830d052212d46f38dc91b0617e434f8709244a317473d8be6840b0ddc05a80ff0e3611541028603080e0d941b88027000e109c8418027016a0a4438d84550c06101c1b28371000e13fc6e58dbf1ace1a6c29a44ff804e02d4148871b08aa180c203836506e2001c34f84ff1b0a37a429ac5f90e9913fe05a871b08aa101c1b28371004e001c1f282910c06007c019853509fe335c2fc8d0289ff14c419482130b82160427f45c18a621e949ad884910960ccc40b92450dba21b494782c90c8a0b6c62a8c2d0b0e3e3229ac69f0e99109e6db8dd11ae21a7c2fc85110e990dde10280b501fe101c1b2860327490c4e8528694861b12d46ee420581fe02d420380330e36098c018845501b6062436a82048523145c2868d6681ff001c05a852b0c0219c435380ff0de61b3437986a70d12323418640ff804e001c05a80ff276e001c05a83770c024ecc1898027052203fc29a8519195a1c443ee85190c0219d42134535800e02d41bb860127660c4c148802701fe36dc6ef85130cea32b438884278cb6399a1bbc291004e001c05a80ff06ee37c46e58ddf1bd2109c5f5869f0a1a1c343848203109248948db4377a76e0ddc28c84b30b810dde33a869b1b6e144c1bb44ff8cea36fc68185310d263154857884686ef2f5c6e885fb1ca10a4600380b50a5619c414886f306ed0a462c1829086ef180405a80070a560e6421c80d909fe0ca49d98cf10626273455084968627036404d831304be46e205ac0070a4647ac1bb80b4884f2fac2fd8de8816b001c01385350a4619c405a86f311c2109c2c1c6031d3d109e9db88f10eae16ec478852308ee140c0ba8427023e125c1ba81d30b051d5e6b88dd117ae375c101856d0b8619dc3ab48e18bfe3a7c4e540b5804e001c29a852320be02d49db88e10a32074c6818cd71a2217e483b48e19bbe35c46e8869b0cea17e4313c51f1ca1109e28c842703a6067c66b80a3172d109e3a78753244a1abc32182dc816b148c04d85ff016a0d941ca839f0806263c01a80d10c4e109c1948bac884f02d41ca837511c2360c6f88ddd17d2354c6ad842691c323840e98cd7172e33246888519084f118434d842691c333ec6ef8d7117ae1a6c28f85fd171921be2ff859a816b11dc2918497244217fc05a859a8a6b001c29184770a0619c430085350d1233522c6d1e7142d160e6818b970bf6419a29ac027000e11dc291850313d6263c1fe83ff20be026c47285350b0610ac2c687dd0d3621bc6f38be918ba146423dc5fb08f521be28c85c183a621ba2c6c60103060ca47a893a30539160e003852320be11dc30088e08a6b11dc29189eb131e0ff41ff8601013633ec6ef8ddd1ba2350433a85cf0d1e21249228583092e047c29a45838cea1a3c423879d23822124922881713ea0ff41ff809b06ea0e6c215803503b2160c62682cb17ce1ee472a921f038e073c100844f05661d8a2c1c56d1e8a16342fd81f70b062f5a29ac6010306170417083291ea24e8c29a48e588ee148c300839911c326ec24b486f9a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49be079926ea1cb080475245a78cfe169a5a9d14521ca0b9c8bf424996a60922589c32f236a0d441268b12a59314748fd44fb8d42477a1b8c37109f64c8a8aece2b1e7f04ec2804ac99e7e098a369c6d322b9194656486510cca187447886870d464a8696f849f0b7d2b26478861d15922b2c24f92a0959323c48db8ac51b2618045518ac925a22a542e792c8a5a3187434383bd0b6d4b363018d9281b3080406c52c9952a0dec2978ded0c7615448ee8abc9edf181c2ca49878d12156c32747a5867219e42e589871ede1e9286cc1bb21b1261e10f898681d7017c07582a30211127624e92dea58b19c435285230d994afe298845ea56303242cd52ada10e0d9403f430586720b4418250578c0a166a088c10d0222140a686c19920ad31be8bb85a32271303e6868c6f0672303a8d7c0e100ed45a60d380f10e69245633f821f122944763df912522d208d48a247bf8f7e090c11c91348f7f447411e91128db314c48e092310f7e1b628a8c51d0e19452e8d7914b0b3e45428d7c5a30b4246ba84ad095206d4a8e095892ca12b064c84a50578322415a94ac20103fa2e02949c04d09fd4a3e507820311ed494e92980dca50300f403a527f9e7e099a3aac2a70ea949f601c8074a4d7006c935527385a20c1a938d237060d49be15492731f3549ae01883a49e2300cc0188f10a4d3055c81e5261809a084c10692598c0e164a91dc1ed255d4316025813697bb38d41d88013801a004c3b14acd959a33fc0e68a8c959b074c0e58acc8c2f17dc30b4bb38b3e0edc5ee861685e3018403182f0852b0bc491d8061052903fe291906481b303fc31c80d881ff03fc3474ae597662b925dac43d08cd2ece8628bb90b9617442ea8bb517662e74928c3bd0d1615cc61492510ec1431657284b5097e4312928c397264216f2862cb9d0b9a174c5da90c51765206640c8be68af315e41df85bc86e71994281850706e62f1291dc2ed05e206c49844f639ec648ea927c4530801491e9808306a473016c8524f2d80de387c796523580d2242c0898034a46716942d0918c9b07379c2fc8d82a4530d6c2228065012606ac39a9363020e4ba41f9817b26a108ce02f8232a447026404a8297115948860d98ef8a3ff11141ad83aea3fb06cc0a44fe38a463f8a55fc32d157d47a60758076a3cf1c7403a51d98a2a3ff236ac2cd0da9474e3428974a3530cbc4f749ff8256476a4fcc2cb233927be1668306930f0b44176495d82ea1f12460c51d09211f0e46087c313f200dc25f8986922b0b4419782ec8f871f0c01b89870d1a01ac26082fb13dd1f0e3e185d123511f0e036806b0b7e4c4c30589ff0f862454199895ca3a317fc1ca9292a04310fc8104f9b85523e6a1a0c1ad06813bee0ab8efa9cd317cc734438f8a560e3a3abc6a30ead2df628e8b7ca31717cc9514eed8c0a3bb2787c0e51e1d3e9e2908fa68433181c10c4cb98d3632e209fc061027d0b9634f82e49f83018c7e0480d80c24afa363c08f101910ce030918a886310cc36384309c070f5401f80748007056c81083cf24021f5400880031c05472604792909d2b013492046f58dea3a528ccc6f50a4246628dec04b010146de2ff8d92a35b04ac278519f859a4676091920e8c43188406e519b8a9632328ccc5430ad145f60278084a2eb025404d8436a2db025c04d8506a2c70f048afc61f0f6144ae1cc8592a25315d41c68592861b143c186512788e2123a891c33114a92a8655085150a363462841d0831a25447e134829ea233172c6634fa78a821ffa7cbd31f1f4e3e5a88ac2cd21ad32e6350869d197144362ae84aea1fb18f491d50f783fa2c22876c24d10c533b63458ceca1cf025c04c9208a1bb3c5c31750a581364292412c55d104a43660e083209f57036c7d550d786620c1a869c0cb058d431e0f08504a18b17fc6148bd72291430e78b862ca177016c2c950af9e2e0b1a66dc66703d2336a855c1b70226054a718c02f1c6142961b28034a147101c2ba83650b31426e5a2821f1b2d422e98480090bc1421e992807ea10b115c1e14ee58cfa3b92841ccbb065e318283ad2e50c5d3dde33a8f771d2d3d167738f44a0d321e4612506786622fc2582c5fd04f92bc65828af115e509061208fc92622444a124c1fd04914186673833119293fd624c8fdf894207aa7e7c98f1ca13c5e06886248483090478b4fab8c4a18ba582c33306722c127b9d24f00fd335e33a8cd6876719d41d94f5fa67a17d43ca4f478c76122a5b9c5cb16e53d1663983391825107e2fa841e8483090411a8fd49e7b400c796d1690476451278dc32f14f13c5e89a93111fe93c4616b83669e1b319c19c8c069dcf0ccc1988c009d9333cc2988cfc9d5b043c088866a989b31343084e1f9c3e44d411f8ff499374cf41988c9a9d570b341658bf89d4b439c3d24d739ae61ee24f7c9f9118224547ff89ee9d27087c90f4e8f96be087c6ec4e1f847a091c7ea43fba3e6387c1fd91f89d1b11c42878c5e8b731a2c2dc4e878b9e309273dcac10a222aaa73cc0cf069539ce88c91270bc6448a734c56f0bcd399e19983509cb30dfc72c4e618a8e23c272ec2f30c21317e62f88589cb30df46904e5386fe0df468b4e4d89a60bca722cf0920ee31623eec69d0a221f7206cc0d90b1537de345866b0af23f7a1c7c601071e10ba6e8c5d116c1) (ReplayFast.packedGroup 6 0xa2436481d0899f027c511869d12f2247c04c802b012e286411784cf128a0c9c19193630cd2199c36486cb11ee45b42ca85f713ce07dc289898a899f101419785a31fad0fe604f83f90de227721fcc09f01aa0fe431286f70bfe18b20b0c0d50c4a00ac11781611fb50fe62ff83f8880b026404b8fed200e3eea0b0c5a302c10fe62b986830b7a0746932914882d7130c6c24107820e25e446b891f0cde07444a2832f02d5074601080d301aa032c92988610132025c193936305ea19a432e9293223905ae01080d301aa032c92982ff02d6286417a8c6e82d7032c00c92a70042034c06a92530ae616f4343816d07e5027e0b5809e83170ca414e416b820e283c9ae8a19123e035406980210196026c04a8099012e494c46b85bf0c1618745158a230cfa17cc2b783f906960c9c4bc8163128a0fcc77387b905a205ac435818b22ee44e48809079102e08e417281d10b1d0fe632e906e8513026404b83271e6e0a221f9c91f01a60d340b1894912890afe81a85852081041e0658019010613549534101a63a275204fc09f1f1204040b085a31432041c10ac0d50c49058606a8625005608bc04d8fdd01320852080c02b045e026c04c810102c23f7410ac3f91fca167c50a41618b462864083c5a3013600b400c8099097e12d44c683a707923fac80a901b055611141ad85e31765040608085a3140e286425f8160820300ac1178101020e28620b0c98d0ba62332083c02d003212fc25a898d074e0f247ec4101805608bc04b8fb501a600a41f98fa302a6041c0808f9502c23f52083c02b045e0fcc7d1816305fe025c7da809b1fba08543728fe109ca06bc08342158052034c015822f07e63e8c0b182ff02a6025c7da80191fae4d8c0d68215020e3f0c15f84d5251d0fce015822f0d9e0fcc7f086e501323f4c04b8fb51fae0c0415681ab020a026c7ee8445012a3e04032808b020e0afc1e287c723fd0afe0168019057e17141e48a0f080a3f6215fc995120e130c25a888d185a260a083c09b1fba0d6c22280971f6a00b400c817d0e8a1d2496e8107057d0fce04b8fb50356026c7ee835b088a00b400c84e50a7e202440392dd15860afe1d783f3078a0f2420583a51fb10786344865d005608bc0698099012e0d2c19381e1123a285451389410b460ce47eb41e182c600ac11780d5013218940f082bf07f2168c48d8a1d067224f21fccfd30bc63f9215fcfe90bc640420f0c02b045e026c8048fad1fba452c173891a83a30d6c22283c908264d1c1d8409f9f8a4d8404f413f892a0e9a04fcfc50b3a3e2404d80950116026404b937526fa24d41fc813f1c3a027c7bd8fa51f623eb4156844b06b63ebc03280e703a104fe9be893507f20354016908701a6026c04a80190132025c15f904f0fce203c7c18fef099e078429284bf075204fc7f844cf8132026c7f780951f0600b400c84cf074e25fc7f5480f8b3a0ab4180880e92ff10c475b897e901f025c04d8fbd06b61114032808b076e3efc9b491688fcf0afc82780d5005a421c06980210136006404b87e703c21b2c29284bf12160ea475b89268fcf413c04d802d0032026404b84cf0a420e9c28386691d6e0c9c49342bf81aa034c25d855c813f4df449a83f903621674032809b012a022c04c809f20523e3c7f98445055a0afc3e3d2dd01c64b8215fc09b20520d6c22283b6813f167404d802d0032026404b844b013e3ef47f78301055a0afc1db83b506aa0f1480a8405896a0e9a15fc09701363ef408280991fde02547c587c70f964ba49008ef51bfe3f3420281550fb1027e2ce8095012e1f9c3e392a5057e027c7be8301020a3af215fc7e70f961cc4900844b0362026404b8fb7020a139440782bf067214fa04fc59d0fce4b7422581b100ca022c04b82ad013e4b840738fbe87f3167404d80950116026404b8f8720123ee47f483f91f52027c80643f98136402404a8f87005a00641fc84cf098e0e9c75b9005086225fe209897e87f3026c80480951f0e0354016908701a6006404b81e10aba149482784bf0752402c09fceb7082225fa04fc1ab020a0d6c22284e51c221f9c1fc87c70f964a9456192011d7a0fcc984825304aa027c050813ea6fb1a0c4b4537585ea3f14515891f12f24dae1998ffaa6c7026404b832906453f9e98089ee857f026404b8fb71fe61f9c15f8ebc9f8b187401592af0b7d09d67c18fc504ea3f9a803c301200d4d86069834a9f13025c7dd809503263e229aec5c711ad4c7682789e6a04b11f42844fdba04a16847ed501d81323fb404d901d204a178c511931d14293b063028ec0a6b71b2c35f86c9072210e42cd928b1d453bb6019803105ad271e30189c6910f14ac1cc88871dd94d5634e85f526a7147c3864d6d8be635b29a1c5190a3a323a99fc329050648240dc80dc81b3174406c445d8d46117299bc5130a32326299ac5190a2633aa999c32922c2097c4dc5161806a0614485483b8c0e0e7c8b042cf8aa220ea090c2cf02420b727adce1b1eb63db240fc5fb04fa207c2c7531f87ae0f641e88f49263e3d52998c671025629727adc3cf1eb54cae2158e26a643066471b447382562ae200ac35908e6005298fc05b25b54c660958d24a62702ac150531188560ea2701c0ed1c054c1605a8500984f17cc61345598ab2323296dc66f0ce21e22968c20315a5)) (q (ReplayFast.packedGroup 6 0x25c19883090db6178c883440596fe38e41c783310612178c36d42898bea1f720cbc0210b9622dc06a88d304a6172445c829711760fb42fa857107e61a7c42c875d0bce269c30588d91042074c46240c188ea030206ac021032e174406a88ad04a60fcc1448da487e713641f942898be617ec47940d581aa0084301826b032e174412984d9012a006404c802b0426488c14f82b707e60ca446988b10be60a220cbc9650042232400c802b0426094c34680d30196025404c8097255e0bd488e82c710460a7c1948939068a065c47c43f9924e160449e438f92a225ac2c0894c857324b49519126851313ec0cbc19700420cb419886eb11b2174450842538052006414481390042413c202904f0512047c12989a107e6278c34e85f5057207dc44c42b98bfe413c01087610b36277c1ca83f884a7008404d8253071e276c2e7898485130a2401082b9080b276c2e888be85730a2415c84b713c60fcc20289b687f317244c2428987f20a22202c12b08090fe62118021209e0fe482e8021117a172c4e444238042413c346876103ee108c04a809707f2101417a8d0c8847008482783f92122273a144d04f00420a2409585e48513108c14488ff209e0fe401085df0bc6133c2f2c9c30ba222f2267c69d0136025c8a8870f10d61dd47b48f7508fa3e9c29285090a5e117c4da8a1114060dfc4dd44638136026404b8323064e1b2c3348506884b04ac96442538c0a094a211c0211416174446940d581aa00821fcc51d0a3e14644cf90e313790ae615c80970a16026c7b383f38a32144c90590e313b10ae6010809b005200641fc904f02620a241f982b90c02094c1c7889f0b9e22321f9c3f909620064014813107e607344fb43f382460fcc01042b9912e22441f688a08513026c04a8097057227a41444405851223fc2ff869d0bbe1c3c8fd87090eea1924165922505c207dc2cd8375091e243a1fcc021112a0fe47fe89ce87f300640148137112a0fce14488ff0bbe0812144c09b012a025c15c909e84ab048c10242538a560e648ba41e1804222b42e885cb11d61d844774197a38a0082080c20d0ec103564b285d1116d00861298021114e04040e689fc804312dc1298101004227540cb828903c2008406a802d04aa094c0108297077a283c9ae8a1884ab23c41e141e1944600b40148019005609544d889fd03c23dd44f341e18a2a107c0f04297813602541c884308513127c01042758c0218aa12ac4c125d5065e1298021020209540cb42738d4a0354069809b012e431a12ac49f0136025c8124197944627f451589d501aa034c4f3855d0a6211c40cb91dd1361065e4ea84710a621a6c04d80970c0209540cb8273128a05ec88885df1d1909ce34d89d5013600a400c8099012e0c8c9048139123e0cb4164812b0cfa3d8c2f290ce832f025401480190132025c87f9073032e04e4856425588e2026c04a86cb23ba10d44d84253804200b401480190056091c25f92ea848f130c34181d185e625a2080c4bb21c626c40e8851b0a2204020e8c1d1048e23dc87189b11446008404b83bd1f4e26544f383ed0bea028c4f9877108460f4c2124247a1c626c40e88a23012e39847d38a2b12f217d406980290132279c28882470fde2512123c33102c507861de899483a3438c4d8891f005608bc04b8fa713ce286404d88d7043e288c1f682f5227d058e3508095013213ec88482b703ee0a5a0b0c15b21c102860ac90b081170f44413402181160084050409fa3aa424a010c0d324c6008445b88af013e05841a588d90666244a0b0d2630042027c04a80970d021bc462688b907a2074204fc16f05e5008611f92630042034c06a80cb24a6025404b82f302de027a072c0950032026401582970316084a050c08b11ae08fc1228161128a0354069802101960064015925305ea3cb48898823058e084c05080e526c5058646b808b048a091c0b08979267a1e4492293010f76058c0f089ef22ca0cb45f98a2a83c30c041a8416399364684515817b21b6279a0b0c9fd03a625e2083c1f72211027e70781912129022e04f808b020e0584430866f01aa034c01080cb0032020c9298581260e16fc07286830d0e0a2448f8a23128a2f244d883f30bfe1d8431482d10bea047c163828b0d9a142c8fd416181aa034c01080cb02c2434c9b1925301c9058606a80d30042032c1a29253260e1bac341891f05ea25e49b58a2a820f022c869809f0c0e022c08380d501421bdc0b1868103c218940b0901c82c7025404b861105e605bc7c94107a1a6181c065801901064a9c26a80a1812a026448f8a1911ae0bd433f821f01420b2c9b18329065a0a7c17681f7103102860698345005608bc48f8979128a28641978c6e8117027c045810702c602820e8c4632139058e0e8818b005608bc065801901064a9c10684d511ae0bd488e40a1813e022c08381d1031602840b1418b812a0264303818a81430064015820d014223dc47788ad0de21a0462685cd11bd0746069834482c74d8404541078116027c01592af01cb034c98386870695028604a809904ea02847bf826d1f09028613782731f8d022e04f809b012a022c04c8097020e0fe443e891f144625e426781d102c62514202832f1f723fa47c390091fee3ea4129825104aa0394222835b0356041491480a1252d074604c80970646) (q (ReplayFast.packedGroup 6 0xea6157809104d61dbc2f08259034206a42f1816f1e5e114c793413982aa03a4114800705063bf40ee803d058a09ac03987190e421cac39e8207080e102c09c8f2107523c9c795843d08ce0f141e787711e45101e7138f21027316147994007800e1fbc71b4007827203b43438229007a101c03a87190e4a052c1358f651ad6102c20887ef0d8619c43298f211e4e0d9400344078cda18a209cc66d0272055417e8f2a82731a1c114814b0ce209ac3f38139003e016440d80e11eca102c36186710ca6001c203481b8cde19b43388e3b1c9609142c28b4725fa2d9a3f3ce750332390a3dfc45508051c9e0708f64880f3d242098f60800f100c5e2840701b6001c0c38502875301543378671103508a607486870e4e052c337867104d608a476b8f49251609fc02d87e71c861efc9978f6484531c9c0a58671045221741d48e3b0332409c73643a98cde016c10980250ce209fc3df83a90816052c13587e7204e3d94710803b00ea1c8439e8861032238a2430c7f508ce391c21d81bb02dd21763388ecb1c5a066472b882780b204e2114c7270cde19c41468ecb00aa08a440dc365262108a6393828d1d96015440d814b0ce23b4c1148075007604e472b4229887a1c5c390929f0e7a1fd42338edb0816127c1148ecf1d023b7c2ce85a3045e3aea393c03f0e4e0a3476b83d5103601d498587210fc6209c4118ed2904f0a3476b814b0ce21cf43fa8edb08a6209c38d80ad02723a8472b81911d39209e27e88271d39206e336881a904f19c40c88e571033014409c4727807e0dd40a586c30ce2180c21c87271c8638b41ea827f0fce1efc03a87210e7a1fd4723881908b6208c71f840109fa38a40c890271c41208e2068bb49033393c2218bc508ce103471f4727829609ac343803f0cda206476b8d6b0e4e4c2c03a881b82aa32ba40cc03f0ce21f9c03a871903321c948138d6b1ce91f9e338815502ba3c1440342298cde19c400e8228856b0acc11f8ed082df19bc36282c50c063d443e78095211d052e336814b21d2052c338816f02aa04d20b7c16f0296042c33790891d86043475380e91d1203f440d88188297008c014802f0caa19b432982c502960bf440382b50fce0474744882301ba06e478e92af26620b9c7744823856a05bc336814b05fa19bc8448ec31e5603b4018801b0ce2208c1d38f211e963cca3f3c66d02960bf440381130c9b064475342b582de052c0ae8806829705bc037866d056a052c17a8172856b0534329802300523d4432686b9058a180c3f382b50c55208e0b7803d087601bc018801b0cde1ae43388603078a208c03a87210e7a119c20583a907c5208e22c862a90331a1c94048078cda0bf4731416f858a006c3ee816f00361386260808282df384c27082c502de201a407c66d05ea38120b7c01b0fba05bc7024807858a180c3f38df500361f740aa8e170fea1f8c96188068fbb4a9c3ee480781fa06443f78ea7022637fc74447ef8cda0bd23f3c0230052195435c865323ee06fc0dd811c8f8f4d242334687858a0f1427087e70d0e3db47a48f5507a2041c70946878fde008434387e709c20f14361866f0d8a1ae433882c50c0618ac7098f49263e0e843b8829f0f8e10d23f7c4e11ed91f9e27087e707ae3db23f3c4e10d0e384a3eec66d05fa38123dfc033003e2482052c0e301491a1e1e284e103163caa270c3c509c20f4c1ea8e1b03163cca270c3c509c223a434387711e9e0f64705477180aa4b6a343cf5b079a0f6470644e18d72180c31583c50d8619bc32a86c50ce20b143b883a10d0e10d414f84e106ca11543e787bf074d1f1e32a86c500da116496d80dd0f7f007413490d901691dc61e28f4f07b2382c0c58f208d0f1b0c33786710742016c21a8365074d18a63388155026a0bf40ae8e628bcb3bfc219858180220eba11cc239224a451411b90028473160411f82391f91160688982451fa913ee7268610899f0c940dc831e8847387c79e4405a246295a1f9ccdb041d0e3e1f9838e87f30cc41998bf887e707340e58b18871f28e40e98a2e8573130c17942978232061a129c33320cd07862fc8b9c832f0f3c1e39018831703e40b8808682c703e4083c04f0105035609590d523f500860158019019600843468197020e09ac16380d5119a08bc10682f50f7d035608380d504d6040600c802b0201041e06a819704a6041c46688ad116e1d848db81f711b2062c0b188b0820f008406a819704a613642ea810703c20ae414b8a1512821d840fb818a8573034c014809912d624948db87ee852f17fc04a8099052e0ca4850818a852f0fcc34f8927127a0fe4614892906ea0e542fa870f0eea0ae20c5c0d326c6062c196834b056e46dc42e891a83c30064015820d03c1041e01085d5032e03541298107080a17d41c78423131a0a5c4d54423859a1d848db81f7267a1e44980817b21ae266414b89b4880b25c450a8761236e07dc513816382f64592083c0d504a60fcc0cb869f02c6041c50a4163832e035420291b712d6008412985d507e6065c06a869f013602640158097045e23bc4c68297135644240b183ed047244cc18090f4880b0bfc12983f3032e035434f80d30692101450e8107820e1d82202c253004217541f9869f10b24c04918870d10d6065c06a867502f61014211896b129a47444aa44238136) (ReplayFast.packedGroup 6 0x23ba3e5c3c507c2412c41f9040810f033c04345b1a08e03c421f8073206e018c0d080cf00063de43e5903f037240cc04787e71016472497092dd076a0f142d8480b8fce411c3e5903f038241242b0843f01e201cc81b82a52076202c1e293030769202e823843f01e2000c4648f788fcf01cc45d90368f97411c21f80f100e640dc15888bb001d16c60aa808683870ac481f84ab038613869438078895706f424ec15b20610ad611f82b305690dc6134932305fe24c20e1c1a1037a06e43e59030827b06f40dc81c3206101ce03984e11ef101ce09e8e251c4201cc1b8904d046216c424e40738f6204f4074805f037e41240de903f09560684039930b247640e44698441208d1ec601e85d8827b04f4957470382b63de209ec0cf003a1c0c8188f79095603a40ad92af03ca40d401e80730e2e4adc09e81a10f611f2e780930889c34abc067801d09c24a9a255c0cf095640c437792af003a1f9c95344ab819e4abc00e81e50f96055495384ab1ef11f2e95781ef03e238947108585255e007406786ef01060f1491d9039012208c42ce81a12086411c078843f076a17943e582ad240240fc3d8d30903723c02381c891254d1bbe825889f1ef112ae81a824520950dc682587db0c160dc481b815b20624abc11881f1094e1ec21b8c23f056606840ad903101d20ad41e884a7208504f68258f79113e04f48268f7901d240fc0d080db00be38947109265206a00f411892af247601cc2ce85b10b6640e4985924d2086234c70c844b208a0dc482441c38dde40ca09ecf7901d204f481981bb123a227c824844f24ca40d4405923b012240e209ec91d03423de4047813d2086167c22683d1113e1c0a09ec13d02ea070c7128e2109564aba48ec2af121d246e036802101b9244e159823f0876115c228861b2092411c82283d901da1d74299846a900f03b4119426d855e4134151903b04da201a487d23b2071241e45b889f848a1762408c3c507ae0f0c1b1904084570c040be400f83620184173800b25c24af4986800f0455002e004800b102121f63ed904c84db02442d9904300ca412c06f80d1019e032c43e8f7911b2411c81d843f054609b412192f10352227c824487d8b66410c82580df007a0f4412280770e2e411c43e843f0886410c2d9904c90fb411c01e859d10fa3c1c821487d81be017c04885b3209a0abc40585e1206206a443e48ffa08e10fc220887d2085201e07c8f79208e037c4039037120e23fc117490781be03e47bc9047100e40dc4879043120e08ba487c0f91ef2411c06f8002920f037c07c8f79208e201c45c903691ff3894710843f0882410c2559048900f02440ad81a5055608dc405902b0882110c81f8807209123e60aa815b02a640c247bc3d1209523ce15b83df01f523be2208e9891d7168482548df8fc61f7c961908a91b3019c07c80dc91a7024415692e0919b0d9c77b489f834a227a464c18b207923161e39041009e0f1445fc891010922f61d888bb8b46412a45cce211c4a07c40f78584916f03b403b48b181e611aa116c26d045922be22683b4915b114c1b848a781224d7a450d0391d3640ca44fc4a32061225e11e904a912b175c825486190c21f8a448c171207909960778264911b00848254855887e411a132c1a904c91f6e226844f20861d8e24f904884cb168411e87630122023c00590392066215418d826b04c91d8e15280630ec6017497881d903be40d4135903904c23a0c133831713350ad62d087db056921f625690488fb700040058c9c8ebb024c21e8ed08e6f206c81e45d790fa175c39b8f9a8baf175c39bc23d0486185e81b85d9a4ca40d22ebc87d0b3e0f3415480f3087e019471182c10fb60ec43e692dd0e6e1cec3f185d70bb237e430d86171b5211ac28b8e5b10b221ac3ae87b325c20cd429992488fb70aa4079887d0582167c1e6843f00ca00341da87cd25ba1cdc39d87e325c2176430d86171b5211ac19a85330a2e1f6a43ec59f079a10fc3c58861a5ba0ed242ec1692079206e0d19033101f05a48554807935a41323f7c0870fcf059481e47dd8b4a0d5422683b68f7b3b8c4f74771939a1ef42e0476f9a1a4262395cc0f196a0cbc62d46c398b2341c1978cb08d0f1a1c606833918d91a1e199833117f5194e607833306622ff22c2c4a50b0912ae25484ab249919362028f1b151910162028a668c533d148414585893619aa267c4bf08db130417e44678652133a203c12b19cd0ea60958aba82df048c0958a4a82971bcc4c340498092433420990468093106c2069044800f001c0a58671101e05bc33682f51cc601249904229a5863bea024c007101e0b1402484e10fb907761dd915e82df05b486240078fde001a09cc01d0161001e003814b0ce204e440c8e628273101c037811f02e601a409c86c3080e055400382830452017c35c8efd03ba03a47958569037e05bc21d845b08ae3cd479183a9079e1c5c94044078ce2052c0038cf1100e08a432681390abe1b0c35c82c51e5615a40dd8407006e15140b7440782ba03a4337867125021c8439e846d0816101c9604139800e08a40a5866d0ce203a409c8cf1100e057426b83c51e564a042338721256e1cf42c287f51e5d16162518efb1d11119e01e87df0e2e03a4336867109ae0f1403a87f502b63cbc2518e88827308a409c82451e65)))) (q (q (ReplayFast.packedGroup 6 0x44e0748f7882130ad48254089822e41342da81132066068c115814d208a086c01480230012022406e80df018e40dc031808f017e03f4018802f02121d1c4538371207108ae08b904d018e23ac81b414d822e413410d80290046002404480dd01be031c81b8063022640cc04780bf01fa00bc224814d208616940d181090946229c3a39049061e40e20a6c14d0d9e045c82684490052008c004808901ba037c063903700c6044c819808f022a02fc90b9049035e08aa0a6c117209a112401480230012022406e80df029a40fc063903700c6044c819808f022a02fc07e82e52086485c1a6904905fe06bc94c8ebc822f00240a6903f022e0d2a172c0290046002404480dd01be053481f80c7206e044c81980bf01fa11140d68063011e06bc0848747069a0bfc75e41178052008c004808901ba037c0a6903f018e40dc03181132066023c08b80bf00621b3c3729049035e1f9c82284470457139408487310a7d086e0148089018e40dc0a2c25b209502260a6903f018e40dc089811501a21d241158089112e40ec4d28325058d02263a4822b2072044c81981170112410c22b845108b24124284904525664132044d047018e40dc3a4822b207210ec03181132066023c05f8089209a116c22a9049208a06bc06181448113077c21d8113206602fc00d821b0b4a1dac4539369035e0224824835b08a64112115c7370456114c01780b504d1022621d80d107621f4c1e280891ef108ae0899033011e02fc21d80c7206e018c084874701fa00bc822826905fe3af40d6c4a3209105360899033022a03f4017832d029a1f743a381ad08b611543f79048835b1f743a3814d0e92044c819832d018e40dc08b8115005200bc7128e210456167467790432096096c3a281ad017e03f40188301114e05f422284d905c74c8c822425b801208f411f903b11b23de2115c7dd0e8e044c81981ad065a045407e8031005e20fc12d90450b5a47e481c84d90455096e018814d107e1d240899033011e02fc0d680c7206e018c08a8117095a2c2c3bb87dd26f61d1c19680fd005e389471085ad0c4a40e436786e103be0c041a088010cd6096c0be82e905c615ac2fb82e4907f044c8198031022a045c3ee8747065a03f401790490fce1fbe8228ebd06021d123f3d3230806149428144ad895a412422387e720891f763a48113206606b4063903700c6023c05f88ff021112b6823843f095a410a0a6c14d0e9303c482347458b5a40e20a6d04d022640cc0d680c7206e018c04780bf0b6a4b8496e814d094e410c3ee8eb920820f148be88f71ef116d608a8113089e11348249217208516b613492f504c514ee2d685b50cd50c3e75e82ff04d102fe05f80c7805e4aba061c3cf118a3de205fc023005200bc0049037054a0aac81d9039017e3d4413140bfa06e0ac481f80090a760d24159904d08aa411422c904306b6116c8248023208e0aac81c82a520760ac481f80c7018602fc07e8031003600a417f88e106360c3c8198ebd0e8a4b74807903503b61bfc01e8f79118a22f229dc2b3209a1154822845b2092411c1559039056240fc06380c501fa00bc367826905fe0c6c81984e51d7a1d243a1853a8fcf11547984767835223ba3a0c5a1056608fc112876b0e7a1d6448945b181e206860d080748b3f08ec8f44539a08614e42cf904a8a73410c1aa843f078a13861d884aba5ba1f8c3fa436d8136114c00488d907c508ce232840b0316478a110c459043b002444688d883870a9407781a503b608943b392830e62127c824844125ae158404990452426062e26c8538828f019c00480f9111a18841a5408788660eba039c0090552003e46c903a8013062c0e18f7900120f1482380cf001e0554040804f20820f4c825400f83863de400483c5019e003c3f79030801f411c2208009078a03c4043904300e640dc10e81b9207e0ac4173800f0b3a286c8228093028d08760e18f7900120f140399037043a0a94464903a843b40cc823844101e247220e1c009208e06861ec904a8013411c004844103174124043813d893e410a004d04701e2068409e80091ef2070c81f81bd037207048188f012092062c9848741036f1cf43fa418b836e411c0788087208601cc81b81a1019e055493483df1e26062c81a805d2075070e82380f1027a06dc039903700c60684158800f206206fc4779048801f01cc81b904701e20ac400741b7a08e03c40399037011e02fc81981b7037240c4007903e8013411c0788073206e070c0478001001240cc0db81b9206240fc0ad8e151be5070e82380f1027a01cc81b81a1209608fc0e18ed0829f08fc825413d8b3a021c821813d1ef20f7c0439043208e01cc81b80db019e0f0c50d801f06c60db482284310102024c7858155029e40c47e0903f0372070481985092092139468b413d8b3a021c821904700e640dc03181a101b604f411983c314360d8c82280931e160cfa09ec073206e0ac4110821d207e12ac270813c84671674043904300e640dc0d080db07b6412c820823f056a00fc8268233011e40cc0dc814b0c49021e03990370b6240c40de903f056206840db9033011e411c07881bf2092018c0438f79079e23ba043c5b120621f9c0b3808690170f1c46747e7a08e16c481881b72066023c0d08073206e018c07881bd207e0ac40df9049078a) (q (ReplayFast.packedGroup 6 0x40ec82380ef009a3ce481b8063054a08f405f87e50f1a051c81881a507be286c042904502aa10f446f40bf80e6412c007904d044240ec82380ef08b202fc1ef83c280e7412c007904d044240ec82380ef0042019c002859d0b6640dc152823d00e61e2c3c7930d0e7a08940ec81db206a013401a80bf86c60dac820904507a6208a039c0732072003c82682212076412c2d99037047a0a942ce904701de051c160903104d602fc0e19034817f01349b24073801e4134110903b209616cc81b823d054a167407792e7261a1e2c0a39031034a050c4534049801e413422c904b0042019c00480dc801f412c00785a1206e1674118400fa08e003c821904b0bae40ec464800f2086412c2eb903b079a03c41f09041017e14e496e90490fc60db44119044801f412c00780d108a2411c822926d207601241dd860f020e41042188f0b0b2e0afc1e98d1a8093182c007904724da40ec03984572092158422890451c4605240a686030bfe18045ea8dcf1ade375c0ff856f0092207a0a6c60b0c561af4379843519f2376c6b786d70a3e103c8ef407388ae4124823856100e62d6c0a4d1eb0df625b2039c451208a411c068904b0776183c08382bf08623c2c2cb8b3a801f412c0108067000a003c10e903b047a090c81b9035009a079401a836306de4982007d04b00420024007903724da40ec07c92ce801f412c0108073093e41240d4800f207e053481d80ef02921faa0a6c49f2092003c81f86d7089e412c010807300ce002407c87cf20724b9c3b587590c35003e227904b00420024132800e8293018c825802100ce00143c58787261a38cc11292f3208a076481a836b009a00d20a3c0050fd640fc81e816526350426152843f079a168c45887e325ba4c3443240c788aa2362061c561035902fe21f83c7107902268219037054a0194078843b112a413422a845b208a4124049835b0186022205ed04d08aa411422d904901860d6c049806501e210ec0f69039054602260d4929a802740ec077845908a24134822822f03ca07b481a903904860da2005c06f022500160188005208602f4819800b0876112c2229049208a13f4991400ba08e002c82681090e92031c81b8005208602248188061017e03f400d81a500063bfc9708f7902aa4b740c7400b801641243a480052086022481880bf01fa006c0148009002640ec82381a500063de446c80f908a64a9c822815501263bfa009c0052086031c81b85a50e92022481880bf112e0694009400b801640dc04480050a5e02f4819811b005e4304117400b811240c400582e7029240fa005c0052086051c82685a5011240c40d980bf01fa1d2400592bc8293051c29780bd2066022481880bf01fa002481e8e9b069640e406680910e9206cc6df8efe828f051c084c0bd206600c40178091012640e40849044828f052481d8749011240c40d980bf01fa3bfc95e815b05ce3de40a3903e8293022481881b3000a410c03080bf01fa006c07781491ef2053477f873502aa4da40c7c7cb010905360178091207209a405e9033011240c407e82ff063640fc173818f23f905260778089206206cc0029043017e08ec45d80128213115413481852645004e71a8013076d02f605e80892062023c0029043017e00a40048749021223647bc904702b610fc94841098212413404490310356023c002904300c202fc21d84550e6a41148239369029902f6084904d011240c40d5808f000a410c03080bf207603bc0a4873526d202f422a9045208e05361ad80c3075d02f681d80ef011240c40d580bf011e01840a487350e86031c81b80bd05ce40fc084904d001220c4824834b011240c40d580310d9e14fc26c84e505c505260449031018e40dc05e82e7207e04248268005208600242258831209102f6002904310aa40ec07780bc82131d240449031018e40dc08482e7207e0014821844d035602fc047806116161cec2d280091f9504260029043089a02f60449031011e06ac07e80bf2579001604490310342031c81b81491ef2053c01880290046006c0449031000a0b9c81f80bf017a16740848009068a238482380f1114e40e474d8eb2829302f41de801b117d050e24f8117a08e11048244109817a001404490310062006c0118029005e00247128e210fb6413478185af0b5640dc173903f1c920d1205ed0470ec603c401880bd0786022481881b3088204241ef8f78821300c405e83c3078a022481880bf01fa04249848eff240200048f341098112127205ec089206202fc07e801b005e034421d845708a211641179049208a411c82690370366024c0788eff02aa02f40408702817b0f141ef81091ef100160449031017e03f4002843b08ae11448249045208e06cc04980f125790016823876301e200c400283c30b3a12040449031017e03f47128e210366110495e808f001640cc81b81190a7500160a492010e3a0f7c7bc8005206e02f481d83db029a410205ec02f022e050a002c3df1ef20524900871d0e7e4a0c1e280bf0436001481d80bd028500161e280bf029e001403b421b8476167c002c005044505260449031029206860d987628293022481880fd0291050e0449031017e03f401180290012037446c80df208e3de40ad81a50286203490080010e3a06820c7c73f031e0cf20a6ce092095045e11785b310f9) (ReplayFast.packedGroup 6 0x1fa477c440580ae4902122c03d048a22da1f7c4fd23f10f061c8842e876f07340e98a88876b145c1bf86d28763155464643718a5211721b7c51302f6317a1b6c6091d3d0da6337932c835f19c40d7434d8c063aba1a0c39918510cf605583fa864b04ac460416182c23fea187c12b19d10c06051851f239e09f2174c391264d0b9e0489314827f016409f42e5859a0b7a0add0df02b63f52171c6790d210b0e35082d110810b0626184bf14d50afe43592450f4e13c40c890d6857314546bf42b585720bd2152c3e107410a6e76a89ee84db10fc00142658722415a130c5c30cee4bea0a9c45302a509760c3818d0376140212dc02f00662d7476083a6847f04ac0918ab4846f1474896422d9e8e1a4a115c4390a4a4c8c2184225868a193a111c32f06723332110cf3f1ecd087659a85d11a99086e34486d0840f3d1463041db98fa306c8d48cc283b3013404241c38d4239420d8c6010df647320d7c6fb13e106b62f985e883430e6c099414f8cf2053c620418f9ea218c20a7c18f1042053c0c7c6750cf231220a7c61d029d059609191fa82a70d94991414f8cee19e4622414d88ee19d424b83751bd9052628e812b222e12420a3c5fd106505162fe80a30a3e27120a1c27707de0b6a09ec79506ed045e19989cc82273d343b0410d9ba23752084c51d0a32366a061c6bd0d7610ba05fc155026a3e5a05ec10d03110226202864d06660ce4534400f809631a2005c0f1186100160079037000a40c4044800b24ca40d4136890e801f0014818800f1ef2056c00580df017a40d411387210e7a0224158903f05664134823904b07b21fd44d69048817b0224152903b055640e413f8284811302248238855208611043b14089817a40dc044800f0ddd0226044815505e640f205ec0052062003c7bc815b017a022604480bf0122023c45040bf800a40c400581a501be003c7bc805f26cd02f600580d101960512044c0052062002c06f800f1ef240fc0d8815b011240dc0a7902a811340fc0078f7924ca40d401e800b000a40c40ad90470362037c02f923b2072234c98585b0802712fc17e40098ac214f2002c005001221740a9400b817a410c005801308ae02248244013817a410c00480c28017042481c8099017a410c036800901ba002c0099037054a03bc0078f7900be02fc05e904308a24114049823b25e209ac08490391c4a388424d84a51591042682380bf017a410c0058013206e0a940078f79047603bc02f80090122077c4538f3b25c216743bb873b2616031c82083630212286c9729045209a178c937825d0c320cc4414903e8213003c7bc800b002640dc11d90472616031c82080bd07b6410a063c03f07aa22da061c91b209502fe08b813d017b411c0058013206e0a940078f79047603bc1e7843f11761bf2009c013208d0226044903c802701ac00582b70012412c01080dd017e004c82185d7017a08ba05fd04b00160adc05f90430b6618ba05fc59d001e3de41ec800b0bae413422d8455209241142558e80801740ec005904a8113206c0d9903080ef48ec932829e80e70f3c45b4049846e076c01e88b7040e1ccc38f400b8016167405f800b004200242d085a3209a0a6c821400b801e3de4024806b206e08fc4658049001601b403585bf001226b4478834a8017003c7bc806b206e08fc034800b20620014004903f036223e48154049801e3de4024823f048a185a024c049209a00840048073206e022406e407380e6008400492cf0782410c82380f100ee1762039c073017f08c481b4077801e3de41e8803d08761a62039c049209a003c7bc8009056602243e7903902264b9c954871700ee410c226807280ef003c7bc8811001e3de403b803f20820d8c1ed83c281130acc0078f7908761d24039904308ae11448239049208a0f643ae8741035e06d40ef9033207e40e418d8f1503b640d2039c3d10df90126010800f1ef2002482380dd01e210ec22c845508b6410c82290491d02024c3e692dd250601240398e19007a40d479c90371e4a4b9c81f90391e2a098418d8317201d01ce0078f79047e091481b8f3920690126823800f1ef21154822845920863a049b4872125ba024c22d904908760f640788623009240dc483800f0f623de2024c0091e4a0d2c81f400f8012019c8258021001e413403980490c3e0372024d04b01f240ec04490370092090c2ec404980e6412c07c903b208e012482183cd087e167405f90310186031a05fd04b01f240ec823804920860f3421f80730b3a02fc063c861116102fe0398089206e411c07c903b01be16740249043209602fc151890e817f06941e6843f00ca02fc94f85e1001a0ec205fc1a5079a10fc3c382c303aa10cc1da40898092410c8259047079a10fc07c903b01be0344039859d0042096c1528089021101ce02490432096008411890370b4601cc06880df01f2096c81d904702120a9421f83cd0113030c44e8bdc80e70124821904b046240dc2d1800f209a0084033800900e640ec063904701ba411421f83cd08b60d6c270904880e70124825802100ce002406e8089208d01260398049206e22e41174049a096003c8268221207601240a19035048602fc3f2878d0fd640fc03980ef08b2002471082a5045a0b0481c826b11e61ba473c834507860c5c669414380e6412c007904d0442))) (q (ReplayFast.packedGroup 6 0x1b0e28c8d9c8d0f4a74677818f8d7e1b240c740898d961afc044422586521b2c35f86850d0e154411290648d3333441bc8cc28d0f000c19484b5098612ec65c86870bae1a640918a7f03a62ac234cc2cd23f616d428c81cb15611a1e3438a6f0396319a343d343025e43aa326c297244e061a30cc2cd0402145a2ebc51d02563daa2dac51d22ad09662ed825885271b2c36286b70d7e1b241c88265052610e22d9c5f31a5515966ca85f31b311566671860d19c9150697e8ce8888b32a420ec1d323d90b6697e8d62857f4bf4667413385b24452001c3290d961afc00180898aa2107483240038d961afc00180818a8215a2001c08104d60ca4001813301124a2415f8c3503de072c6cd840f89862ac2044c0810d5a022456684c30256074c7fe8de0811302041358329000604cc36581d3059a1ab426c8445011214bc0d487ff02ea46a43d487a3244a1e8443882dd1dca1ee40ab844f081d111609581cb1ffa297c2618c4e857f074c04041ef8cfa0ce436588670d2614bc42487ff0f4e2572040c26b0652000c09986ad08fa1b2c04081ef20ba301a040c081057e304c34286bf1cb90afe1358329000604cc22285590976344c7a282be8ab31b2c22287ff02ea000c040826b065204cc1a38619159a0ce433e87c50f4621c436d860b026a0bcc15882eb217111160018081026a09ac1948133068e1b2c30c854105e62b3419c82b121620bae0958a7e855b0d1c17b8a8b1a263d14158408184d60ca40018133059a130c1568d131826101c7a282bf0a5e020215fc003080e304c16686cb0ffe05d487c9272855b09ac194800302661b2c23e81ef05034bf460341ef8cf21a4c9068849108e0c3c3d391c106721f142eb87c082671b2c30c86ad026631d45f78c670cfa04ac0f784c31ffa47b20f7c2cb14d246748f684bb039a31aa099c6ad02661ab40f784c301fe04ac7fe822783a632a20f8cc9725fa32ea0f7c1cb02c3074c5384133868e12ec25e82f702662fd4600812f1ff904ce09a82cb025e423485882eb0666483c65d412f8256048c53740ff83a6323a044c2d1057e3952040c7110f81001687d874e800712d417a83290d7e03fc1a3808109661b2c001800502aa18640b092ab0561001630b85f301120a040918132800704bc0028081096e000a099d20f241a2ffa044cf451be1000e36486cb06521afc07f8003068e11f404481330fb244840f790e11bf6042c50f850283df12cc9558ffb0d6e09ac07481ef0e2e1c6495b87250faa1f4407e9079015a04c20f7c227227208c495781ef03e20302099c47d026610ac1564003868e12cc23e915d0a02141c25b849f1bf615647cb808922f243848bb8ffb088a03a4001917a8ab34bb426d40ff8aa203fc20ec689044b193c0dc8224856342c40ab90e0855b0d1c04490b1033241e2097c4b3096a001423e83290d9616d425884b7025e125c08f911b159a3a5c424924509e231940e98c88825f02043658329025e12dc00284b50c3216d424a8365074a013c17e8f97154a2ab45558a6d0b6628ca097c47d044204bc9358496810312dc040408585620ab48984081800a10741cc86cb065212d425985b5071a11f436286b70c3212540408553094202143358297178a3d9a042c52f07320e7c2b980850ab22aa45568aab154e18341d9455985fa3e5a040c6cb0ab212c420e8495065218642598399073e12d400282f70e9a03440408f9714fa074c551441d8d9612cc25a847d092e12c425b86c90b36164c145857305fa4aac79c803b88460e3a002c47d06521b2c364840b0aca001489484b70076125c2c9861904423bc45e290b280771594002840b092a0e7c3658329096a12cc2da861900750dce1db937119f500ee194834705ee02147cb808922fe43848588ffb1df600ec07492010e3a01d41ec917a800b15942fa832906e6130c25d813524be001420e879909e229d40e58c70883b17d43568775092236640e68ab6800b1b2c36286b70d7e1b241ba841d000a166a1b9c5650bea102c1b986870c9a07dc43c8c3a8d0f1594205864d03ee12b2326c47d0d961afc36485950ec23afc96585011bfa15449ac4623a0a60b7a1b9c5650bea102c19486cb196e36b4166812b02920b741ba841d0f324c9c3a8837302ea16ba2ecc6192539001614980048acb15942fc85f50bb21a1435f861b856a184230cc4a31bf61ffa30bc6870d8517a697e8d4a8bb3379c97e8da08acb0ca436585648baf05d476e4565881612c425b8565159a16d623e855101fe1a242ac8dfb1de212ba2b2c4b5096e12cc25885f90b6a19d42eb85650a5e1ffc0ba85f91d2e21243d385d9222a073453945d98bf245622ebcca3233e2b122b2c5f90d5a219c74b88510f02175c2b283311989175e2fc86ad18fe159465145b59a0a374c0ea8ad284bb197432a86630cd23eca097c25d0a0d04b6096812f0069065e1e68196818319c406045b38ba24392075c09101d516c634d87b68b5f1474748423b84763ca22d6c445268109161ec82448b4b10fc405400f82da003a2cfc52b1b990386070927c8b2f00e48d745798d1615e22acc5231231155634485588a7f019c74a453b88a6209229cc603223d145e2f98d5689c317e468144ad8a3a4242252c51d142512762fb8d5e889b17cc6b2441f8a1e107a224c6f3176d10ce2e78b62881f) (q (ReplayFast.packedGroup 6 0x48c52f40ff82560ca409d82b10082048c0b0832902760ac402084b701fd0b0e2b885a6856304ac0918c67096e29a209dc12b0082000c17593350d4219e419486cb0d7e394434988490dba0ac4161813b19ba05ec27785dd19c904ee365867900820bac35f832900060b4423a84b70276467454442b188de04ec67284b7076e33ea09dc11f266a1a3435086791ca21a4c42486dd0f4e0b441588191065a0ce499a830b0bbe0bdc09d8cdd0d12193c29784ec85ef125c25b82f7159a1a24327898702a649ec88242eb865e0ac68dd88490f4e06449394225844a164a156c29b0ba21754662429b89ce2c6a112c93b0416166a0f8c21917d507be4ff8bee83b71a3417a4041897a01020e4c12b17e90716095818e827733d4674830f031d04ce09182ea825f104421e8408808304ec02084bb0962000c19481cb038a0594095812f026605ec55741c5838a2ae436a8a6e838b14747fe8ac114ee425c166817b0fda4c0486b413b808212c425c84bb00060ca435f813b0a3a04ac7fe81c50d12151c327832d03962b0453b909702f60a6a0e2c1cb15bd04ee09d832d17e6072c55d413b83962abc55c8a6f15762a440bd854713de1ea4912884b027613c20c7d117212d04ee92588f1047d010625884bb00060ca4135804109621afc09d92fd19ba29fc6748c6702461a242a3864f059a05ec278832d24e105362978e8a827712c425d86bf19e6339c0b28d1323da425c34485470c9e05ec3f6832d1fcd0106194826b0d3601046798ce702ca47b44b98a8b0a1e05ec2388bbb1eba1fb43fb81c5039248c498087530f3613bc27589ef0b5e0b94223833b082a4d5a020c6cf0d3619d409d8a81110a29fc534850f02f611c4095848d1eba1fb43fb91c124624c043a9879b09de13ac8e589ef0b5e0b9429b833b082a010407184088277048c0ed920d0d5a02267fe8c6680070ca41358003044a04ec0a6818f096202240edc1ef03b6147453f8c6719ce048c36a41db8d361c24912907703b507be674857d151a147412a418f897a04ea0a6c13b097a0ca42588fa702ea02240a6818f03960ea4099812e831f053409d84bd0652022400184b11f4e05d40e582050a3a2aec0998a6e829b0894194813b096212f47d38089000605342be4165824611ca0a6c135068e0bdc7a290b108e637ec158413b8276063c1358329000608940a6868702c904ee0c7826b0652000c112813b029a059433981f103de31aa0f8ceab07f207c4103c1cb096e29c20f8c1c3033613c43c88195248d063e13583290006089409d814d02ca1a2c3398089031e32ac6ed8eab038612cc6a285c903364dba0c7c3290112000c112814d04d605940e98c75182a14643508f0882cb0224512816519fa072c36841658d36074c8f68519059a47ec0918696829b04ec3458673044a0ca4001826b02ca02240a6869b01121b2c28c88592602063c38a852f0ffe05d47e78206831f1a6c7e78f4482cb04ec112832900060224345814d0d363aac0b28425191d059609d83291d56089400180890d16053434d842502760894194800301121a2c0a68d9b1b2e30d43d28b44829b063c2be814d0d4207c20a6c5191f9d04ee11283290112000c09d814d0afa02240b2818f995611446ce416583e21a846048a4c829b04ec19480890df904ee09d8225029a063c3bf818f0d960894194800304d6111423e85030a5e0cc425b81650a3216220b2c69b0e2a18f40e981651595063e365847d031e140a0edc6e923d9063e1948003044a14bc135869b021211140c783310e2a18ec0e98f411b35063e34d81090e124894374414d829a19d4001869b24cd0536365847d0276140c29787c30aa6153c8b6818f076504ee194800308fa1b2c8b68175029a14bc2a785530276061c01182ad0a821a6c0ed870d10d6117c0c7c60b031d076e33a832901121b2c28c851d0a3e076c6358cdf059a12dc8ce8a8283b719d423e86ef268632242598497111e31f41ba81db0b9e37b465346efa68a4d2c88a4541865202242a085190a3a1bf46ce4541855a0ca41128089000615040f884b704aa29e22a0c2ad065202243778acd096e1502377c3290112000c37786fd896e2b32377c6a1059a109494442ad865208940448a250652053409d852f1bf605d4112800304d6022437784b7088a0ab4198869b13de1ea43d192250d5e066c27846ef8d360424386870910b221ac9129301088a1ba419890fd21ad1ba620384f08afb32ec6d884518d42175a20ec51919510a4e25b838e829b11f43658501065237ec2578ef10652022423e86cb0a0237ec25784510d7e1b240a683bd26b1053636583291bf64a74044847d19720a4c0c08501095e0dac0368175044a000c8b686c904d615f40a693bf03b6146472241db994633dc0998dd4829b022465c841d0dd205346558cff18a246a491691ba829b3aac36590771d2e19d4424920f0f4e047c0ed85cf0dde4d0c0a68ca68ddf04cc0f7c1ef18151ba667e8ca90bae1b5e0e586d39b361b4625b8aca883b022428c88590e124c04425820720ee1a547848e86840f1074600820713dd107620e87c52352344a343c51920ed15f67608573043248e42c9429388fa1b2c28083291bf612bc228806d22da1b1435b8297030e19ac2be82930d0d15f6228806d08fa1b2c8b692cb031d0a4e1de82930af9) (ReplayFast.packedGroup 6 0x19c11c88b289d723ec27584e700d63ffc45944ed80d601a45a944eb92ea1bdc27391d30c21139e267894a892719ac18e927e891b12342498de30ba63542249c5cd0b8e352a246cb3316ce17145b64197832e40b477791b08907199c32e86630cd24b7c2de4197a02e065c81144738eca169a228c66f0d4e196c72444058ce23ab42498404888b15dc0f2859488871bcc3154437a31610565028e68813f027c0cc819120a10c961d383a30c0a4522043c3250256188a006c5e5001a021a207c329063d053e72888590c7648c427581d3029d0fe6352866b076f121424180348767110c235433b8d361a8465d40a181423fea19bc51d02562262187c09923e90a5e0dc8319052d0c2e338892e85ef46ec8e187b885d71a6c4c542e58a3e346a16cc51d09f10ac61a388e1179d0a6e04882a325c1089e2d68d3b23fd089637d85290c6a10d407b818c838f181c11282192509063621a8f9f085d05360a68d790bfa2f820a6c5fb0bf22ee207fcdbb17c217dc6f340a584024cec2e3858c80871afc3648761051618d2020c52f23b9000e02080890006010c0a68329014a32a436b8db902f604ac16c8c4e8087010c052c1d30299010e0018041065203fc25a8b7d029a09ac0218db519322d446c491ad0f221e7448a8c40808712d414d817b0086365c61a91a90f522d143d08914808705ec238812b235a071c3c8879924624c043a887751c7213ac88a85af091e111c2098043014a14f44028722829b0224020800306521b2c3649335029a31ac6758cfd02f612d466f84bf235a04ac23887910f3248c43a887751c7216bc24783e5013a0dd421b8698829b06340018089029a33ca0c6c227011206343b98ce6844f063425a81c5839a0bda0c6c329038a0ac40f79053212d046e0c6927b26da046c01880db078612ba0c7c1bb24f503fe0208089000603fc4f0868b0d7e1b24135818f23da33cc67e86a1059a05ec113840719ce11c41258307065a0bac5c687fd0ef248943f882e5091e07dc8a4870f0b0e3412175c52f1d92193c689424b8f521fc484b4227811203fc135818f23da000c679817b008233f44f086c90496344c113826b23da1a84738870f10b21de436c8eb10bc6343a125c08901fe09ac0c791ed000633cc0bd82cd0d4201044f086c9044e2164980925d060d089e68785f30bea341466c85732255063e19480ff0112063c0208226831f092c0c780410112000c07f81d31b7212dc17542d9a3b648dc8d4424b831e0104044800301fe27843458329044e1afc278879124624c04125817b03a636e2125c9ef222a074c1968de11b72272c5d6418f8082022407f812b0246074c36940ff849603fc02082d9031e04ac09184b505ef130c53f418f85ee12d40c78cde85ef130c0c781cd096a29fa16cc0ff0496010416c81d309860bae278817b0f224c0488a8acd0396194216cc0410256048c25a81d3081d092e02083290496074c14dc4c30615092e63584c305d503fe020800301fe33ac0a6c4c3039a2a0207fc1cb0082000c26180e383a62af2044c003029a038c04480ff049648541e282cd0b92175458e8b1702f61afc364829b229246dc0fb828b16460b7c31687910c161b62125c14d01c6022407f8041000633ac0bd824b0baa2c62125cceb266a092c34482cd0d7e13c416c87910c7648c498084eb157e0c1a16cd2f909e1092e9cd8cfe829b022416686a101fe010400186bf09e21e44918930103a605349cd936f0c7619cc0a7851302f647ec1838e5f09d613bc196852f0bbe193c6ef414d81c6172435f800301fe02240e984f10f36214c3c8930124620b343508041241a3a5c31d8673029e144c0bd91fb060e397c27584ef065a14bc2ef864f061e376a071c14d03a6038a0a6c04100064cd4071808901fe053425981cd096e29ea0a6cffd19ba13c43cc8775059a425c8b78c0681c7022416680ff0082000c135814d266a330c675895b096605ec66f8471181613c43c8879924624c043a887751c7213ac183819f091e111c0da833701c6381a0a6c089059a03fc001814d02f6053c907414d829a03fc04484f10f224c048d48041000631020a6c0ff011213c43c89301059a0c1c19691151cbe1e643a8923104961a8402086bf0a2647ec0cf809d05ee12cc16c84151c7213b40a68d9c85ef3514344864f0a5e13b42ef8d4085b303fc04484f10f224c041668307065a445491880410d7e12cc17b8d5905b211c43448bac85ef1b2c3648e848497022407f80410006092c67b8db302f613c43c893012352312a125c0ff00820bdc356824b198612cc7fe8cde84970bdc2fc86ad01120b3407f8041000609ac27887970f221e643cd876d26021d444298e6f067636d40bd8d8d16b6072c183819f04020d3c393824a867703fc04484f10f224c0417b85f30082000c187817b1b6d0c3e1669115060e0cb43758dde85ef022416686a101fe010400191fb16fa12cc2898d3081130bdc19480410112081e1038c6a8617072c53842f780820ca407f808900064cdc7fe8c8e8113074c17b80030652010499b80ff01110bde19481d3096e0bae0e68a68825f094c64340ff81fe04bc17584b70246295a175c12f025603fc603413b99c204ec2f98ce48277036458a412f83a604ac020813b096e03fc61a40e781ce04ba0b0cd931a5104ee0e980ff0082))))) (q (q (q (ReplayFast.packedGroup 6 0x146468c42c18aa20b02092c12508261044206907a8827461420d907c824b41fc8c88413230d03360de84ae808312c4011c023197e139c25d8023197e139c0118d271a5a01044248141019a049469185130b661c32092c54322b503360a08d15076a4d4a020d1bb1831008e0928023198614546628041197a18046c98cc7162208042e38933199101066618515028217e41bf812b11d9008e0118125008203342a884eb8a4a101623e9304819b101406685f31a6e2cc40958201229a425a066c51d02821c243f881d3019910168008d33212e1fdc3cd91db183903366989319212d008e0928aa109d601040a082b9080a078438487b5019a154447881d3004510162aa86f30d460ca430189c70a5a15447ba93ad06860c3628786348573074c69e40cd82820ed406682b909860c3454740239656362c0118d3e819b033468c401380261012187c013061d0fe600983f8876f004c1db445180261142096c0130259071e00981c68563004c15841f1802607c212dc01304b5175e0098df68b7b004c46645ad802648e22c6c013267d162e00993328b13004c8b04587802624ea2bec0131c91158e00989b88a9f004c310454d802642922a0c01311c114f6009890a8a6f004c760451780261f3a287c0131ea1140e009890889f3004c8fb40dd8026037201ac013006913be00991b889db004c8df44eb824a4bf4274c1d31a851176305832d0435053e0a090b7029d049625d845d198a332c09284918a8e456a092c125097a29ea092ccbd06fe0ed428e812509221fcc3af8e61198e170c817445d897a14740e5905d153901a62fd8068861b2a6c2748a92819b35042748d3080d3080c19b4041808201a434083b10cda1a8c066852508fa15449d688f1061a14247788403095e00c4261931a819b0334020430d8372061c242864c80d301040348525019b154422e4069819a01040348d271a2a17e46968cbf0a3e3d4c424830d09cf074c692430d8a860c32034c0410a3a139c2f4855111e205041da8709109601a41aa8d53091a309a034ce6f1a3a34fc59785d100d107862fd81e089cf01042a1852108bb23c416043b58bf217cc68f42c18d121762066c0cd18fe0b0463b86011b2632041da8c7f019a01041608c770c02364c640856d0d4614946b88c79097631f428a845d0bf6000c5c3445d82821c2c3af858b04022c1a160cc79028217e425d8c7d05720b021dac5c7160d0dbe424824ba48a27fa066cc8525fa31e2034c51b06fe01a431c863b103a3e32020c0410c02033463c8d271b2634a41668b270402171c28b8d2a819b010430080cd06de2df41da8d9304960c1e66081d31a61092e238845d198a331c601812b059a15b433f817b04960c1c629922a88bb05ec22e91a90f5211be91289fe88bb074c60d43b598fe364c6408b070402171c4998c8286df0334340866d00821804294845d23360cac8ad833d8026438c30086f30a9a3d44318833d0c41053e6c98d3e819b033463c8cbf1a4605ec0a7430d9cde23c4694414f9a46144c6968d27028234ac2f9922f029e2e6c69440cd819a17a418692fd1a710c36287830d0be60582186c1410bad0c0e2fd85f31751058682e8d52819b4bf464240418082345c63b8d151a36347c59285f30a1e05043849225267501060b086810cda1a8c1818d231a4e34ac020846f019a34a430e92a111e103362fc851118f232fc0a08c190e121e8448a8b26808301041f6851109de0332181c1610a360c0c1bf836f061a34dc1da8d351b261bac301832d1742139c24586491e85139e3f9875f04063c621dac30d1a6e0dfc28d8b290b8e309a1b7cc7b09d2320a181cd3308e20c0c478852f23ba3522181cd3308e2146c6a38d490ae20c0c02080cc86070fb42fa814125fd05860b08d151a2e11c468d8c7702820c0c478852f1a3e17cc1b743039a42143c68d8d1d0b8619dc68f85f3076908b62e885c3165d05860a081611a66348c69c8e530bf2146c384884b0fe208b20b0c4eb0a220c0c2fc84e71a5634b41f6856f1d5209445cf84ed0c060582277c60b0575139e2fc814109cd10de1f6843689db050440a43038a2213ac0a08d271a9611c46a485f507da0a248ee852f11e2351c33b85710606416a275cc7f18f631e4186c37f0bf20c32274c3ed0a220dfc238934d0fe61fb43b492311cd2335427444e788e20dfc28d8f58876b050434841dba356469c272910a82831a74664814103a635020a0c4bb0d3a076c695812b02810d566968e591a95076e25b84b103b5084e1018a9683b71a746648a9b03aa35020a0c6ab0d3a1aa41028d52826f0dfc65f40d78c0247ba036c31b24f501ae1aa838080cf180418540258a4e1172011c5c7205d005e2918ef28027004c0e580248027005c0118013111500de21f83ae804700dc03380230986264a034c5f90769019e00b84d505e9008e0ed8017802e008c03380691125019e26080668047019c01184c1090e44ba011c06b00ce005c26084b9114647643e1401782aa008c00b8069026e0502034c4b300cf019c08f806b274e008c00b806d130201a409b406d806e12c425b931680d33ff428a84bd0f85019e034806702e63e5c445406b897e035c373834b004a1b9c036806b006e240c4cb83330dee13b4308868318de2622012c4eb12ce139c00b80250ac6084a273c4e700d6) (q (ReplayFast.packedGroup 6 0x24044828c03184a094c60b828d0cea1abc82a8147028a0c04435879b01e60fac1f385e3049e1b6c1708121066a234c09486fe86730ce45ce85f517510ce62fb85fd1a3d0c0e0a0898a8487079418180870486132419c430383ca0ab615682710ba2074c595427184e234f20a7c303029d0c2e304830a85273dc44f541e5810e12c40f2421d86520d2c2b141e5810e175414941c98d164b7c2dc408b81163adc80983d3203d052628e8f40810f08748db876103ee021c0f281491d2e1754424924508c1021e10e80870ec207dc6148375236e07242c285d50386122c83445858b0a16720e4c2190ec230a402d8043255e07222cec8791605161628e848b8cea3a5c24588490c921e4a0f2c879187d021e10e91b70ec2021c614805b0ae607dc10681e50b72182c0a485d5197e34bc17b8c18829321e457b4087810e1a9c0a4416188fa175a0a4c21d0ec230a402d85ff0ae619bc66d820d03ca16147cc4087843a46dc0a480410d1a0cac1a38cb90ec207dc61483750ae619bc92d82f50c7a3c7c0d881c302c221e40434149843a46dc2ea87611852016c1ba8573041a07940a485b90c162bc466b446197ce30620e4c5790745021e04385f70391021e0438b7683930724043c2cd010d07260e488ec883f1bec75142438ba2173c358421d843a008c2e786f31b26187473085f10c020b3c2308d111e1230dc62a8c4b1856107c621421d843a167435a82ad1d2e212442992450f5e1b0419986c717ce090c1a846c79d2e211c8e08e5505ee113c19988530f5e1e744249245118e2f9c77289eb06a206944df46c195f6175460e46b58d36173c2e88af5164e2cc416585f308491ac63588b2d25de2b8a358caf50b9e2bea355ca2f0b962a1a354c38f0b9619322efc205047e177c92f41e38bfe0ba41c8857503c51a66372862a8d2f32cc82b43b7876e1402343c69b0d3a37ba0f8c60703e110b621685cb1b8e36ac36f8ad8885b2d3c52186df16ad05265a78149161d0b9e59285cb1a390a3e6a785f7174d0a3634e870d26aa17dc57240438df617fc33782e71d46010c21691f31ee60a3c0d8404385ce19bc61487610c3e010c1c581b1051a421a339cddb0b962d82245ceb5091512b62568ce883c710c411581e318711946057928b21b919360e581d3158d18f62ff932710ea165231cc1cb0c7118ee5e280b48c734464588462383b245f42cd46218c42172c2ea8a988c4328c42e48a3c8c0b0e2c993412d804244a41cc888f0b2615dc09645e98baa17245ad428d8bfe1a9c35886b5264a0d244ee8435051a47922f2c5f507da4692112c2e70c0210b411245df8d3a48ba2eec3b70a11176629086cc8b6f00842db45bf8ba2170c28c90770be62daa2dbc603061916ce2db85b3086607542a545b78b8617446c68a3d03aa2c722a5cd010b962c6a28ac5150a9510ce2198b588b6728ec2e58ace8a972da42e58de48a2b170c2e88b6e8867172c6e7422d886608b421985dd1659088623b8523044112a62f98aec88f7147428f92108777033c068855c876b1b0435c8634860f2c8c2e88d0685a30b441da8d48860b143c31742ef8cca12a42db421d843a17542e78b6885cf1bec13a42d1876a17d468d42ab8c3e0eec2df427183a63312130c69b0d3a37a212cd2fd1b3d094e28f8c16844711fc2eb42138a8203020efc79d13d5073e0828ccb09d204146658c2303962a7464282d10992352c0a08d2d0a2a10920e1c51d0a323492082c023008204140e181cf09623a5c23d8849108e1e9c111927302f60c1a0e7c023199a0b9c26482608387300c0e581d314b2132460d4105804601041298679020a1a4c42488470f4e1e74138815505de335c23d82d10f8a0c147bb82f105da06ac0ef82ab039e084c33c8693109205042da81c31cb6096497b883688f7318c0e98c7c85df3334173c1d31a8909c626b810584a6008c25e8104839f3a5c42987af10ce335c22788490282349c662915106a2176c13881cf05cd041633c804104c23a5c4338cd71092211c429844f0f4e1e743d7847b05a21f1418282ef05da023c08282ab0a964d3c0e58ff88a9705d40bd8fa7198111ee63181cb14d50ce666281cb152d098666681cb153d094e0118041184a30745f88c03183219d4433851d0a5e070c0e985f91836456c60b421385a246ec71e82f712b22124429844f0f4e1ebc18290d7269e0a8c10942238672470498087c10a5e49cc0ba8fe2842703bc363412f82564dba020c041180601041118c62808304bc19782531849008e01184b5008103661658260808301046658023096213a2020c6f300461a8c1098041198a03642d985fb06522e2a06cc0410a963312020c2130082036419483030426010406c8329029f2e942fb8d4881b317c437980230d460c2c1da86f3004617c4351830b1a3617d46a44041842601042ec8023029e036423d8519165511ee0e98141174611ec60d414f8de619c430185830a16074c0a78c1a8bb3010415c454b81b22c4219ec6011b2509462a5833c8427084c25b80228427176437980230d462a5c53582131492180c12885f9151e000c185425181b228c2109ca970bf6084c99e91970f222a6498086eb065a218c1288a9a8bbb172c6a345d98082072c0e68cc28b6717c42fc830b197914562f98d5289cf1a2473541a1823a068401a44138a3e) (ReplayFast.packedGroup 6 0x1dc11880410c06004c224898f0076036c1a583c501624d6c132839105d2010c33380b7081e02fc12a928b03020ff4031842c817f30e431a86bd078102de95d8287187210c2058c0890082180c224812d00ef022400982ab255e15ec0ee403b802612e40208013011200ec15b80210272071c00d80b10062086403b82310c0611244c780db06960f1434988530f5e04140c092a707720f8c1ba80bf0a72018c0fb80b6817f4a9c34682f5004208742c59235257602fc11c8a35145a2e5c51b41058082180c0098449131e1a4c42987af192208c406d834b078a0ca465c80631f9e041412781508303010430180130892263c346869310a61ebc17a82b70042071c018801b0462036c1a583c5030207dc13f856300c602de082824f0959018e34682f5016e335c4339079227245ec078808d00c60acc3b341818042071c018801b043221bc29c858b0a7a48d405e91528077004c02080210272071c00d808900ee08c4346834d05ea1304953803a8273010430180130112112409680778c06187c1558ebf255e04e403b417f830605fc282866921b105fe0c1850682a30afc2fa8b1f0b9634220a2c51920ba33a205bc2590b962bc2044c0410c06004c04480b71b2612e40a282250b661bcc01081c70eae07940188403030214b20a2c6f30c060084287854f0c5902de020860300261a3401080b7038e086400d81e3045e0514112813505f24a9c13881510a1e00ea0a8c2d5090205440bf811c84e31a3417c8021038e006c0f192a7026a09c405f8dfb094e42f4058876e84e31aa435542598ca61caa0f1c219255e04a205bc041002608940968089077a02dc25c81e304b2098632a848284b31a2c86c846704be13b425781bd21560c820f1c68d05f204d40a3834721620e3c2e892c0825b263c0968514828b1bec9ac412d83c61a4c42391c10f3a04b42e585c3028a2bea096c2590ba24bf45a440b780420372020c0130966004c25c8040810f0f6c2574041802604b405b86f3044a021c2ff844903ca324402085cb071d010602085de844b13040094181890a155c0c0850883cb17fc132839105d23a8c94585750455052e1a1814a825b004c25c808704c2074c0f1410598b6172c581404180822b942fb8d7c816f021c082812d0df627742ff90af016d04b60438515020a004c2628087020a0894346847b0d3604b2082c013096604120f1c54b0b86174458e414586661ee42d089ea820b021c00981050a2a19cc28c81e302890416043898f04e2021c00981e3020a09842df81e50a950a3e0c2899a851b06146c041458c6e263c7e7814516e61a1a138cc9120ee09c42e58145167e17f457641e383c60994029865084e301040a28d7c84c33634219425584ca0e449458430825b0c5409642538a3a490a082c5b504a6147408241e584a6079483b4253a376214c3d782f724da399a127ce6706a20cbc27141e583ca2e042f98b8283cb17dc2fd8c54828f185c0f285d1060e051c1978b028487015c01a41e595e2174430b410d860e074c0864147961e174465840878026494404341298d1649d2043c013010e04a40a385d10a3a14645e084c517a5051e28e851915ce13145744129802604a42e8814703c9084e28c851d1b29079628e8519020a13146254129802604a4977851d0a322d1c2628b588393147428c8b448253004c28e8519020a131457c4087802604a404381c90cf207942e8905d13f22f042658a4e83cb12a457540878bee17ec0438b65028f07f443c4129828e07240948ae503ca17445ef8b9326aa0b2c3cf87bb10924ca419683330dd62f8a0f2c1c915da1a7478441c99702174457041478d1a0bd4107886d0f36051c33c8e510d3a3b1410185ba828f051c00941298c02364c094812da0ee394433c812d1605051e096814704aa28b20a3d2fd09960412096d2950c8504a634d869d1db20982082cd8f186d021e62a85d115fd01062fe85f517c9004e0a38105002604a4043812d05ce07242fa851f008107260098b310b96353a020c1e5008104b6301812d0c7218820a7c67913f104a6094814f0a3e051c00982e6829f04a40a78147067207920a7c1470392172c57a4129829e072433b8128829f07242e181470282004c0a78c1d04260b9478442138046089413841c9828e004c0e48d1d0a3e307c14781e582823c220e4c013028e072460f8679025107265d38c1f25de351a0a3c5c90baa041400981c9010e051c5b58afd167a1a7433c85f50c4d0726009822d039217242ea85e916d62bf459e85190d3a19e487741c98b921754447811f23062bf20a3c6fb0bfe0e6475191ef251621ba0a2c693051a2122094c1050732223c08f8696820b004c97e8a16814314740958310810f004c116404195ea172c60f40138252079404381050ae60d047b781f7002621e412940138252041404380210c0e44a402091b7002501062b9883b028d004e0f28129020a15cc7b781f7010e0d040a28129020a1a3417a81e500820d1c78f80870ae620ec10c80210c0e44a401a8f6f03ee13bc2c986710d1603040098115096e43840e481d90142182c53d8d73153d051e3538212828b05046108c171ebe2fc2082c12903ca021c34681050c061a9c19481af055904a60f2808704860d043b081f718520dd48db812909620ce4209830282530ce40a08c2116f6))) (q (ReplayFast.packedGroup 6 0x1e9c34e8025002a12dc0a28045097a066c865819d03a62f6c5c4804722a1067633c868f108e1e748db81d317122f5448a8ae8833719e434788490f4e1a742fb937726860b8a022c025008a009c33c80130d1e21240a2824b096e000c30081d3097a19e434788530f5e21243d38c8f046a35da0a2c027004a05148b884b7097a19e4009868f1092491434e819d0336476a0cec6910bee432a0a2c025008a0054013801303de067204ac0030c02051404c8095053d067633786a7000606c425b86790d1e211c8e081d3137a35dc0fb87611b2e051485f8d9c828b000c30085550296143c98980dc822723a47ea4047808e46d200ac025097a004c01280270cf21a3c4249245096e00544ff80130d3a0b8c0e98564802b005410940478bb61ee2013c0250026009c25b84bd0b6a1a7433c868f109249140fd85f720c5009e01284bd033a009425b86790026009c02381450d1e2124423924523820dbc66e8cdf02264afa023c4b70cf2004c8db81df008e19e46718b150d1e15c40fc41df8c16086c19681df03df19e402341df8cf2338c58a868f043e077c4234027833a000c02285250eae004c0128679096e1a3c4248847248a47040a28027045a1b6c8e381ef1e19009e292847d045a009c22f422d93fe044a0a2c14519fd044e67481130ab1009e29780270a01067601284bd047e004c2da869d0cf21a3c34888490be649140ce4045804a12f4022421d8c0648120fcc473109d04de1bd8136824312f401240458cf2087434e802502aa004c11f8c910d2217d48dd8847109e1d9442492450cf235dc8ed81f7008a1d8497e82cb0f3a1a744ce8b371aba08b409081f90ae2192c2d4835d052908fe25b8024843b19e40128013096e1a74648821d0d2108d60fb8b12845b357410f8b36843b4bf45a141fb93fe2e3a0d7c21d22b506764ff8ce0825f2fcc6d740158cf21a3c424924523b635dc02288470f3a0b2c178882d0d3a17cc2b787b31bda07ec8a882e3108204842898014808f0b2c0974025808e009453281cb182101de1ba83ca804b011c00986790d1e2124922814f147e00941bb8a50804b011c0a78a89147e004c33c868f108e1e744249245004a29d41978048804b011c0a780130cf21a3c4249245004a27fc55b4025865219c4023814f151228fc00986790d1e211c3ce8849248a012403b8333049e2b743038025008e0dca0b7cda1169601de1008be6808f004c34e804702de295c516869510921df403b8a450bee0af4831819d03fa09f203bc013008e05bc52b8695109249149aa8a5b00ee298433792fd14ba14ac1cc8c290a6a298c64f82cd14aa02c40e98a5e80ef01dc516416f839605bc023801315e62de409181fd062505be0e5804700260a045798077181a181c34682fb035e073460540778ade17cc10087f8809319e45f384f7046a27aa023c0470026012403b4133a3f202d203bc077045a19e43478849248a476c0998377096205ba099d24517ce07dc8ed811f23c227fc9aa8a35110e28ca03bc22d0d1a0bec09986790d1e213c3b28849248a2f9c8ed81f70ec20944258823f0ae2169c03b860b23c220841d44251a48a12c48f089ff146904ce33c868f109249142ff8133035f000c0d741338266476a116c6790d1e2124116825104b219e43478849248a2f9c0fb876104d9096634684d7248a2f9c8ed81f7023e221c8f093551465094633c868f1092491412d837704a108b612c8761045a0e3c136c6790d1e213c3b2864d0ae201dc10f85a7159a1174149422d8ec219e43478849248a1a3417d825b043208bc11640498972011c00986790d1e2124922838f00922f9c8ed837703ee00ec0b740498d1a0bec024825983ee35da024c76104d6012410c822e809315fc1e2886f224a451442f90030092464a116c86f10be08e20d7c527035e09b412c40478cf2004c3478849248a011c11692c123b508b6258822c84db217c1b0404784da004c33c868f10921a742f99151008d09b600986790d1e2124922881704e209b48b94271a3c22a12136c20104b7476c0918a2e84b306bc3308361092e131495542558de6160a023c69d00260b8c33c868f108e1e74424882d0f4e491440b918b22e643c40234251a3b6048c5234047808e1ecc2b7869d0cf20b2c8ed81fb11520bc41ac81030e0a1c043bb870709ba137c7348e4123520abc9a8424fa3c22b42116cad522b233da112c68b05dd08762a18250825b08b424640f381e60eca015c02b02590026220800883cb03a413641e3835a14da036c1b900d907760118d4c835b15d4302418388f2167a06ac51d01a9060634e905882c31a9c2be41518df213ea0a3c0950b1904e634e81ac825b007412d400b8352002a004c1a9001104362318588820b239491a40fb8d42442205fc51b09c102de472856281631bec2c140a78c0606ba050c6a51ed20582044c5191b3101f635d86bf053101de30682f680c704ac7328424808714745c840418596028201dc39510dd004e01d84b3002500ee020801300760b1406880cf0b6e1bcc317862503c6010401d82c50c5e182c06880cf0b6e1bcc1a68043028e335c0864043808600ec06880410026033c2db86f3058a18bc312834b10ae0ed41a680210d160ef4241831f2476097c2bc84ed0b1648d488640438076010400982c5014e01f407d403b8112) (q (ReplayFast.packedGroup 6 0x62c971403d80de09248a092dd261603840aa815b02ba42a408585a502ee44ea004d14700ca09248a0803d0fea1f8c3ef806d100a1854004406d84924b74457403d811a450412482f08017000489e91430016450c89f835b035203dc89a80652282110412480df007a44c47c8829a807b44fc07b80f5228201b412b8fd5048200f4889406d86b6450422082492365002e07b91352282110412480df00161c5c390929f0e7a01b423280f306a6102c3df914680174504220824901be002c235406d8492450422083ae801701948a0844104921f8c3ef92dd00da4204005406d81ee44d407a8fd52282034477482a7055244e48a3806d08064b2c1a9821b0fa61b8c96c406d81ee44d4151913101ea3f540639140800345048a18441000201b489f836b018a41ac07a80f71faa44d415482a30366451c89887e30f7e4c2c063c0ab08560a1489d8241018d03168a1914108820314394873d036503168a1800100da44fc1b580cb018a3f5407c913505520a8c8a391310f7e102c9098f0f0332149488990a90222079c12140c580da44fc06291410882092406f81c30e2e1c84402873d0465070e0378249038501b68a084410492094c3f187e126162b0c392806d226a03dc07c906b1faa070e0e180e080db09248a08ee91dd60a9c15482a32272451c898824520d61044787911303ce01b489d805b04763f5412c810880db0d5c26c84e500da43ca12cc0d101960d8c1ee80350786481c2d58eac847708ec2cb4245a262450407a8fd5228a09148898257850e0a12129c2492282037c232841120d603dc4589134800345048a1844100c241ac07a81b31faa450412480df0386017c3f187df2616002c0008074836709248a080df08d501868a091430882092406f808d094e437c03081b30bc2095c3ef84d908ca102c208825884930f148a080d11dd23bac124914507b20f4c7ea913b01f203d41b1849f226a41ac1e184a70936450c2b081a921be018413c82a705520a8c89c9147226233bc18b825284f34504220808d01be4de412b840b0822136412cd1e3227d094e151825d226109268a0913d079a4512109d13b07ae45120e4c4a302b5070e253815a822f064c8794109833242a2052cfd502b6057441c90a8808715444784025802a0424012860b04f23242012c5b5004a096412987b9014a0c4c0018c91002a010c08440a590e21ebc012825904a6045c0e440438a162df43528d70804b0724379850b16fa1a940128213075646dc0218c9126b6070c129821f0b9a02941948313049216d2052c025042646dc379850b16fa1a941d58c9126b60b02012cc910c0200540848d9300862df4352850b1ae21ab4012831306524d0c05281c8804b094c1658c910c02364c0218025093a171c0e4415f8cbe181c0d68f6f0b260e440af928b13b9057e35b83cf02c6057c14e43cf8d4a4e1c0bc42df9a16072c56b81d3097a3762013c2df16721e642c78775004d0f2e34d8bbc878319bc2cc86b30cd50efe22a92cb08024c9c18143bd825630f21ddc4fd249d0ee65778b6703fa2f821dbc4db23e60eea0cdc02d0336065a1d9ce7d0b5d09261bb82bd04910ea60099154808b1e6c3d180448413082c1048034836f06dc39043278a820c9a1cfc32b07e60c9a0f5c66b03d604642d6439981d201e21cacdc5188e087c5aa438fa5ca18aa06ac37f01a9068628881a0871b11d41c6839f08a10df60ff8b0086f3033c1a24373887a10343fd436fa56e4a7c22585811bfd05be00d816e86c34b44529435d8a4e15a21acd1530b250d560568dbc85c71c3c3ba8d7b226e07dc1714339825636b219ac51916bd0cbe0958b4c863f04ac5e34315840224ca189c5190a3a2efa116c37d045a18fc320881d0b1d0c46295842e860f036c31243058cae468a181c03324310c062fd82030d360cda17dc2b7083d0be629080b084f707fc13d41a18d3a17920c1c18303410bde99c849285e303c43b3414781ee051a177c75b0fe9036610080d885cf025c04d850485cb15341db42e386ea21ba15fc68b02c10ace312830483bf1bec0ef42af8b0e0fe209cc60b0271032637680c905390ab656083ed15550aae2338188852b429c6c142938a3e144c6b4428188fa37aa138c01d015d09b60fd835480e72fa46138be0807b00f4039425b8136032c0c642598a3a1b0a128d23f24a9093e6a98d2107da34e2125d0ab179e06f4190423f863e0d2c18f81b9241108d63078634845b1c2c4768f590ebe122210dc01f0066026c1fc871a83c3078468d85fd174907ee0fd821b1b45088e28e85131b21086e1bc837d1af107ee1bd837d1ac107e60e681cb19f907be56581d31515077e35285d8833b06245e7419b877e0982051c0a31609065e6768223006905be01883a6828b1c6c6568c8c825f3f5489e83cf2281048620a9172811703a40eb40898116065a024cb4107da2d52023d18f228e168c8ca4045a22a06442784015824208fc00a804525fa30d2022c015047e074c14040258a3a022200ac679008a004c34788470f3a21249228015059635dc0fb8025008e05144ff87611696369c0248e93065a04ba0a2c67900261a3c424924513fe05ba023c4b1004b005402280250cf2004c3478849248a12dc4ff92b8808b005401292fd096e3392013c645091d005633c802700261a3c42391c11092) (ReplayFast.packedGroup 6 0x2489d800b0816389a005c00b21be003c253800d007e41ac89e8011025e059c9764011807a44fc1ad92dd006e4502007c04b22821584078803d227e1f8c8f8400b801642a402591410ac203c401e913f088e11a411487e28013003401f906b009645042b0803d227e00240088112801b012c8a08561007a44fc004800f227a003489d801107be3f52006c00f227a00fc835804b22821584000800d1c4d003e1e2803f20d6012c8a0856101e200f489f800106b6017c89d803725ba003a02fc03d227e0d6c02591410ac203c4223840d08ca1f8c96e8036801f1f8c0078e268097450c24f805f009600fc09788e920d5012e8a1849f227a00f489f800b009642a202fc49f227a00f489f800b21520f14025c4a323fe01ac86f403d809601848a0805f2286158422080f1081600f410b405f817a01848a0840b00be44ec03a90f3011e068c032806f00da026c00080dd038244e404282a7226a0a0c138826280cb0f1c21f80651b9501d6037806d013600040dd80dc80df01848a0805f22760f1c21f80f10816450c2b080c680db01848a0805f22760f1c21f80f10816002c854800908a60ff48a1856108ca06443ef90f306de4db486f406ba4063bea030d14100be44ec0048e011faa380c38b803d80be44ec94f92b70b4a00f489e405f80be012a01ec49f2286002c8548009094e00f202fc0012655012e835803f8016042201ed22121bd00e64ee860f0bd500467018ecd06e5003600483c507ba3f548a280ed001e1f8c98580790022387a005c00b097a0032007c40b085601b4232400b801613040074011a51608e2007c00f0269002e005800f261d002e008913b001e135c0b68fd50016003c26b816d1faa0044109400b807e03a400480750e421cf48a0800b0fea450a008c011001e209a008c10b21be003c0b78011227a00e426b816d1faa07948a04039801200047748eeb09861a148de8ead1faa16448a2823907a228c2008c059001e3ba4775878906c60e8c205801121e6209c01780fd021e042c86f80390ae633b201cc1ab06c6002450d83c3210a210c89f843b228620dc2728739254a2b0c0be83f705fe09a493c4011801e016473f400f8966450400784b5096e00e2007c4b72282125489d800f090e00240008a95237a3f5401f8e030e2e1c6495b872d00d60e041c1913d002215fc011849f153e129c8a185332612437a007c001078e0f5489e800f1fa900e624a913b023e002420b841b083241ac9768fd507aa081454e400d896204d2004c155000200247ea800d21be055c40990a8801b45140aa80091faa4504253885f094644f489d9143079212ac2d24009801241ac037815b02aa42ac08b400980de0574854805102b6042c0aa81308003033c004906b01ea00f4004906b01ea3f5407b9135001a450c8a08249007244c40008287048206dc1cc403980be024415182f08003002483580f51faa017c07b9135001a450c0d491410ac2110400086670cba19a406f8ee903e6099c17b831721e644e4047834f0ea900260cc90a90072033c0c98008807300e4879804b032641aa025c00d000200e47f190f3032242a40878818807345040069143088200040678119052e061c89c831d036a44c401c906b01ea03dc7ea913501d615841a7872f011600f60aa80a48073000414b91390232033c0c3831d010a44c40069143036a450422080df007244d407c8fd50ac2017c03088d3007a44f201cc0010232033c0c3831d2262024414b9139010a00348a181b52282037c15b826f00723f542b080c5069e06640eb90a902aa012c4264039a28200348a184410002199c32e86690492037c7748eeb00de017c01c880701ce1024120913f083607ac89d40c5801a450c8a0824905dd00368a0800d227603840628fd51c061c5c94f85a5017903860e480c5817a003489d80f501e641aa006d141001a10fc05ec49f227900360009141017a127c251913d21be03840068fd520424804062400d81c244f4000824901be033c07c9135034a003415482a3228e44c43728317069103860aa885f02aa00047ea81592152043c0bb40c5906e0a5c87940bda272092406f81a7017a3f5407c9135054e127c251913d21be00340aa885e817b4504005c49f001644f2036c43d227d002605e90f280030004004913d00da41ac06280e1227603ce07c862f00ca450421f841b022244e412480df01e641b42af80c7818e1192088c0f9226a0234124914101be0a9c0d3833e81e7450420d824909b2064c87984fd044e44fa070c0c500da41ac8a08001009e0f84070840b082244fc1b283bb074643cc24a81912151038606280f9226a01b48359141001244f421f824901be038488987c71e1d038606280010492034406780cb1dd23bac1f0804f0942128c24c8ff506ce14fc3358591004621a41d2813f0962060c25a855d030a073a062c009227a031400040c78fc64b742d240c59faa002c8a0406da2820004004913d01ea3f54005c4a303ca437a004c49f000345048a185612286000489e800b20d60234032914104920bc40049141088209240368fd501f244d415382a3227244c40d987e30fc24b7439280c523fe44fa062d141018a3c3c88981e704d20c6c08b40c58816106c3df8365227501b60d491410882092406f80d1007a1f8c40484650816104420d913f2276)))) (q (q (ReplayFast.packedGroup 6 0xee25c8033003e17fc37d82350b2a21bc2ba804f06ba0e8a019c5450a8e00cc01d85ff0df64d646148761003e12e42588bd6807715142a485ff0df60c32019c01f195a17fc33786fb0032032c25c80830066000c0bc85670d9900ce00f84bb0a8e482c2138101002a286451589b10066288a00fc5290dea456c29485ff0cde1bec01d8761003e077c36683050cc2197c331815f0782054c03e401fa2b600ec3b086fb0a52000c03e85ff007a01e422980af003e00ac991403d8df6456c2ff802b07f500ee8ad85290bfe1bec028803d07f6005c20f803b065500f62ff86fb007901468ad85ff0cde1bec0ef83fb007b4a2c31a403b8516057c1b440338c1a19ec2fa81a110f64952015c5210101007612891de802f017c01585250c0200cc01e818d00b21bec379802b0066007c00e86f7002a2f2402f86bf002e009405a83ef13360b24333803b01fe1c2491283b905b500f60548dbc80771804614803d0b3100ce015805900da030a017cb0116420ccc5ba40178a4a00ac00b802f00a236f2017c02b0c0201b4188402b8a4a016437d86f304e600ac1cd838900be1afc23b802f0a821ae403680a100dd00ae02c86fb004a0dd402f86f30dee1afc03983ad005600cc00e801f0726015403080b504c60fbc4cd832304c20cb400a812d007500ce04280330cca15ec036806f80be016429286f30c0206342808f1700dd00ce015808500660e9c03682d300be016437986bf0c02149426d818d01ee0344317823f0c4a07b45d8408580be016435f802f005601cc1d685250df61bcc13986f7006a08441c2809f04c2021204fc0590d7e017c3798263047d00be017828c8057017c02c86fb0a4a1bcc13986bf07220e2c1ce8541013e00ac14781e2813f01641ce838b00be1afc9b280b700da017c3008525013e0632036c0590df61bcc35f806c813f01643798e7880e7016437d805f0a4a1bcc35f860100e64ad4027843500db02d4292827300d901ce02c86f709d601cc00f839d0726015405280ab05ea027a055c47d00be016435f86b90c021a2c6b384fd09b5029617a809f093e098204fd085025a4632039c60100be016437b86f30df6149413986b90d4a01cc33382d30a820fcc17a819b045e08e404b40738a4a016437d86f304e6180402f86bf09d611f435c806d1c56061405092d30c4a01bc057843480df18044e883b680db154c1ff83ef0a822f3a01dc0ff00e62f240378bd100750166292840500b2017c3528525041e0eac0368e2f00b60834107866f08fa1a947ef406d8a4a1a9402c805f0c02083c1d5925b07fa0fbc456806c807b005479c809705ea0b7c04d821f007901b610783f3050a0e7c34c935900d719bc214405980b201ac036409b802a304c0e98c4e812f0054045c03b1641003e007800080db149402c906525a61d84300935880d7061404b81e280b3017c02c801507720196342861a80b301b4292806b00ca02d41ff83ef00be022c6de8275135a0c9c02c809e80db017c3008065013602d4045806d01ee13e2036c60100d6019429286a5016a0ffc1f7806d10ae1b3204dc0650aa602d2045c6010a4a096a042c2f5025a00541dc912480fb180421a818d00f303dc861407586fa315a037cd0f1a0a2584613406d8d8a1954904406b80ca01ac27e80b480d7017c032826303ea07cc05a88ad00d61804352862b0dca1b8419086c50cd501ae02f80650c020ffc05a826303ea18cc1fe863526b22ec40fa81f3003a149435285530a2e03dc06083251b79019630084db00be1494300928d0319017e30085250d4a0ca4275805f02fe0194366800700d60a8414c80ab061e18c2035c05f0c02149419486a500ca1b341d584eb00d60a1c26d406b800e1954194821d0c020a7420780ab0a0618c2032c05f0a4a1bcc37d827300c20ca40bf80ab1bfa037202fc4eb0652180429286a509fa0ff4032805f00d61b3202fc3290caa001c86c92090a2e02ac02f406b87fa13ac04d806b0aa6143a035c06507fe13ac27e809b0a4a0ca4300806b243600d42d6835480d70ca4150807d015a097c01a406589d60ffc1fe84fd01360ca4300802f00360b5408690d92412145c28780ab0542019437982b080cb149435283ab2111018630084da80bf0ca4300829d054236f412f85ac809b087c000404b8a524e6201fcc35168a00fc5df80250c06012c6ca804d1b263674100856505d501360258d95186a2d146cb85c7040211346cc404b80be07dc02682470095017e01f8bbf0c0630d48a4909b04620ad4000404d99be365c5a2804b186a19fc84d804d05962f9c3cb87910eca1e741768e93065a3674471860b09aa34946cc85cd0585013661a8f3921360bcc000404b802a366a01fc03f168a012c61a80250279012e34e8d98808f143c4ee403f8bee366201dc1d316bd00de00580370bd615dc3b0822f099e08e201bc86f072e12fc132801500762d345b883871cee2d7c5a0851b0bea1a7417184c11481002e00583e110dd002e0059265025200dc07c89dd0de63c5a01bc04d006d002e005804d007e161c0f8862f01f20b1a01fc04d019600de26092a680230b7c314800c801f48cc023400b87c2002a006cc6f22fd002e2609265099e00c4094804d097e1bb495380d11c62181c11584030dda0054004c2df000204945a0821f185d0006000803f20d6) (q (ReplayFast.packedGroup 6 0x28e0028ff881273e5c0b9804e80d711f403540918d021a8c33688f10c3a0894950407d80fa07340e58cea80fb038c54040798d02313203bc5ff2725018e3459306809f2b6c03e8ad30be6018c560869f0a261c243f8804f01222aaa027c0a10df6018c560869f15b601f456985f30a261c243f886af0f36013c03b8079212e1a9c1948067157101de2588164809f2b6c0318ac10d3e294c2fb8077155639ec02786af0f0a01f45298ad306c20aec93680a280ef01dc03e8ad280ef2b6c52985f700c62b0434f856f0406144c034889910562ae408f807680c7018c56f91990141018e031807d803e0282031c06300fa005c555869b15a617e428f87090fe2024606a80ab1571018e16682fd01522ae4050813500c6007c56d85f315a5023e27980b4811b2f340194005802a02340028889018612ec0e6895e800b023400284b70181001604688fd000a236c070874e811b0234002808f03a6239a047c08d000a030c0e584d31101023604681d30396230c059887e811b07f415e808f011a024413b87830ea2074c0e585af0126245c44184c91219024e165808d01220af40fe8142800b030c25a80d1000a17b4047808d0b5e024c3a7846f12210306047808d0b5e254a059c4d30185024e04780930195001606080c3011e023407380b30de2031c06f8923065203144a985af0256001206fc1d3018f030c05986f12332039c06080df011e02340248329018e1e643a885af007e03ac1858845033d031e8cc91db13fe03ac01f40b3818e030c4bd81d314021be405940e781861bdc06380e912f602cc0e98a008167030406389470652030c33680df0a42039c1b680b30a3e26ca074d199122e074c47e40c5a58a146405940c1818e030c06080e9018a131c50040c5818a03ae8cc8123099a226a074c0c1011e0234075919901d200fa075c0c7011e023407489d68183031c0e984d90186023c04680c10ef61eb43a885af039a254c266888881d30ecc3bd40e78a424e62068c4bb0185031e0478091018e034449f896f06121ea491281d313ea007c504933b11a1034606880c70d36030c047808d0ef603a449b85f3094a039a074c0c701a21dec491801f03a60122068c0c70186023c049808d01221eac3d687690ea21ecc2f784210b5e0344073c4b512550346061808f011a16bc06889631382074c26389ec81a3023c0488607229207dc8d040c781a2031c19480c301be039c4e3852103a627d2073c3290d36030c33681d301d217d407340e985f2268a073c0c301be023c04689c70a42148c252803e81a3031c194869b0186023c046896f129e17d437b8603258a12944a940c78652030c06f85251ae1030e4bb80c303a627ea061c01f141a039c4f285210186274c3388a2101a21ecc47a883501621e8c06340c381ce27948cc8a290d36030a073c977011e023407388030ea6072c45284c90b5e274a073c08f012638e425889d281c348941bb88b481bf264446e40d18f6620d43c285f311aa0234048827a819738e44018753011a16ba063c77b12850316771877a8187023c04685af094a1d2c980877b1286005c4d785f5144103064ab897b2332257a03cc4f100f102f62748cca815f12d4055c015096e02a625880a0814b0054050404d91ae013448f400985ea0022050c1f903dd027e0ea803e81131bcc4ee408583d2079c155921a804f17e41bf802681070dec4154081835a0c0a03cc08100f20122040c4bb00fb005453b407983a629a203ad1df01f61abc15b81f70f4643b414c40738d3e0cda019c0330c7501c6087902680df19bc157406d831e046a030c2e705c9017e35385730cde181c10c803d03360afa025c015166500766628c1d00be14bc0ee83330096349c00e8ba50282147403081e117a22cb2030d15b0571017e0ee801d174a2f2c596404b998a12c415c401d998a007400a8d4a803b012c168805f18fe0ca435389c70a161bdc0ee8c1d066619f430181410039012e02f8c7f0652180c353804b0571017e02f8cc50396130c54b405f85fe073a02cc27f0c6901467478c4e8093012425f805880930164103805100be3294024876080bf31f403084c300be2c2453880510bfe081c63e80710c4601247e8405f80de07dc036805e80df17fc028406d80a231f48a48ca500c31734584405f840e00fc095805f1952014463e806100da130c5388b090c4601c47d0406d80a2181c87b8b8880c3081c09a805f098632a202fc207004a417401f405180a2328a02cc015195101465848015195212fc63e85d316122fe46b68ca68093009401f81f7097e130c63e8a7103b2049c8a7837518522c245388071194a1734538803f024e04d47d0403b80ea2e12019c017026500ae294836c803f007c37d802a803f12ec01d84b9003e17fc37d801500a2093c0198c290b2602242ba838e8067007c00a86fb0066014425e85690a4e059428584b900760dd45ae806100b2358411b81f70ec208bc02f804880c336b411b81f70ec208bc5b8805f85fa08e202cc8ab07da17d44768d9080a3007c37d85ff0c56017c25e8033002a15a42938165026a182c28584b9115600ec02c8d2100a2354a02fc5ff21460a441df4059a1a243341ec8f9c80a317d40b28135003e17fc02882dd0f2e1da42f3856b13520bf485a40518bea191c963404f855a2b6a01ed0bb0b29) (ReplayFast.packedGroup 6 0x34842fa81410a3e1c243f880d5015634b200dc0170023073c00f80bc801f1a7c62f400d8662000c03a400b802a002c00482190c0e0bd400682df045e0134008834706f21bcc34480c5001e014c332848108fe08242ca400f8c0e0864004800b001a004417a8015045e0b7c02683470d120de406281b90aaa2fdc05786a3001e19bc65083c3038e120408e84c10269004617a822f0002005416f804d00064ebc314801122fe006c2d0918104d21164287829922ce07dc11e80c0801f0bd410c86070cd219743338eed05ae165492c810f022a021c9b99075058a01ea006c2f5002a002c00482190c0e19bc2b98c290ec223c43459163007a0d1c31492ad22fe3c440108209032e04640879101032242c2005c0090432181c337800b001e003406980db0382154c9c8807f0082005431482f5255e00048bf801b0ae600f40cb401b860e0b7c2d09180801b003c005801f001a15cc8b1855d0d4a01aa006c041001a3dbc2ba800f0012086400a8347006e08bc17a908500210036020801f0019003e00180090432007c30380770ab6155400a82b5255e0d1437386eb05be0134287800d0531002e001800a801b005404f400b8c0e199c2ca800900160974007801b001a032200dc00900161bcc00780290c0e11243339259003602bc2ad805d0a1e3a8a014c607089206fc044400d8cce1bcc050803905ea003200dc6f300f2071c00a82f5021e024a007c009043200a416b400d8cce181c0e3810f022a0d62005c00b09860bd400584c30012086400a8347093e098411780108017002c00f80a4801719740e840098432007c3378329008e003400580090cba199c16a925905e6071c1c6896909ad002610c83290cde011c004800d00be4364159845b1786002422d845704320ca43378047001a017c117800b05fa003c00cc01505bd002e023800b0cde0864194800d003215cc11740198c0e165402f8f38801b026400c802d016d002e00480470016130c24f817100c6005416f800f042a0c1c78b845b01b9002e26180090016128c25b82f5065208e42118173041601c473f900e8017130c00f8096801308649578015016a011c19482190c0e00243b080371ede166c33286670cb215d401880b30016006c02884af0176092c261816905be08e4017800c80a30e3c1e186bd01b637f40ce400b8aea1964332801f001612bc1c786f7011900c619482a120ea0154257800b81760412004c047002a022c072805f041607dc05a8219003e181c0308059050e1af437b82f5000201440188209011e0e54286800b0b2210e4004400b802a0bd45e4925901020ba40058423160201944c5408185ea000400a82df20ea48cc00780c11e2e041c211403185ea181c018912908fe140481380a90edd0186072820b008e0ca410c86070cde08fc05b86690cba199c16a9129010249640e3885b24ee12bc03080bb26da0c8a045c20b0652086400f866f04fe08fc334865d0cce496406180b706c612bc05d8323101e42ac261808a816f08fc333865d016e0582061c3290af2017c05bd361016d03065808b211ae62dd2054c0311f560622030d05f00c1023e0c285dc808f023c00a86070de60ca400f814b0aaa02a4221906d11ca011a054c2b50dce15540a58219255e23c416f804d0111023e33782550de6023c054866f04aa1bcc333865901824bd427a864e81831964194866721ce0ec41a180898a1e0222054c4e705020c647ab409f9e72023617a808b80ae000203dc3f1012501be00b8033016a4b54344853a80af015c0454065968217d45b8405785be014410f81d3182500163dc8e55089e0ccc16587af0f361c4c1a88be7243e03bc0d4800480831bdc032403f8152004e009801519cd004e00981c5007d004e58a8c070976339c00f8ce10026036467140138082339c009801f02750106009868302a1004e00991b719c2301c00a82cb19ce364c67286010c06333c5c780410406135409b8dc280273394674869b004a015c633824719ce004c8388ea50be607dc037405799d21a6c012807b171e17dc02b907119cd01ee674808d013e33842b7805700f6030202bc057162903061d48ce6813f255402f408d92aa17cc02f8ce080f7080458a406f8ec2338202bcce90d36009402b8b8f0bee04f46034057897e32fc4aa805f19c2174c012831480831a745ca8057004a027c5258709244a43c40208ab280af0b2c00a8ce7199e2e3c0208ce10406370c25f813680a7156c066898680830304379805306ea005434482b50c22015c5a680411601015e00a86890de60ad4308807b236e0b7c000801f00a60dd406180c1004a08e410f81f7187a0ef48a74053818617fc337859b0b2625f433286590892015c02986f3019e261c5fb8015056a184404940538bfe166c4be85931c62161c029866f0cca196402b8449018e06240c3808d002e01ba063c2b50edd031622480dc81871bcc2ff86890016030c0b1863481871a8c337859b0b26199494940a18bfe1b9c0b8808910be4ac203dc5ff088a46dc117406f803e1bcc337868908fa3dd42738f57236e06e414b80dd068a196c0c2822f00de005434486f30d460ad430880a100f6022c11c85bd22d60022060c01f002a12dc25a80a08013005400440b38c1e058c2cd405780ae1a8c27f40a983a600fa02ed21d16ba0b5a002c00500b9))) (q (ReplayFast.packedGroup 6 0x9400f8015004e00b401485fb0186018a014c01f002a00040178061004600a4037402f8596000c34d80050e12018c0479225247900b600f8015000202bc02380690602014a013c025003e00540008003015e025c016802f018201a4029803b06fe1a6c0138647105500be00182cb006200140308051004600ba018c00300c6023c009802f8406009a016c07900b200bc17540258136000405782cb004a02d4047802306661dc405e4025800202e401680030d360094887402d80c6074c03240258bee01ba011c12b00a10076095804a803716c403c401980aa01f4002805e802f000c64940118a42006a005c0410015000e00184b10021000e00c8011006e005c0ff80030a3a019a001c0990146004430480030059005e00e80990146005c28e804b011a06543e4401d8022028c8cc851d00a1006628e803c802300440438081004a01bc23b8873023e00743568017068202a4110801907ca269c770882e802302040438017002a009405480b7096600442e9861900dd0076000851900a900060b5801d04620bd400e802300ae000200ec01d0c3a18ba00ec031097e00c4037833d236e4b3430e88f100862ebc656857b04c6083c00e846d1ce500c630e86f3059e46dc00882b7067a1bac196802300361a7c6c985f10c06024401c801d011200542b780830069008e24880228053080c2f98c051d8e0dd43cb80d707d2027417d827c804712c425d801f002a00a40118077040612ec8cc807b00de17cc039801a8047466425d81af016200a400f801500de17cc00d8bf3065a008c026817b192600c4091807b0992013a014c4bb2332006c03783ed097601bc00f80150972398441080110052006430585c5024100a603780110afe46644108e610962006c30580190b8a00a424880a1086e00be10180768053004473080190b8a466400d84b10d12151c5f9857f0c06000c003802900da051405083a103b5001e05583290c06001c0198299056e00bc011832d00de00240598070806700bc01181f700de00240194035a3be01d2019c015017602fc01f402f805e0ca4004821d002e42241818085006600d4056805b086100be0378009002a15bc2f98329002e006c34f8023004a001c196860306be0a7c15b803f08e200bc164809523be475c02e867d00d500be1948603028e112411f40078126180c19486a7005e0a0c0118317000e10d435e806f0012005400b8087049a04e43154093801202cc01782b700de008c19680718d3a020405d80150e12477c3f880d50156004a017c06f049a008c00480150be615bc0178017010e01c2017c06f001200542b785f3049a008c040807100dd008e1a68603065200b400d86a7014e1bec011801f018a036c0de81b903820bd406380a5005e0fd441382a50125029625c80a4818f180c194802d0df6008c38d40c58696007c1948343018a087428740c58d12466a038c7d7030101be038806f0187072c25e804e80df01bc0e98070806f007c00ac015006d015e00a80568127005404940c1802a0ef205ec015065d013e00a804e8177005488d403b802a00ea05cc015144902de00a8334816b005418f40b3802a0a52058c015052502a600a841c814b005413640a3802a088a050c01503f5027e00a833a8133005416c4097802a0532047c015080d023600a9060811700545e44089802a02e2043c01513c1020600a8d5a80ff0054639407d802a33f203dc0151ac101e600a8c2e80ef00545dc4075802a3362038c0151a1d01be00a8ddc80d700546094069802a30f2033c015178d019600a8bd880c700545cc4061802a2fb202fc015189d017600a8d1280b300546c34055802a3782029c01518c1014600a8db0809b0054645404b802a3252023c0151709011600a8b0c807b00545a64039802a343c00a8c5d007236b419c89ff0f321dd40e98ddd2332425c00d4039802a12c49da4037806e013c0e58d04806f12f49df403182561ef2017d189230a13948814007800e01ba016c00703bd00ae00380b08053001c1b84021800e06c2002c69b0009006e00d801f0042005401484d31b8100a600d8021002a00a42698b54805300ac10080290042005400d84c909a2088c6c8822d002100a600a802b005a00a2010c0150042006c25d804e805b007c00d4021804212c400d4021805600840e58cf28043053c010402b8976006e015807c800b006c002402b898600ac00a8cf28057074c00a8db8805337042f98dc88047001c0154021a5fa30ca003c3b5000e19b417a866f041e3b0c00ec0150771001638686af10d6001200dc6af0f361c34435879f0cf615b443b87b923b63b941e581030c2a184c0ab80a28023010400a801b1a72050405e801f003a00445d585fb0406144c03488991a5a048c264804e8023006c69c80bd00220ca435380a71a5a11c400f801d0282354c2f981488037006c5d581410042007c6a18c230596008c00b8d210bfa07340278425096e34b2011cc230042007c6a1851900362eac0a080231a4217f43ca82cb175617040254023990a308c1658021003e350c28c801b1756008c6aa92571aa5008e2928021236e0b02010c01b17561a940a0801d00d234b423b85231aea146428f8d431a421bec00b832b00cd006e010801b1a42147c64281411aa6002c2fa80230d5e35540228cca8043354c004801d0036) (q (ReplayFast.packedGroup 3 0x2bc0018001000e0024031800500fe023c00b400984d60092001c02503a60004002809f0c06000c0038009002e003401140098002027c0018007003a0124384801f244a005417082010089001e00380150be601ba003c00b00490016004801500de17cc0458003000a001c0578019002a01bc2f981d30006004c04790ea800f00440154005800e05d4004801500de17cc045800306521a9c05780050036008400c86af004e14c43cd90c9001d006e2b785f30d5e1c24013879b21920a2400d4007815e000c004801500de17cc003832906420b2404586af0f360b74002c0030182023c0028022804f443c0294025815e) (ReplayFast.packedGroup 0 0x82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40989 : (runProg 6 (evenMask 217) (s40989,get4 s40989 0) p40989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h91 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z6843 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R u26 Z879 26),Z4671,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1919,(R Z5429 u91 91),Z1919,Z1919⟩,⟨(R u126 (R u120 Z2812 120) 126),Z5984,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z189,Z3983,(R Z7017 u104 104),Z189⟩,⟨Z1104,(R Z4830 u96 96),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5527,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3045 121),Z6180,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4321 u91 91),(R Z7353 u28 28),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5100 u84 84) u91 91),Z1461,Z1461⟩,⟨Z2342,(R Z5638 u96 96),Z2342,Z2342⟩,⟨Z3321,Z6460,Z3321,Z3321⟩⟩,⟨⟨Z638,Z4474,(R Z7740 u28 28),Z638⟩,⟨Z1734,(R Z5216 u91 91),Z1734,Z1734⟩,⟨Z2572,Z5746,Z2572,Z2572⟩,⟨Z3531,Z6718,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,Z6866,(R u65 Z24 65)⟩,⟨Z935,(R Z4715 u117 117),Z935,Z935⟩,⟨Z1946,(R (R Z5450 u91 91) u117 117),Z1946,Z1946⟩,⟨(R u120 Z2859 120),Z6030,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4036 u117 117),(R Z7085 u28 28),(R u14 Z265 14)⟩,⟨Z1128,Z4849,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5565,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6244,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4368 u91 91),(R Z7522 u28 28),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1496,(R (R Z5125 u84 84) u96 96),Z1496,Z1496⟩,⟨(R u126 Z2377 126),Z5661,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z6538 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4524,(R Z7798 u104 104),Z705⟩,⟨Z1759,Z5250,Z1759,Z1759⟩,⟨Z2620,(R Z5775 u117 117),Z2620,Z2620⟩,⟨Z3575,(R Z6746 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z6893,(R u1 Z41 1)⟩,⟨Z982,(R Z4766 u84 84),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5481 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6080,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4162 u84 84),Z7145,(R u7 Z310 7)⟩,⟨(R Z1205 u56 56),Z4881,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5590 u96 96),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3204 126),Z6360,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,(R Z4408 u117 117),(R (R Z7592 u28 28) u104 104),Z499⟩,⟨Z1579,(R Z5146 u84 84),Z1579,Z1579⟩,⟨(R u107 Z2428 107),(R Z5689 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3430,(R Z6596 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4567,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),Z5271,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z5826,Z2665,Z2665⟩,⟨Z3620,(R Z6777 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z6927 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u87 87),(R Z4807 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2041,(R Z5508 u91 91),Z2041,Z2041⟩,⟨(R u121 Z2959 121),Z6126,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,(R Z7248 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5058 u84 84) u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2304,(R Z5611 u96 96),Z2304,Z2304⟩,⟨Z3254,(R Z6396 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z575,(R Z4446 u96 96),(R Z7673 u104 104),Z575⟩,⟨(R u1 Z1678 1),(R Z5177 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u16 Z2463 16),Z5715,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3495,(R Z6654 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z828 1),(R Z4635 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1859 108),Z5301,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2732,Z5852,Z2732,Z2732⟩,⟨Z3690,Z6815,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z6850,(R u1 Z12 1)⟩,⟨Z897,(R Z4679 u117 117),Z897,Z897⟩,⟨(R Z1923 u117 117),(R (R Z5435 u91 91) u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),Z5996,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3999 u96 96),(R (R Z7029 u104 104) u116 116),(R Z193 u84 84)⟩,⟨Z1110,(R (R Z4834 u96 96) u117 117),Z1110,Z1110⟩,⟨Z2145,Z5535,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4328 u91 91),Z7367,(R u1 Z405 1)⟩,⟨(R Z1471 u30 30),(R Z5108 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,(R (R Z5643 u96 96) u117 117),Z2347,Z2347⟩,⟨Z3326,(R Z6476 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z647 u78 78),Z4494,(R Z7745 u28 28),(R Z647 u78 78)⟩,⟨Z1743,Z5228,Z1743,Z1743⟩,⟨(R Z2581 u58 58),Z5761,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3546,Z6724,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z6871,(R u65 Z28 65)⟩,⟨Z942,Z4731,Z942,Z942⟩,⟨Z1955,(R Z5457 u91 91),Z1955,Z1955⟩,⟨(R u120 Z2913 120),Z6038,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z286,Z4046,(R Z7097 u28 28),Z286⟩,⟨(R u7 Z1139 7),(R Z4855 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),Z5570,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),(R Z6256 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4380,Z7543,(R u26 (R u14 Z457 14) 26)⟩,⟨(R u126 Z1535 126),(R Z5130 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z5667,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z6548 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4535,(R (R Z7810 u104 104) u116 116),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1763,(R Z5254 u117 117),Z1763,Z1763⟩,⟨Z2637,Z5781,Z2637,Z2637⟩,⟨Z3593,Z6755,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z6898,(R u65 Z62 65)⟩,⟨(R Z992 u28 28),Z4772,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5487 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6092,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4168 u84 84),(R Z7156 u116 116),(R u7 Z317 7)⟩,⟨Z1235,(R Z4885 u117 117),Z1235,Z1235⟩,⟨(R u108 Z2281 108),(R (R Z5594 u96 96) u117 117),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3208 126),Z6368,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4420,Z7605,(R Z519 u43 43)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5152 u84 84),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u107 Z2434 107),(R Z5694 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3449,(R Z6610 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4572,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1821,Z5276,Z1821,Z1821⟩,⟨Z2674,(R Z5833 u117 117),Z2674,Z2674⟩,⟨Z3645,(R Z6796 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,Z6956,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z4813 u96 96),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z2054 u56 56),(R Z5513 u96 96),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),Z6134,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4231,Z7265,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1359,(R Z5066 u84 84),Z1359,Z1359⟩,⟨Z2316,(R Z5616 u96 96),Z2316,Z2316⟩,⟨Z3259,(R Z6410 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u108 Z582 108),(R Z4451 u96 96),(R (R Z7695 u28 28) u116 116),(R u108 Z582 108)⟩,⟨(R u65 Z1695 65),(R Z5182 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5730,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3505,Z6672,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),Z4646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5308 u117 117),Z1876,Z1876⟩,⟨Z2741,(R Z5859 u117 117),Z2741,Z2741⟩,⟨Z3703,Z6820,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z6855,(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z4692,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R (R (R Z5439 u91 91) u96 96) u117 117),Z1928,Z1928⟩,⟨Z2839,Z6008,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4008,Z7050,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z4839,Z1118,Z1118⟩,⟨(R (R Z2162 u44 44) u58 58),Z5545,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6208,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4339 u91 91),Z7385,(R u65 Z422 65)⟩,⟨Z1476,(R (R Z5115 u84 84) u96 96),Z1476,Z1476⟩,⟨(R u62 Z2356 62),(R (R Z5649 u96 96) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z6500,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4499 u117 117),(R (R Z7754 u28 28) u104 104),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1750,(R Z5240 u96 96),Z1750,Z1750⟩,⟨Z2596,Z5766,Z2596,Z2596⟩,⟨Z3563,(R Z6729 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z6884,(R u65 Z32 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z4756 u84 84),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R Z1972 u104 104),(R Z5463 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6052,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4136 u84 84),(R Z7128 u28 28),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),Z4861,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5576,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3195 126),Z6272,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4393,(R Z7568 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1557,(R (R Z5134 u84 84) u117 117),Z1557,Z1557⟩,⟨Z2404,Z5680,Z2404,Z2404⟩,⟨Z3386,(R Z6560 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4548,(R (R Z7825 u104 104) u116 116),(R u7 Z722 7)⟩,⟨Z1788,Z5261,Z1788,Z1788⟩,⟨Z2657,Z5788,Z2657,Z2657⟩,⟨Z3609,Z6761,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z6918,(R u65 Z66 65)⟩,⟨Z1032,(R Z4780 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5493 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6100,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4175 u84 84) u117 117),(R Z7161 u116 116),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z4890 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2286 108),(R Z5601 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3228,Z6376,Z3228,Z3228⟩⟩,⟨⟨(R u107 Z532 107),(R Z4428 u96 96),Z7622,(R u107 Z532 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5165 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),Z5700,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3456,Z6628,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4582,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1828,Z5290,Z1828,Z1828⟩,⟨Z2681,(R Z5839 u117 117),Z2681,Z2681⟩,⟨Z3663,(R Z6804 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z161,Z3886,Z6976,Z161⟩,⟨Z1080,Z4819,Z1080,Z1080⟩,⟨(R u57 Z2089 57),(R (R Z5517 u96 96) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6144,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4239 u117 117),Z7308,(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1365 u28 28),(R (R Z5088 u84 84) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2321,(R (R Z5628 u96 96) u117 117),Z2321,Z2321⟩,⟨(R u126 Z3291 126),Z6428,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4456 u96 96) u117 117),(R Z7713 u104 104),(R u108 Z592 108)⟩,⟨(R u65 Z1703 65),(R (R Z5188 u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z5734 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z6688 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),Z4655,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5419 u91 91),Z1888,Z1888⟩,⟨Z2772,(R Z5871 u117 117),Z2772,Z2772⟩,⟨Z3710,(R Z6824 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z6861 u116 116),(R u65 Z20 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨Z1936,(R Z5444 u91 91),Z1936,Z1936⟩,⟨(R Z2849 u56 56),Z6020,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R Z7058 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,Z4844,Z1124,Z1124⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5559,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3124,(R Z6228 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),(R Z4351 u91 91),(R Z7502 u28 28),(R u65 Z430 65)⟩,⟨Z1485,(R (R Z5120 u84 84) u96 96),Z1485,Z1485⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5656,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3352,(R Z6528 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4512,Z7776,(R u16 (R u14 Z663 14) 16)⟩,⟨Z1755,(R Z5245 u96 96),Z1755,Z1755⟩,⟨Z2611,(R Z5770 u117 117),Z2611,Z2611⟩,⟨Z3569,Z6740,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z6889,(R u1 Z36 1)⟩,⟨Z974,(R Z4761 u84 84),Z974,Z974⟩,⟨(R Z1976 u104 104),(R Z5468 u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),Z6068,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4144 u84 84),(R Z7134 u28 28),(R u7 Z302 7)⟩,⟨Z1184,Z4866,Z1184,Z1184⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5583 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3200 126),Z6292,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4400,(R Z7588 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1566,(R Z5141 u84 84),Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z5685,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,Z6576,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4562,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1796 107),Z5266,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2661 u116 116),Z5821,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3614,Z6770,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z6923,(R u65 Z70 65)⟩,⟨Z1046,(R Z4801 u91 91),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z5498 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6115,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4188 u84 84),(R Z7172 u116 116),(R u71 Z329 71)⟩,⟨(R u26 Z1296 26),Z4897,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2295,(R Z5606 u96 96),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z6384 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z548,(R Z4440 u96 96),Z7661,Z548⟩,⟨(R u1 Z1668 1),(R Z5172 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2444 107),Z5710,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,Z6644,Z3472,Z3472⟩⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨(R Z2691 u56 56),Z5845,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3675,Z6810,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z166,Z3951,(R Z6992 u28 28),Z166⟩,⟨(R Z1098 u30 30),Z4825,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z5522,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6158,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u91 91),Z7335,(R u71 Z366 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5095 u84 84) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2330,(R Z5633 u96 96),Z2330,Z2330⟩,⟨(R u126 Z3302 126),Z6448,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4464 u96 96),(R Z7735 u28 28),(R u14 Z606 14)⟩,⟨Z1723,(R (R Z5209 u91 91) u96 96),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z5741,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z6713,Z3525,Z3525⟩⟩,⟨⟨(R u26 Z866 26),Z4666,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1897,(R Z5424 u91 91),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z5964,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3733,Z6832,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R (R Z6846 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),Z4672,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1920 u117 117),(R (R Z5431 u91 91) u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5988,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3991 u91 91),(R Z7020 u116 116),(R Z190 u84 84)⟩,⟨Z1105,(R Z4831 u96 96),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z5528 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6184,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4322 u91 91),(R Z7354 u28 28),(R u1 Z396 1)⟩,⟨Z1464,(R (R Z5101 u84 84) u91 91),Z1464,Z1464⟩,⟨Z2344,(R (R Z5639 u96 96) u117 117),Z2344,Z2344⟩,⟨Z3322,Z6464,Z3322,Z3322⟩⟩,⟨⟨Z641,Z4476,(R Z7741 u28 28),Z641⟩,⟨Z1738,(R (R Z5218 u91 91) u117 117),Z1738,Z1738⟩,⟨Z2573,(R Z5748 u117 117),Z2573,Z2573⟩,⟨Z3533,Z6719,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3793,(R Z6867 u116 116),(R u65 Z25 65)⟩,⟨Z938,(R Z4716 u117 117),Z938,Z938⟩,⟨Z1948,(R Z5452 u91 91),Z1948,Z1948⟩,⟨Z2868,Z6031,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z267 14),Z4042,Z7086,(R u14 Z267 14)⟩,⟨(R u7 Z1132 7),Z4852,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5566,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6248,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4371 u96 96),(R Z7525 u28 28),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1497,(R (R Z5126 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u126 Z2380 126),Z5664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z6542 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4527,Z7800,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1760,Z5251,Z1760,Z1760⟩,⟨Z2623,Z5777,Z2623,Z2623⟩,⟨Z3579,Z6751,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,Z6894,(R u1 Z42 1)⟩,⟨Z983,(R Z4767 u84 84),Z983,Z983⟩,⟨(R u7 Z1987 7),(R Z5482 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z6082 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4163 u84 84),Z7149,(R u7 Z312 7)⟩,⟨(R Z1207 u56 56),Z4882,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5591 u96 96),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6362 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,Z4415,(R Z7594 u28 28),Z514⟩,⟨Z1595,(R Z5149 u84 84),Z1595,Z1595⟩,⟨Z2430,Z5691,Z2430,Z2430⟩,⟨Z3443,Z6600,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u80 80),Z4568,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1814,Z5272,Z1814,Z1814⟩,⟨Z2668,Z5827,Z2668,Z2668⟩,⟨Z3633,Z6793,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,Z6947,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4808 u91 91),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2048,(R Z5509 u96 96),Z2048,Z2048⟩,⟨(R u121 Z2960 121),(R Z6130 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4215,(R Z7251 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1352,(R Z5061 u84 84),Z1352,Z1352⟩,⟨Z2308,(R Z5612 u96 96),Z2308,Z2308⟩,⟨Z3255,Z6400,Z3255,Z3255⟩⟩,⟨⟨(R u108 Z576 108),(R Z4447 u96 96),Z7675,(R u108 Z576 108)⟩,⟨(R u65 Z1689 65),(R Z5178 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2469 16),Z5716,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3498,(R Z6656 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R Z4636 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5302,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2735,Z5855,Z2735,Z2735⟩,⟨Z3691,(R Z6816 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z6851 u104 104),(R u1 Z13 1)⟩,⟨Z909,(R Z4680 u117 117),Z909,Z909⟩,⟨Z1924,(R (R Z5436 u91 91) u96 96),Z1924,Z1924⟩,⟨Z2825,Z5998,Z2825,Z2825⟩⟩,⟨⟨Z194,Z4002,Z7037,Z194⟩,⟨Z1113,(R Z4836 u96 96),Z1113,Z1113⟩,⟨(R (R Z2157 u44 44) u58 58),Z5540,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4330 u91 91),(R Z7375 u116 116),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R (R Z5111 u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,(R Z5645 u96 96),Z2348,Z2348⟩,⟨Z3327,Z6484,Z3327,Z3327⟩⟩,⟨⟨(R Z649 u78 78),Z4495,(R (R Z7746 u28 28) u116 116),(R Z649 u78 78)⟩,⟨Z1744,(R Z5235 u96 96),Z1744,Z1744⟩,⟨(R Z2582 u58 58),Z5762,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3547,Z6725,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z6872 u116 116),(R u65 Z29 65)⟩,⟨Z943,Z4732,Z943,Z943⟩,⟨Z1957,(R Z5458 u91 91),Z1957,Z1957⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6040,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨Z289,(R Z4123 u84 84),Z7106,Z289⟩,⟨(R u7 Z1141 7),Z4857,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2232 107),Z5571,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3182 62),Z6260,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4383,(R Z7547 u104 104),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5131 u84 84),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2391 126),(R Z5668 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R (R Z6550 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4536,(R Z7815 u116 116),(R u7 Z716 7)⟩,⟨Z1764,Z5256,Z1764,Z1764⟩,⟨Z2651,Z5782,Z2651,Z2651⟩,⟨Z3594,Z6757,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R Z6899 u116 116),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),Z4774,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1995 7),(R Z5488 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6094 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),Z7157,(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4887,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2283 108),(R Z5596 u96 96),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3209 126),Z6370,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z520,(R Z4422 u96 96),Z7612,Z520⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5153 u84 84) u117 117),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2435,Z5696,Z2435,Z2435⟩,⟨Z3451,(R Z6612 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4574 u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1822,Z5285,Z1822,Z1822⟩,⟨Z2675,(R Z5834 u117 117),Z2675,Z2675⟩,⟨Z3647,Z6799,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R Z6961 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z4814,Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5514 u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),Z6136,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R Z7273 u104 104),(R u7 Z340 7)⟩,⟨Z1360,(R Z5067 u84 84),Z1360,Z1360⟩,⟨Z2318,(R Z5625 u96 96),Z2318,Z2318⟩,⟨Z3260,(R Z6412 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z586,(R Z4452 u96 96),Z7698,Z586⟩,⟨(R u65 Z1698 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5731,Z2507,Z2507⟩,⟨Z3506,(R Z6680 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),Z4650,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R Z5309 u117 117),Z1877,Z1877⟩,⟨Z2743,Z5862,Z2743,Z2743⟩,⟨Z3706,Z6821,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z6856,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4695 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5441 u91 91) u96 96),Z1931,Z1931⟩,⟨Z2842,(R Z6010 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,Z7054,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z4841,Z1119,Z1119⟩,⟨Z2171,(R Z5547 u117 117),Z2171,Z2171⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6212,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u91 91),(R Z7491 u28 28),(R u65 Z424 65)⟩,⟨Z1479,(R (R Z5116 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5652 u96 96),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3339,Z6508,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4506,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1751,(R Z5241 u96 96),Z1751,Z1751⟩,⟨(R Z2607 u116 116),Z5767,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3564,Z6732,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z6885,(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4757 u84 84),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1973 u104 104),(R Z5465 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6056,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨Z296,(R (R Z4138 u84 84) u96 96),(R Z7130 u28 28),Z296⟩,⟨(R u7 Z1148 7),Z4862,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5577 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6276 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4395,Z7572,(R Z488 u78 78)⟩,⟨Z1560,(R Z5136 u84 84),Z1560,Z1560⟩,⟨Z2411,Z5681,Z2411,Z2411⟩,⟨Z3388,(R (R Z6562 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4551,(R Z7830 u116 116),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),Z5262,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,Z5817,Z2658,Z2658⟩,⟨Z3610,(R Z6762 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z6919,(R u65 Z67 65)⟩,⟨Z1038,Z4782,Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5494 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6104,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4176 u84 84) u117 117),(R (R Z7165 u104 104) u116 116),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z4892,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2287 108),(R Z5602 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3229,Z6378,Z3229,Z3229⟩⟩,⟨⟨(R Z540 u91 91),(R Z4431 u96 96),(R (R Z7625 u104 104) u116 116),(R Z540 u91 91)⟩,⟨Z1659,(R (R Z5168 u84 84) u117 117),Z1659,Z1659⟩,⟨(R u107 Z2440 107),(R Z5703 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3458,Z6632,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4583,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1830,Z5292,Z1830,Z1830⟩,⟨Z2682,Z5841,Z2682,Z2682⟩,⟨Z3670,Z6806,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,Z3895,Z6979,Z162⟩,⟨Z1082,Z4820,Z1082,Z1082⟩,⟨(R Z2105 u43 43),(R Z5519 u96 96),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4240 u117 117),(R Z7322 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R Z5089 u84 84) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2323,(R Z5630 u96 96),Z2323,Z2323⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6432 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4461 u96 96),(R Z7716 u116 116),(R Z593 u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5189 u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z5736,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R Z6704 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R Z4658 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5420 u91 91),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z5956,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3712,Z6826,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z6862,(R u65 Z21 65)⟩,⟨Z919,Z4707,Z919,Z919⟩,⟨Z1937,(R Z5447 u91 91),Z1937,Z1937⟩,⟨(R Z2850 u56 56),(R Z6022 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4023,Z7059,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z4845 u117 117),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5560,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6232,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4352 u91 91),Z7506,(R u65 Z431 65)⟩,⟨Z1487,(R (R Z5121 u84 84) u96 96),Z1487,Z1487⟩,⟨(R u62 Z2365 62),Z5657,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z6532,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4514,(R Z7777 u104 104),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1756,(R Z5246 u96 96),Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z5772,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3570,Z6741,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z6890,(R u1 Z37 1)⟩,⟨Z976,(R Z4762 u84 84),Z976,Z976⟩,⟨Z1977,(R (R Z5469 u91 91) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6070,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4148 u84 84),(R (R Z7135 u28 28) u116 116),(R u7 Z305 7)⟩,⟨Z1187,Z4867,Z1187,Z1187⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5586,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3201 126),Z6350,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4403,(R Z7589 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1568,(R Z5142 u84 84),Z1568,Z1568⟩,⟨Z2425,Z5686,Z2425,Z2425⟩,⟨Z3425,Z6580,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4563,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,Z5267,Z1797,Z1797⟩,⟨(R Z2662 u116 116),Z5822,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3615,Z6772,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z6924,(R u65 Z71 65)⟩,⟨Z1047,(R Z4802 u91 91),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5502 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6118,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4203 u96 96),Z7179,(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z4899 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2299,(R Z5607 u96 96),Z2299,Z2299⟩,⟨(R Z3233 u64 64),Z6390,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4441 u96 96),Z7667,(R u16 Z551 16)⟩,⟨(R u1 Z1672 1),(R Z5173 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),Z5711,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3475,(R Z6646 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1846 108),Z5297,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2723,Z5846,Z2723,Z2723⟩,⟨Z3677,Z6811,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z178,(R Z3959 u117 117),(R Z6993 u28 28),Z178⟩,⟨(R Z1101 u30 30),(R Z4826 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z5524,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6160,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4318 u91 91) u96 96),Z7336,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z5096 u84 84) u91 91),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2332,(R (R Z5634 u96 96) u117 117),Z2332,Z2332⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6452,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4467 u96 96),(R (R Z7736 u28 28) u104 104),(R u14 Z609 14)⟩,⟨Z1724,(R Z5210 u91 91),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z5742,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z6714,Z3527,Z3527⟩⟩,⟨⟨(R u26 Z873 26),Z4667,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1898,(R Z5425 u91 91),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z5968,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3735,(R Z6839 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,Z6848,(R u1 Z6 1)⟩,⟨(R u26 Z884 26),Z4675,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1921 u117 117),(R (R Z5432 u91 91) u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2815 126),(R Z5990 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3997 u96 96),(R Z7025 u116 116),(R Z191 u84 84)⟩,⟨Z1107,(R Z4832 u96 96),Z1107,Z1107⟩,⟨(R u121 Z2128 121),Z5530,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6188,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4323 u91 91),(R Z7356 u28 28),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R (R Z5102 u84 84) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,(R Z5641 u96 96),Z2345,Z2345⟩,⟨Z3323,Z6468,Z3323,Z3323⟩⟩,⟨⟨Z644,Z4484,(R Z7742 u28 28),Z644⟩,⟨Z1739,(R Z5220 u91 91),Z1739,Z1739⟩,⟨Z2576,(R Z5749 u117 117),Z2576,Z2576⟩,⟨Z3534,Z6720,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,Z6868,(R u65 Z26 65)⟩,⟨Z940,(R Z4719 u117 117),Z940,Z940⟩,⟨Z1949,(R Z5453 u91 91),Z1949,Z1949⟩,⟨(R (R Z2877 u87 87) u117 117),Z6032,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z270,Z4043,Z7092,Z270⟩,⟨(R u7 Z1135 7),Z4853,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5567,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6252,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4372 u96 96),(R (R Z7529 u28 28) u116 116),(R u14 Z453 14)⟩,⟨Z1498,(R Z5127 u84 84),Z1498,Z1498⟩,⟨(R u126 Z2382 126),Z5665,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z6544 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4528,(R Z7801 u116 116),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨Z2632,Z5778,Z2632,Z2632⟩,⟨Z3589,Z6752,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z6895,(R u1 Z43 1)⟩,⟨Z986,(R Z4769 u91 91),Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5483 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6084 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4164 u84 84),(R Z7150 u116 116),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),Z4883,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2279 108),(R Z5592 u96 96),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3206 126),(R Z6363 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4416,(R (R Z7595 u28 28) u116 116),(R Z515 u43 43)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5150 u84 84),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u107 Z2432 107),Z5692,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,Z6602,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4570,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1818,(R Z5273 u117 117),Z1818,Z1818⟩,⟨Z2669,Z5830,Z2669,Z2669⟩,⟨Z3642,Z6794,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z6952,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4809 u91 91) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2052,(R Z5510 u96 96),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z6131 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4225,(R (R Z7255 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1353,(R Z5062 u84 84),Z1353,Z1353⟩,⟨Z2310,(R (R Z5613 u96 96) u117 117),Z2310,Z2310⟩,⟨Z3257,Z6404,Z3257,Z3257⟩⟩,⟨⟨Z580,(R Z4448 u96 96),(R Z7676 u116 116),Z580⟩,⟨(R u65 Z1692 65),(R (R Z5179 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5725,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),Z4643,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5303 u117 117),Z1871,Z1871⟩,⟨Z2738,Z5856,Z2738,Z2738⟩,⟨Z3694,Z6817,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z6853,(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4687,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5437 u91 91) u96 96),Z1925,Z1925⟩,⟨Z2836,Z6002,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4004,(R Z7043 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z4837 u96 96),Z1114,Z1114⟩,⟨(R (R Z2159 u44 44) u58 58),Z5541,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3071,Z6200,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4331 u91 91),(R Z7378 u104 104),(R u65 Z418 65)⟩,⟨Z1474,(R Z5113 u84 84),Z1474,Z1474⟩,⟨(R u62 Z2351 62),(R Z5646 u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z6488 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u78 78),Z4496,(R (R Z7752 u28 28) u116 116),(R Z650 u78 78)⟩,⟨Z1746,(R Z5236 u96 96),Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z5763,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3550,(R Z6726 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R (R Z6876 u104 104) u116 116),(R u65 Z30 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z4753 u84 84) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1959,(R (R Z5460 u91 91) u117 117),Z1959,Z1959⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6046,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z292,(R Z4124 u84 84),Z7115,Z292⟩,⟨(R u7 Z1143 7),Z4858,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2233 107),(R Z5573 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z6264,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z470,Z4384,(R Z7550 u116 116),Z470⟩,⟨Z1553,(R Z5132 u84 84),Z1553,Z1553⟩,⟨(R Z2396 u78 78),Z5670,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3384,(R (R Z6552 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4539 u117 117),(R Z7821 u116 116),(R u7 Z719 7)⟩,⟨Z1765,Z5257,Z1765,Z1765⟩,⟨Z2655,(R Z5784 u117 117),Z2655,Z2655⟩,⟨Z3595,Z6758,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z6900,(R u65 Z64 65)⟩,⟨Z1023,Z4777,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z5490 u91 91) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z6096 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R Z7158 u104 104),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4888,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 Z2284 108),(R Z5597 u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3210 126),Z6372,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4424 u96 96),(R Z7613 u104 104),(R u107 Z523 107)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5155 u84 84),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2437,Z5697,Z2437,Z2437⟩,⟨Z3452,Z6620,Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4575 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1824,Z5286,Z1824,Z1824⟩,⟨Z2676,Z5837,Z2676,Z2676⟩,⟨Z3649,Z6800,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,Z6964,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z4815,Z1077,Z1077⟩,⟨(R Z2056 u56 56),(R Z5515 u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6138,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4235,(R Z7276 u116 116),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5069 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,(R Z5626 u96 96),Z2319,Z2319⟩,⟨Z3261,Z6416,Z3261,Z3261⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4454 u96 96) u117 117),Z7705,(R u108 Z587 108)⟩,⟨(R u65 Z1700 65),(R Z5185 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5732,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R (R Z6682 u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),Z4651,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5312,Z1879,Z1879⟩,⟨Z2744,(R Z5864 u117 117),Z2744,Z2744⟩,⟨Z3707,Z6822,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z6857,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z4696 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1934,(R (R Z5442 u91 91) u96 96),Z1934,Z1934⟩,⟨Z2843,(R Z6012 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,Z7055,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z4842,Z1121,Z1121⟩,⟨(R u108 Z2177 108),Z5549,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6216 u104 104),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4342 u91 91),Z7494,(R u65 Z427 65)⟩,⟨Z1481,(R (R Z5117 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u62 Z2360 62),Z5653,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z6512,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4508,(R (R Z7768 u28 28) u116 116),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1752,(R Z5242 u96 96),Z1752,Z1752⟩,⟨(R Z2608 u116 116),Z5768,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3566,Z6735,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z6887,(R u65 Z34 65)⟩,⟨Z971,(R Z4758 u84 84),Z971,Z971⟩,⟨(R Z1974 u104 104),(R Z5466 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z6060,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4139 u84 84) u96 96),(R Z7131 u28 28),(R Z297 u78 78)⟩,⟨(R u7 Z1149 7),Z4863,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5580,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3198 126),Z6284,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4396,(R Z7578 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨Z1563,(R Z5137 u84 84),Z1563,Z1563⟩,⟨Z2415,Z5682,Z2415,Z2415⟩,⟨Z3390,(R Z6566 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4552,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z5263,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,Z5818,Z2659,Z2659⟩,⟨Z3611,Z6766,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z6920,(R u65 Z68 65)⟩,⟨Z1041,(R Z4799 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R (R Z5495 u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6108,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4183 u84 84),(R Z7166 u104 104),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z4893,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2288 108),(R Z5603 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3230,Z6380,Z3230,Z3230⟩⟩,⟨⟨Z546,(R Z4432 u96 96),Z7636,Z546⟩,⟨(R u1 Z1663 1),(R Z5170 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z5707,Z2441,Z2441⟩,⟨Z3469,(R Z6634 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z777 16),Z4584,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1831,Z5293,Z1831,Z1831⟩,⟨Z2686,Z5842,Z2686,Z2686⟩,⟨Z3672,(R Z6808 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,Z3918,Z6985,Z163⟩,⟨Z1088,(R Z4822 u117 117),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5520 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),(R Z6150 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,Z7326,(R u71 Z361 71)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R Z5090 u84 84) u91 91),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2325,(R Z5631 u96 96),Z2325,Z2325⟩,⟨(R u126 Z3293 126),Z6440,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z599,(R Z4462 u96 96),(R (R Z7725 u104 104) u116 116),Z599⟩,⟨Z1712,(R Z5192 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z5737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z6708,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R Z4659 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5421 u91 91),Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z5958,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3713,(R Z6829 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,Z6863,(R u65 Z22 65)⟩,⟨Z924,Z4708,Z924,Z924⟩,⟨Z1943,(R Z5448 u91 91),Z1943,Z1943⟩,⟨(R u120 Z2856 120),(R Z6024 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z247,Z4026,Z7061,Z247⟩,⟨Z1126,Z4847,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5561,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6238,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4356 u91 91) u117 117),(R Z7512 u28 28),Z436⟩,⟨Z1490,(R (R Z5122 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5658,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3355,(R Z6534 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4515,Z7779,(R u16 (R u14 Z667 14) 16)⟩,⟨Z1757,Z5247,Z1757,Z1757⟩,⟨Z2613,Z5773,Z2613,Z2613⟩,⟨Z3572,Z6742,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z6891 u28 28),(R u1 Z38 1)⟩,⟨Z977,(R Z4763 u84 84),Z977,Z977⟩,⟨(R u7 Z1981 7),(R Z5471 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6076,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4152 u84 84),(R Z7136 u28 28),(R u7 Z306 7)⟩,⟨Z1193,Z4876,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5587 u96 96),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3202 126),Z6352,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,Z4404,(R Z7590 u28 28),Z493⟩,⟨Z1574,(R Z5143 u84 84),Z1574,Z1574⟩,⟨(R Z2426 u43 43),Z5687,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3427,(R Z6584 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4564,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1799 107),Z5269,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),Z5823,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3616,Z6773,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z6925,Z88⟩,⟨Z1049,(R Z4803 u91 91),Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R (R Z5504 u91 91) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),Z6120,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4207,Z7185,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4900 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,(R Z5609 u96 96),Z2300,Z2300⟩,⟨(R Z3234 u64 64),Z6392,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4442 u96 96),(R Z7668 u104 104),(R u16 Z557 16)⟩,⟨(R u1 Z1674 1),(R (R Z5174 u84 84) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,Z5712,Z2451,Z2451⟩,⟨Z3488,(R Z6648 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),Z4631,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z5298,Z1848,Z1848⟩,⟨Z2725,(R Z5848 u117 117),Z2725,Z2725⟩,⟨Z3679,Z6812,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z180,Z3966,(R Z6995 u28 28),Z180⟩,⟨(R Z1102 u30 30),(R Z4827 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5525,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),Z6168,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4319 u91 91) u96 96),(R Z7338 u104 104),Z387⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5097 u84 84) u91 91),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2336,(R Z5636 u96 96),Z2336,Z2336⟩,⟨Z3318,(R Z6454 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4468 u96 96),(R Z7738 u28 28),Z625⟩,⟨Z1726,(R Z5212 u91 91),Z1726,Z1726⟩,⟨(R Z2556 u117 117),(R Z5743 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3528,Z6715,Z3528,Z3528⟩⟩,⟨⟨(R u26 Z875 26),Z4668,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1899,(R Z5426 u91 91),Z1899,Z1899⟩,⟨(R u62 Z2792 62),Z5976,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3737,(R Z6840 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,Z6849,(R u1 Z7 1)⟩,⟨Z887,Z4676,Z887,Z887⟩,⟨(R Z1922 u117 117),(R (R Z5433 u91 91) u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2816 126),(R Z5992 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3998 u96 96),Z7026,(R Z192 u84 84)⟩,⟨Z1108,(R Z4833 u96 96),Z1108,Z1108⟩,⟨Z2136,Z5531,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z6192,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4324 u91 91),Z7364,(R u1 Z404 1)⟩,⟨(R Z1470 u30 30),(R Z5103 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,(R Z5642 u96 96),Z2346,Z2346⟩,⟨Z3325,Z6472,Z3325,Z3325⟩⟩,⟨⟨(R Z646 u78 78),Z4486,(R (R Z7743 u28 28) u104 104),(R Z646 u78 78)⟩,⟨Z1741,Z5223,Z1741,Z1741⟩,⟨Z2579,Z5752,Z2579,Z2579⟩,⟨Z3545,Z6722,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R Z6869 u104 104),(R u65 Z27 65)⟩,⟨Z941,(R Z4720 u117 117),Z941,Z941⟩,⟨Z1950,(R Z5454 u91 91),Z1950,Z1950⟩,⟨(R u120 Z2908 120),Z6036,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z285,Z4044,Z7094,Z285⟩,⟨(R u7 Z1137 7),Z4854,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5568 u117 117),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6254 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4376,(R Z7530 u28 28),(R u26 Z456 26)⟩,⟨Z1499,(R Z5128 u84 84),Z1499,Z1499⟩,⟨(R u126 Z2386 126),Z5666,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z6546 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4531,(R Z7806 u116 116),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨Z2635,(R Z5779 u117 117),Z2635,Z2635⟩,⟨Z3591,(R Z6754 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z6896 u104 104),(R u1 Z45 1)⟩,⟨Z989,(R Z4771 u96 96),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5486 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4167 u84 84),(R Z7153 u104 104),(R u7 Z316 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z4884,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2280 108),(R Z5593 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3207 126),(R Z6364 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4419,(R Z7596 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5151 u84 84),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u107 Z2433 107),Z5693,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3446,Z6604,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4571,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1819,Z5275,Z1819,Z1819⟩,⟨Z2670,Z5831,Z2670,Z2670⟩,⟨Z3644,Z6795,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,Z6953,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4812 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2053 u56 56),(R Z5511 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6132 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4227,Z7262,(R u7 Z338 7)⟩,⟨Z1358,(R Z5063 u84 84),Z1358,Z1358⟩,⟨Z2313,(R Z5615 u96 96),Z2313,Z2313⟩,⟨Z3258,Z6408,Z3258,Z3258⟩⟩,⟨⟨(R u108 Z581 108),(R Z4450 u96 96),(R Z7688 u28 28),(R u108 Z581 108)⟩,⟨(R u65 Z1694 65),(R Z5181 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2481 108),(R Z5728 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3503,(R Z6668 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,Z5305,Z1874,Z1874⟩,⟨Z2740,(R Z5858 u117 117),Z2740,Z2740⟩,⟨Z3696,Z6818,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z6854 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4688,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5438 u91 91) u96 96),Z1927,Z1927⟩,⟨Z2837,Z6004,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4006,Z7046,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z4838,Z1116,Z1116⟩,⟨(R Z2161 u58 58),Z5544,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6204,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4332 u91 91),(R Z7381 u116 116),(R u65 Z421 65)⟩,⟨Z1475,(R Z5114 u84 84),Z1475,Z1475⟩,⟨(R u62 Z2354 62),(R (R Z5648 u96 96) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3331,Z6492,Z3331,Z3331⟩⟩,⟨⟨Z651,(R Z4498 u117 117),(R Z7753 u28 28),Z651⟩,⟨Z1749,(R Z5237 u96 96),Z1749,Z1749⟩,⟨(R Z2585 u58 58),(R Z5764 u117 117),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3551,Z6728,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z6881 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4755 u84 84) u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1971 u104 104),(R Z5462 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6048,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4132 u84 84) u91 91),(R Z7118 u28 28),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),Z4860,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2241 107),Z5575,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6268,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z481,Z4392,(R (R Z7559 u104 104) u116 116),Z481⟩,⟨Z1554,(R Z5133 u84 84),Z1554,Z1554⟩,⟨Z2401,Z5671,Z2401,Z2401⟩,⟨Z3385,(R Z6558 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4547,Z7822,(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),Z5258,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2656,(R Z5785 u117 117),Z2656,Z2656⟩,⟨Z3596,(R Z6759 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z6901,(R u65 Z65 65)⟩,⟨Z1030,Z4778,Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z5492 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6098,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4173 u84 84) u117 117),Z7160,(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4889,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 Z2285 108),(R Z5598 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3211,Z6374,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z526 107),(R Z4427 u96 96),(R Z7616 u116 116),(R u107 Z526 107)⟩,⟨(R u16 Z1614 16),(R Z5156 u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2438 107),(R Z5698 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,(R Z6622 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4576 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1825,(R Z5288 u117 117),Z1825,Z1825⟩,⟨Z2680,Z5838,Z2680,Z2680⟩,⟨Z3651,(R Z6801 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z6965,Z141⟩,⟨Z1079,Z4816,Z1079,Z1079⟩,⟨Z2083,(R Z5516 u96 96),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6139,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4236,(R (R Z7285 u104 104) u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1364 u28 28),(R Z5071 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R Z5627 u96 96),Z2320,Z2320⟩,⟨Z3263,Z6424,Z3263,Z3263⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4455 u96 96) u117 117),Z7712,(R u108 Z588 108)⟩,⟨(R u65 Z1701 65),(R Z5186 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5733,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R (R Z6684 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R (R Z5418 u91 91) u96 96),Z1885,Z1885⟩,⟨Z2745,(R Z5865 u117 117),Z2745,Z2745⟩,⟨Z3708,Z6823,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R Z6858 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4703,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1935,(R Z5443 u91 91),Z1935,Z1935⟩,⟨(R Z2848 u56 56),Z6018,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4020,Z7056,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z4843,Z1123,Z1123⟩,⟨Z2187,Z5550,Z2187,Z2187⟩,⟨(R Z3119 u116 116),Z6224,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4343 u91 91),(R Z7496 u104 104),(R u65 Z428 65)⟩,⟨Z1484,(R (R Z5119 u84 84) u96 96),Z1484,Z1484⟩,⟨(R u62 Z2362 62),Z5655,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z6524,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z657 14),Z4510,Z7769,(R u14 Z657 14)⟩,⟨Z1754,(R (R Z5243 u96 96) u117 117),Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z5769,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3568,(R Z6738 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z6888,Z35⟩,⟨Z973,(R Z4760 u84 84),Z973,Z973⟩,⟨Z1975,(R Z5467 u91 91),Z1975,Z1975⟩,⟨(R u57 Z2938 57),(R Z6062 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4140 u84 84) u96 96),(R (R Z7132 u28 28) u104 104),(R Z298 u78 78)⟩,⟨Z1182,(R Z4864 u117 117),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5582 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3199 126),(R Z6288 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4399,Z7581,(R Z490 u90 90)⟩,⟨Z1564,(R Z5138 u84 84),Z1564,Z1564⟩,⟨Z2417,(R Z5683 u117 117),Z2417,Z2417⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4560,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R Z5264 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2660 u116 116),(R Z5819 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3613,Z6767,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z6922 u28 28),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4800 u91 91) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5497 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6114,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4184 u84 84),(R Z7170 u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z4896,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u108 Z2294 108),(R (R Z5604 u96 96) u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3231,(R Z6382 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u16 Z547 16),(R Z4439 u96 96),Z7637,(R u16 Z547 16)⟩,⟨(R u1 Z1666 1),(R Z5171 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2443,Z5709,Z2443,Z2443⟩,⟨Z3471,(R Z6636 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z783 16),Z4587,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1834,(R Z5294 u117 117),Z1834,Z1834⟩,⟨(R Z2689 u56 56),(R Z5843 u117 117),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3674,Z6809,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z164,Z3947,Z6986,Z164⟩,⟨(R Z1097 u30 30),Z4824,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z5521,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z6152 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,Z7332,(R u71 Z363 71)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5092 u84 84) u91 91),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2326,(R Z5632 u96 96),Z2326,Z2326⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6444 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4463 u96 96),(R Z7734 u28 28),(R u14 Z603 14)⟩,⟨Z1715,(R Z5208 u91 91),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z5739 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z6712 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z4660 u117 117),Z864,Z864⟩,⟨Z1895,(R Z5423 u91 91),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z5960,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3715,Z6830,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R Z6864 u104 104),(R u65 Z23 65)⟩,⟨Z926,(R Z4714 u117 117),Z926,Z926⟩,⟨Z1945,(R Z5449 u91 91),Z1945,Z1945⟩,⟨(R u120 Z2857 120),Z6028,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4028,Z7062,(R u14 Z262 14)⟩,⟨Z1127,Z4848,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5562 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6240,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R Z4364 u91 91),Z7515,Z440⟩,⟨Z1495,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1495,Z1495⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5659 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3357,(R Z6536 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4516,Z7795,(R (R u14 Z677 14) u30 30)⟩,⟨Z1758,Z5248,Z1758,Z1758⟩,⟨Z2619,Z5774,Z2619,Z2619⟩,⟨Z3574,(R Z6743 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z6892,(R u1 Z39 1)⟩,⟨Z980,(R (R Z4764 u84 84) u117 117),Z980,Z980⟩,⟨(R u7 Z1984 7),(R Z5472 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6078,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4160 u84 84),(R Z7143 u116 116),(R u7 Z309 7)⟩,⟨Z1203,Z4877,Z1203,Z1203⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5588 u96 96),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3203 126),Z6356,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z496,(R Z4407 u117 117),(R Z7591 u28 28),Z496⟩,⟨Z1577,(R (R Z5144 u84 84) u117 117),Z1577,Z1577⟩,⟨(R Z2427 u43 43),Z5688,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3428,Z6592,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4566,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),Z5270,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2664 u116 116),(R Z5824 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3619,(R Z6774 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,Z6926,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z4806 u91 91),Z1054,Z1054⟩,⟨Z2035,(R (R Z5505 u91 91) u117 117),Z2035,Z2035⟩,⟨(R u121 Z2958 121),Z6124,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4208,(R Z7217 u28 28),Z334⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4903,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2302,(R Z5610 u96 96),Z2302,Z2302⟩,⟨(R Z3235 u64 64),(R Z6394 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z574,(R Z4443 u96 96),(R Z7671 u116 116),Z574⟩,⟨(R u1 Z1677 1),(R Z5176 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2454,(R Z5713 u117 117),Z2454,Z2454⟩,⟨Z3489,Z6652,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4632,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1853 108),(R Z5299 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2729,(R Z5849 u117 117),Z2729,Z2729⟩,⟨Z3689,(R Z6813 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3979 u84 84),(R (R Z6996 u28 28) u104 104),(R Z188 u84 84)⟩,⟨Z1103,(R Z4828 u96 96),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5526,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),Z6172,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4320 u91 91) u96 96),Z7340,(R u1 Z389 1)⟩,⟨Z1447,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1447,Z1447⟩,⟨Z2339,(R Z5637 u96 96),Z2339,Z2339⟩,⟨Z3319,(R Z6456 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z637,Z4472,(R (R Z7739 u28 28) u116 116),Z637⟩,⟨Z1729,(R Z5215 u91 91),Z1729,Z1729⟩,⟨Z2560,Z5745,Z2560,Z2560⟩,⟨Z3530,Z6717,Z3530,Z3530⟩⟩,⟨⟨Z877,Z4670,Z877,Z877⟩,⟨Z1902,(R (R Z5427 u91 91) u117 117),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5980,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3738,(R Z6841 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40989 ok40989)
