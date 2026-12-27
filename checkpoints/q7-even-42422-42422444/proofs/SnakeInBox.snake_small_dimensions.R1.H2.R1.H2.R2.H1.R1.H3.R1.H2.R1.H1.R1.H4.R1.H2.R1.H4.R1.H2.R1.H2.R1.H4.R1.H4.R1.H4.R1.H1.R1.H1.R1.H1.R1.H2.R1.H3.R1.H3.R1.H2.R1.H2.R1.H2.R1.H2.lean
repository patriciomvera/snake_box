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
private def s17250 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008918473160097856) (lf 155653) (lf 155653)) (lf 125907840311491) (lf 8121147495) (lf 1116976278524985368)) (node (node (lf 10403111059) (lf 8486457149184428113996) (lf 10403111059) (lf 10403111059)) (lf 12396644407632502259728) (lf 3260681) (lf 94565113888808)) (node (node (lf 55528357437477) (lf 666609718919331852) (lf 55528357437477) (lf 55528357437477)) (lf 6241869909) (lf 3539285) (lf 8264979109117012951084)) (node (lf 417811) (lf 66527500738601) (lf 1035922479140667403) (lf 1035937872303685686))) (node (node (node (lf 4630814725) (lf 1035951066443415616) (lf 4630814725) (lf 4630814725)) (lf 12027628456416746422278) (lf 1153058410315284664) (lf 1035911484024471576)) (node (node (lf 116558434312324) (lf 1144026463994724428) (lf 116558434312324) (lf 116558434312324)) (lf 1531274456545771540) (lf 3195179) (lf 119852807749672)) (node (node (lf 26940786663461) (lf 828753600028393480) (lf 26940786663461) (lf 26940786663461)) (lf 69825498701915) (lf 3359083) (lf 900814490588217388)) (node (lf 16644513944) (lf 7315497005) (lf 1144016568389681163) (lf 1008926169741606966))) (node (node (node (lf 40134926082057) (lf 8265060189303468556360) (lf 40134926082057) (lf 40134926082057)) (lf 58829040083011) (lf 2105565) (lf 8265042148516679974936)) (node (node (lf 221205) (lf 1035944469642133588) (lf 221205) (lf 221205)) (lf 1843401) (lf 3424567) (lf 1035940071326973992)) (node (node (lf 102815948431523) (lf 855785094605422618) (lf 102815948431523) (lf 102815948431523)) (lf 15504007363) (lf 3506553) (lf 8265123224305089069100)) (node (lf 9224227823600260169882) (lf 140753462198448) (lf 112157300195339) (lf 900822184887844922))) (node (node (node (lf 13691363460) (lf 8412724213885960978504) (lf 13691363460) (lf 13691363460)) (lf 100344827939109294114897932) (lf 17249067233) (lf 8486511163792654336024)) (node (node (lf 532497) (lf 1026943867457142880) (lf 532497) (lf 532497)) (lf 1794139) (lf 3260743) (lf 125351439925288)) (node (node (lf 1450155) (lf 104465953521726) (lf 1450155) (lf 1450155)) (lf 61029808136231) (lf 774702701744422923) (lf 9372062976718496792620)) (node (lf 13356277955) (lf 2007219) (lf 1035953265466703883) (lf 9150539925943575281722)))) (node (node (node (node (lf 548883) (lf 1117004865827602496) (lf 548883) (lf 548883)) (lf 112713432342661) (lf 7986798647) (lf 7822194189957278826520)) (node (node (lf 1220629) (lf 8265123241897275113548) (lf 1220629) (lf 1220629)) (lf 1745107) (lf 3244303) (lf 116553870131240)) (node (node (lf 88255274378863047984037892) (lf 1130496975293464602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510321741) (lf 3473755) (lf 1008900880973955116)) (node (lf 102266595197074) (lf 61030076604459) (lf 109955995058183) (lf 954875276826345526))) (node (node (node (lf 13221568645) (lf 1035953265466703936) (lf 13221568645) (lf 13221568645)) (lf 1646665) (lf 1007675) (lf 8264979098121896673304)) (node (node (lf 1677910037) (lf 981901274113589332) (lf 1677910037) (lf 1677910037)) (lf 14295802005) (lf 3391789) (lf 136347495432232)) (node (node (lf 57727649128487) (lf 828743704692031500) (lf 57727649128487) (lf 57727649128487)) (lf 17114603743) (lf 3539307) (lf 8265060173910305767468)) (node (lf 11585104751532957909018) (lf 15906676941) (lf 123151745286155) (lf 1144034160575987766))) (node (node (node (lf 10201669764) (lf 9150503904843137646664) (lf 10201669764) (lf 10201669764)) (lf 14631403723) (lf 1941693) (lf 9150485864056349065240)) (node (node (lf 761877) (lf 8412724223781565628506) (lf 761877) (lf 761877)) (lf 1646745) (lf 3440955) (lf 1008922871206674472)) (node (node (lf 24741897609229) (lf 828759099599880230) (lf 24741897609229) (lf 24741897609229)) (lf 13134568226422340206660) (lf 3375485) (lf 8412724198492798189612)) (node (lf 35738356244535) (lf 974947) (lf 1026937269984591883) (lf 102261695447098))) (node (node (node (lf 139273) (lf 9371954905720602493000) (lf 139273) (lf 139273)) (lf 1062962225558880396) (lf 3227907) (lf 1026904285038542872)) (node (node (lf 2617548835) (lf 9150621011627589025888) (lf 2617548835) (lf 2617548835)) (lf 104576584825608357357961290) (lf 3490125) (lf 1117019159478976552)) (node (node (lf 1400999) (lf 12348883024) (lf 1400999) (lf 1400999)) (lf 1108016365720846502) (lf 1116976278524854283) (lf 1116994970222805046)) (node (lf 13624729795) (lf 2023603) (lf 1117019159478976523) (lf 9150593969139103825978)))) (node (node (node (node (lf 1597573) (lf 1026937269984591936) (lf 1597573) (lf 1597573)) (lf 117111747289221) (lf 17114783975) (lf 9150359763266782461976)) (node (node (lf 5704458261) (lf 9150593979034708475980) (lf 5704458261) (lf 5704458261)) (lf 1794259) (lf 3277079) (lf 7113981992)) (node (node (lf 125355869642914) (lf 134702523777060) (lf 125355869642914) (lf 125355869642914)) (lf 761933) (lf 3514795) (lf 1116987273641459756)) (node (lf 20669825044) (lf 109412288167125515646877738) (lf 123151745204235) (lf 1117004865827602486))) (node (node (node (lf 11074183301) (lf 126450951569472) (lf 11074183301) (lf 11074183301)) (lf 57729259986953) (lf 1007725) (lf 954846689523925016)) (node (node (lf 10268893321) (lf 8486511196778003169364) (lf 10268893321) (lf 10268893321)) (lf 1630359) (lf 3375413) (lf 981894675969933352)) (node (node (lf 57727649128457) (lf 8191093036038052151308) (lf 57727649128457) (lf 57727649128457)) (lf 140752589668572) (lf 3391859) (lf 9150503889449974857772)) (node (lf 105016045559963) (lf 69826438324327) (lf 136347495432203) (lf 1144037459110920246))) (node (node (node (lf 106507) (lf 8486457146985404858440) (lf 106507) (lf 106507)) (lf 44535388921925) (lf 14093884496544902398014) (lf 8412670144302153367576)) (node (node (lf 778271) (lf 9371954915616207143002) (lf 778271) (lf 778271)) (lf 15101239449) (lf 3350935) (lf 1117009263874179112)) (node (node (lf 103915728511147) (lf 909828290939273254) (lf 103915728511147) (lf 103915728511147)) (lf 125909316706469) (lf 3473789) (lf 9371954890327439704108)) (node (lf 69823216705591) (lf 1007699) (lf 1144030862041055243) (lf 8043681238323460374586))) (node (node (node (lf 5436219409) (lf 9371972920119112007752) (lf 5436219409) (lf 5436219409)) (lf 5436465223) (lf 3318163) (lf 1143997876692402200)) (node (node (lf 12013838499) (lf 9372063005305799114848) (lf 12013838499) (lf 12013838499)) (lf 122610245066907) (lf 3342673) (lf 1144050653250650152)) (node (lf 1958055) (lf 9076870067985174806694) (lf 125351036780555) (lf 125351036977206)) (node (lf 55530236715075) (lf 1859763) (lf 83566507917336) (lf 981894675969933376)))) (node (node (node (node (lf 106663500726404) (lf 1144030862041055296) (lf 106663500726404) (lf 106663500726404)) (lf 7822338331541218279556) (lf 206716307161192) (lf 918817891968008216)) (node (node (lf 117108257235077) (lf 9371972922318135263308) (lf 117108257235077) (lf 117108257235077)) (lf 14698569875) (lf 3490077) (lf 1008908577555300392)) (node (node (lf 1368103) (lf 138001461477438) (lf 1368103) (lf 1368103)) (lf 15101305045) (lf 3457381) (lf 8043681230626878980140)) (node (lf 1515672) (lf 7315742797) (lf 1026922976333217803) (lf 1035944469373550646))) (node (node (node (lf 188423) (lf 139646433312832) (lf 188423) (lf 188423)) (lf 13490512009) (lf 2105595) (lf 1116976278525181976)) (node (node (lf 120409073868947) (lf 8486529211176512684116) (lf 120409073868947) (lf 120409073868947)) (lf 1843413) (lf 3506485) (lf 109958276907048)) (node (node (lf 10994520700901422022666) (lf 855785094202769428) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 7181492323) (lf 3408249) (lf 8486457131592242069548)) (node (lf 9224227824150620029098) (lf 2089199) (lf 954875276826345483) (lf 1144039658134208566))) (node (node (node (lf 1155085) (lf 8412697192288196706376) (lf 1155085) (lf 1155085)) (lf 100344827939109294114947140) (lf 9445881521099197104318) (lf 9371900836136794882072)) (node (node (lf 6375596055) (lf 9371972930014716657754) (lf 6375596055) (lf 6375596055)) (lf 15101141145) (lf 3547567) (lf 1035951066443415592)) (node (node (lf 8707709976289488486564) (lf 1071957877524906022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1099008066820014244) (lf 3383707) (lf 9371972904725949218860)) (node (lf 4765294659) (lf 679987) (lf 1035951066443415563) (lf 900822187169611834))) (node (node (node (lf 10134659219) (lf 9372062992111659581512) (lf 10134659219) (lf 10134659219)) (lf 7449862223) (lf 3383707) (lf 918828887084204072)) (node (node (lf 1351717) (lf 1144039658134257764) (lf 1351717) (lf 1351717)) (lf 9224362949183415074970) (lf 3391829) (lf 1008900880973873196)) (node (lf 1450157) (lf 66527500755017) (lf 918828887084204043) (lf 918844280247222326)) (node (lf 55531042086981) (lf 2007269) (lf 954846689523728408) (lf 109958276907072))))) (node (node (node (node (node (lf 548869) (lf 1026932871938015296) (lf 548869) (lf 548869)) (lf 125908377182403) (lf 8121147447) (lf 774702702415675416)) (node (node (lf 12013723795) (lf 954875278302806092) (lf 12013723795) (lf 12013723795)) (lf 1728595) (lf 3293449) (lf 1116987273641295912)) (node (node (lf 6778331173) (lf 738671711003901972) (lf 6778331173) (lf 6778331173)) (lf 6241869901) (lf 3359067) (lf 900814488306450476)) (node (lf 3959873587) (lf 57731139051561) (lf 94565113888779) (lf 109958276907062))) (node (node (node (lf 9463472261) (lf 123152416636992) (lf 9463472261) (lf 9463472261)) (lf 15503794375) (lf 1040507) (lf 83569997692952)) (node (node (lf 10256524826167014998022) (lf 9372062994310682837068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12544200348022960848916) (lf 3244331) (lf 123151745286184)) (node (node (lf 22542605918217) (lf 828759097586614280) (lf 22542605918217) (lf 22542605918217)) (lf 69825498701855) (lf 3391851) (lf 9150485875051465343020)) (node (lf 1531963) (lf 1941733) (lf 112155286831115) (lf 1026940568519524406))) (node (node (node (lf 79791760533807327459983364) (lf 8412634141893413404744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58829979623499) (lf 2105533) (lf 8412616101106624823320)) (node (node (lf 221197) (lf 1117009263874359380) (lf 221197) (lf 221197)) (lf 2040033) (lf 3522871) (lf 112157300195368)) (node (node (lf 1417261) (lf 882790196339834906) (lf 1417261) (lf 1417261)) (lf 15504007331) (lf 3539321) (lf 8412697176895033917484)) (node (lf 12685107373) (lf 17181819056) (lf 1117004865827602443) (lf 954865381221597242))) (node (node (node (lf 13691617421) (lf 8486511190180933402696) (lf 13691617421) (lf 13691617421)) (lf 112713566560397) (lf 2105593) (lf 1008889886529028120)) (node (node (lf 794689) (lf 9150612004428334268512) (lf 794689) (lf 794689)) (lf 51133398278219) (lf 3391821) (lf 1117018059967332392)) (node (node (lf 1450151) (lf 1071961177267748926) (lf 1450151) (lf 1450151)) (lf 108203214782563847118798886) (lf 83566507786251) (lf 102258876825654)) (node (lf 13624713411) (lf 2056439) (lf 125351439925259) (lf 8412724206189379584058)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026463994478656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 125908377215173) (lf 17114800375) (lf 8264916047727113371672)) (node (node (lf 172051) (lf 8412724216084984234060) (lf 172051) (lf 172051)) (lf 14698586323) (lf 3293455) (lf 123151745204264)) (node (node (lf 125905692565667) (lf 1130512368456482842) (lf 125905692565667) (lf 125905692565667)) (lf 794717) (lf 3490139) (lf 1026915279751872556)) (node (lf 20669939748) (lf 109412288176133265261609034) (lf 109955995058187) (lf 1008918473160097846))) (node (node (node (lf 10000375941) (lf 125351439925312) (lf 10000375941) (lf 10000375941)) (lf 44535120453701) (lf 2089211) (lf 837753100688637976)) (node (node (lf 13745439023113) (lf 9150566961834990714964) (lf 13745439023113) (lf 13745439023113)) (lf 9003002017000365523092) (lf 3457325) (lf 139646432968744)) (node (node (lf 57727112241161) (lf 828747003226963980) (lf 57727112241161) (lf 57727112241161)) (lf 17114587355) (lf 3285391) (lf 8412634126500250615852)) (node (lf 11585104751532957843482) (lf 15906676909) (lf 125351036977163) (lf 1026943867054456886))) (node (node (node (lf 109961364447364) (lf 8043735289215570313288) (lf 109961364447364) (lf 109961364447364)) (lf 119860459299010) (lf 9445858999802391134396) (lf 9371846792941266337816)) (node (node (lf 761869) (lf 8486511200076538052698) (lf 761869) (lf 761869)) (lf 2039961) (lf 3473723) (lf 1026937269984591912)) (node (node (lf 11068262641749675245580) (lf 855785095410728998) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 13134568226422340206628) (lf 3391869) (lf 8486511174787770613804)) (node (lf 69823350956091) (lf 974931) (lf 1035944469373550603) (lf 1116994970222854202))) (node (node (node (lf 5435957257) (lf 8486529204579442917448) (lf 5435957257) (lf 5435957257)) (lf 1062970472097464460) (lf 3252619) (lf 9150611964845915668504)) (node (node (lf 2886000675) (lf 9371981940512506298464) (lf 2886000675) (lf 2886000675)) (lf 104576584825608357357961242) (lf 3539277) (lf 1144040757645852712)) (node (node (lf 1564843) (lf 130854232637544) (lf 1564843) (lf 1564843)) (lf 1071983720075411622) (lf 94560953106443) (lf 109955995140150)) (node (lf 14161633475) (lf 2056419) (lf 1144040757645852683) (lf 9372062984415078187066)))) (node (node (node (node (lf 1335443) (lf 1035944469373550656) (lf 1335443) (lf 1335443)) (lf 125907840311429) (lf 2089207) (lf 837753097467379736)) (node (node (lf 172037) (lf 9371954907919625748556) (lf 172037) (lf 172037)) (lf 1728707) (lf 3375389) (lf 136347495350312)) (node (node (lf 125355399856260) (lf 101166076616740) (lf 125355399856260) (lf 125355399856260)) (lf 15101305051) (lf 3375461) (lf 1144008871808335916)) (node (lf 11437512784544503578662) (lf 109412288176132714901618730) (lf 126450682740747) (lf 981901273039798326))) (node (node (node (lf 13221666949) (lf 1117019159478976576) (lf 13221666949) (lf 13221666949)) (lf 44535120437257) (lf 1007709) (lf 981868287690801176)) (node (node (lf 10268876937) (lf 1008922871877861460) (lf 10268876937) (lf 10268876937)) (lf 14967005383) (lf 3391797) (lf 1008916274136809512)) (node (node (lf 1400875) (lf 828753600296828940) (lf 1400875) (lf 1400875)) (lf 1859683) (lf 3424627) (lf 9371864818334892130348)) (node (lf 103916399648923) (lf 69826438291535) (lf 139646432968715) (lf 1035953265466703926))) (node (node (node (lf 221195) (lf 954873079279550536) (lf 221195) (lf 221195)) (lf 51132727140421) (lf 9445881521099734106334) (lf 8486457120597125791768)) (node (node (lf 2080595991) (lf 8486529214475047567450) (lf 2080595991) (lf 2080595991)) (lf 14295834777) (lf 3408193) (lf 1008926169741606952)) (node (node (lf 97318390292621) (lf 101166210482214) (lf 97318390292621) (lf 97318390292621)) (lf 1099008066820260036) (lf 3506557) (lf 8486529189186280128556)) (node (lf 17114325179) (lf 1007667) (lf 1035947767908483083) (lf 8265042167208377647162))) (node (node (node (lf 1543675923) (lf 1035937872572366920) (lf 1543675923) (lf 1543675923)) (lf 6376005711) (lf 3326211) (lf 9372062965723380514840)) (node (node (lf 15235063971) (lf 9150621013826612281444) (lf 15235063971) (lf 15235063971)) (lf 122610245001371) (lf 3277139) (lf 94562295398444)) (node (lf 1958079) (lf 66527500755045) (lf 7113867275) (lf 7114063926)) (node (lf 46734412161093) (lf 1728691) (lf 83567179005976) (lf 1008916274136809536)))) (node (node (node (node (lf 2483101701) (lf 1008926169741606976) (lf 2483101701) (lf 2483101701)) (lf 8412670170696942895236) (lf 206716307161192) (lf 954846689523843096)) (node (node (lf 83572884127876) (lf 1035940071595622476) (lf 83572884127876) (lf 83572884127876)) (lf 1744981) (lf 3522845) (lf 1116994970222805032)) (node (node (lf 56628540153895) (lf 666607518621007880) (lf 56628540153895) (lf 56628540153895)) (lf 15101305037) (lf 3506533) (lf 8265042159511796252716)) (node (lf 2031801) (lf 7315742765) (lf 1035930175722176523) (lf 116555346772022))) (node (node (node (lf 319495) (lf 1144050653250650176) (lf 319495) (lf 319495)) (lf 13490495625) (lf 2056429) (lf 1143997876692058136)) (node (node (lf 12483518610) (lf 1026937270387376212) (lf 12483518610) (lf 12483518610)) (lf 1745097) (lf 3522869) (lf 1117002666804314152)) (node (node (lf 10994736873683535806474) (lf 828753600967917590) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 15504023779) (lf 3424633) (lf 954857686116761644)) (node (lf 9224227824150620029082) (lf 17181819116) (lf 1008918473160097803) (lf 1144040757645852726))) (node (node (node (lf 5167751181) (lf 8486484168583169130568) (lf 5167751181) (lf 5167751181)) (lf 100344237589254090412032012) (lf 9408965512754617893054) (lf 8265123213309972791320)) (node (node (lf 532511) (lf 1117012562409242714) (lf 532511) (lf 532511)) (lf 16711950489) (lf 3195205) (lf 1117015860944044072)) (node (node (lf 8707709976289488486540) (lf 855785096081817648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1892455) (lf 3408255) (lf 1035922479409578028)) (node (lf 5570601027) (lf 13651140118577370775602) (lf 123152416636939) (lf 9150485882748046737466))) (node (node (node (lf 10403094675) (lf 8043735291414593568844) (lf 10403094675) (lf 10403094675)) (lf 53331750395977) (lf 3178761) (lf 954857684640038952)) (node (node (lf 2751766563) (lf 1117019159479009382) (lf 2751766563) (lf 2751766563)) (lf 9224371956382669815962) (lf 3424597) (lf 1026915279751790636)) (node (lf 1466419) (lf 66527500754985) (lf 1008900880973791239) (lf 954873077803057206)) (node (lf 97926090784102505085681668) (lf 2007253) (lf 1008889885857480728) (lf 1117002666804314176))))) (node (node (node (node (node (lf 155659) (lf 1035940071326974016) (lf 155659) (lf 155659)) (lf 117111747322053) (lf 8523800679) (lf 774702703086764056)) (node (node (lf 12013756563) (lf 9150539935839179931724) (lf 12013756563) (lf 12013756563)) (lf 6107603027) (lf 3326217) (lf 4295409704)) (node (node (lf 6778363941) (lf 101165002874900) (lf 6778363941) (lf 6778363941)) (lf 761947) (lf 3391835) (lf 918828887084367916)) (node (lf 12550824099) (lf 66527500509225) (lf 1116987273641295883) (lf 1117002666804314166))) (node (node (node (lf 10000343173) (lf 1117015860944044096) (lf 10000343173) (lf 10000343173)) (lf 15503777987) (lf 1007723) (lf 837753097870065688)) (node (node (lf 10201784466) (lf 8265123246295321624660) (lf 10201784466) (lf 10201784466)) (lf 1531274456545656852) (lf 3309867) (lf 125351036977192)) (node (node (lf 57727112241189) (lf 855785093397463048) (lf 57727112241189) (lf 57727112241189)) (lf 15101321435) (lf 3441003) (lf 9371846803936382615596)) (node (lf 32439015923739) (lf 1941709) (lf 116553870213131) (lf 1035947767908483126))) (node (node (node (lf 79791760605864921497911300) (lf 8486421118188385828936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 120410282221763) (lf 2007277) (lf 8486403077401597247512)) (node (node (lf 761883) (lf 1144030862041235540) (lf 761883) (lf 761883)) (lf 1843353) (lf 3359035) (lf 1117004865827602472)) (node (node (lf 26941055131685) (lf 828753601907441700) (lf 26941055131685) (lf 26941055131685)) (lf 1035953273856082082) (lf 3187075) (lf 981879283881033772)) (node (lf 12685099180) (lf 17181802672) (lf 1144026463994478603) (lf 1008908577555349562))) (node (node (node (lf 112161729912964) (lf 1008916274808094792) (lf 112161729912964) (lf 112161729912964)) (lf 1062970472097464516) (lf 17249018081) (lf 9150593950447406153752)) (node (node (lf 6510092313) (lf 9371972933313251541088) (lf 6510092313) (lf 6510092313)) (lf 51133398278171) (lf 3440973) (lf 1144039658134208552)) (node (node (lf 1564849) (lf 108864000032838) (lf 1564849) (lf 1564849)) (lf 108203214755541699262988326) (lf 83567178874891) (lf 900822184887795766)) (node (lf 14161584323) (lf 2023651) (lf 1117018059967332363) (lf 8486511182484352008250)))) (node (node (node (node (lf 1204357) (lf 981901273039798336) (lf 1204357) (lf 1204357)) (lf 125907571875973) (lf 16712130791) (lf 8412490000317058220056)) (node (node (lf 204821) (lf 8486511192379956658252) (lf 204821) (lf 204821)) (lf 14295916739) (lf 3162391) (lf 125351036895272)) (node (node (lf 125905692565637) (lf 1130514567479771162) (lf 125905692565637) (lf 125905692565637)) (lf 6241820749) (lf 3539291) (lf 1035922479140831276)) (node (lf 20669939732) (lf 109412288176133265261609002) (lf 116553870131211) (lf 1026932871938015286))) (node (node (node (lf 11074117765) (lf 1117018059967332416) (lf 11074117765) (lf 11074117765)) (lf 57729259987013) (lf 2056411) (lf 9150422813661565763608)) (node (node (lf 1677910025) (lf 9371927890719907987540) (lf 1677910025) (lf 1677910025)) (lf 1827015) (lf 3506477) (lf 918844280247222312)) (node (node (lf 57727649128485) (lf 6272631652368769122316) (lf 57727649128485) (lf 57727649128485)) (lf 139653010940122) (lf 3482023) (lf 8486421102795223040044)) (node (lf 11585104749883086422042) (lf 15906480301) (lf 126450682822667) (lf 123152416636982))) (node (node (node (lf 13422895236) (lf 8265096218100487585864) (lf 13422895236) (lf 13422895236)) (lf 14631395522) (lf 14093884496544902529118) (lf 7822338305145354944536)) (node (node (lf 1279072873453092876) (lf 1008926170412744794) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 15101239497) (lf 3506491) (lf 1035944469373550632)) (node (node (lf 11068532857727317475340) (lf 882806693175001126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13134550210374361710628) (lf 3416479) (lf 1008900881645305900)) (node (lf 69823350956087) (lf 974899) (lf 116555346771979) (lf 7527172404258653405242))) (node (node (node (lf 401425) (lf 1026930673317609544) (lf 401425) (lf 401425)) (lf 1062970472097415308) (lf 3260675) (lf 9150620972045170425880)) (node (node (lf 11208532131) (lf 1117015860944126048) (lf 11208532131) (lf 11208532131)) (lf 104576584825608357357895706) (lf 3178833) (lf 136347495776296)) (node (node (lf 1958059) (lf 909834883848290372) (lf 1958059) (lf 1958059)) (lf 1108012517094375590) (lf 4295294987) (lf 116553870213174)) (node (lf 15235375299) (lf 2056403) (lf 136347495776267) (lf 918844280247222336)))) (node (node (node (node (lf 1597587) (lf 116555346772032) (lf 1597587) (lf 1597587)) (lf 125908377182341) (lf 2023655) (lf 83567179120664)) (node (node (lf 696341) (lf 1026932872340865100) (lf 696341) (lf 696341)) (lf 1728659) (lf 3391773) (lf 139646432886824)) (node (node (lf 1026915284114751620) (lf 134702523793446) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14832853205) (lf 3391845) (lf 7527172396562072010796)) (node (lf 11437512784544503578646) (lf 1941613) (lf 102258876825611) (lf 1008922871206674486))) (node (node (node (lf 13221798021) (lf 1144040757645852736) (lf 13221798021) (lf 13221798021)) (lf 57729259970569) (lf 893021) (lf 1026904284635594776)) (node (node (lf 1269787) (lf 9150593983432754987092) (lf 1269787) (lf 1269787)) (lf 16577716423) (lf 3424565) (lf 1026930672914726952)) (node (node (lf 58826892337187) (lf 828747003763834900) (lf 58826892337187) (lf 58826892337187)) (lf 6913040483) (lf 3252619) (lf 8265096202707324796972)) (node (lf 105015911276715) (lf 17114718439) (lf 1035937872303685643) (lf 125351439925302))) (node (node (node (lf 352267) (lf 9150539933640156676168) (lf 352267) (lf 352267)) (lf 59928820162629) (lf 9445881521099734106302) (lf 954846691000483864)) (node (node (lf 6375596059) (lf 1026940568922259546) (lf 6375596059) (lf 6375596059)) (lf 16711852185) (lf 3440961) (lf 1117012562409111592)) (node (node (lf 95119232770189) (lf 999900283486847014) (lf 95119232770189) (lf 95119232770189)) (lf 1099008066820260004) (lf 3539325) (lf 1026915280154820652)) (node (lf 17047216314) (lf 811091) (lf 1117012562409111563) (lf 8412616119798322495546))) (node (node (node (lf 5570207763) (lf 9150620998433449492552) (lf 5570207763) (lf 5570207763)) (lf 5302214727) (lf 3449251) (lf 94561624227880)) (node (node (lf 12013887651) (lf 9371981942711529554020) (lf 12013887651) (lf 12013887651)) (lf 9224371956933029675210) (lf 3342675) (lf 900814488306368556)) (node (lf 1450033) (lf 57731273498697) (lf 136347495235595) (lf 136347495432246)) (node (lf 55530505183301) (lf 9224480056518695862450) (lf 900803493189976088) (lf 1026930672914726976)))) (node (node (node (node (lf 4630585349) (lf 1117012562409111616) (lf 4630585349) (lf 4630585349)) (lf 8412670172896167501956) (lf 25233924214) (lf 1008889885857595416)) (node (node (lf 116558434312338) (lf 9371981929517390020684) (lf 116558434312338) (lf 116558434312338)) (lf 46734814781461) (lf 3309861) (lf 109955995140136)) (node (node (lf 10847144904496058220550) (lf 828752500516749320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14832804045) (lf 3539301) (lf 8412616112101741101100)) (node (lf 16644513944) (lf 7315693645) (lf 102261695397899) (lf 1117009263874179126))) (node (node (node (lf 581639) (lf 7822338331533634011208) (lf 581639) (lf 581639)) (lf 1663051) (lf 2105589) (lf 7527172385566955733016)) (node (node (lf 14631002258) (lf 9150611997831264501844) (lf 14631002258) (lf 14631002258)) (lf 2040021) (lf 3359031) (lf 1144024264971190312)) (node (node (lf 11611234467) (lf 855785094336987158) (lf 11611234467) (lf 11611234467)) (lf 15369789635) (lf 3449251) (lf 9150539918246993887276)) (node (lf 9224227824150619963546) (lf 140753462198448) (lf 1026932871938015243) (lf 136347495776310))) (node (node (node (lf 112711552835717) (lf 981894677043822664) (lf 112711552835717) (lf 112711552835717)) (lf 100344827939109294114947084) (lf 17249067257) (lf 9150566928849641881624)) (node (node (lf 532505) (lf 1144034160576118874) (lf 532505) (lf 532505)) (lf 16711753881) (lf 3162439) (lf 1144037459110920232)) (node (node (lf 8707709974640019669132) (lf 101166881767472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 61029942616103) (lf 3539327) (lf 1116987273641803820)) (node (lf 5033746499) (lf 2023669) (lf 1117015860944044043) (lf 9371846811632964010042))) (node (node (node (lf 12013707411) (lf 8265096220299510841420) (lf 12013707411) (lf 12013707411)) (lf 101553310987325458780586000) (lf 3211529) (lf 1008900880973791272)) (node (node (lf 6778298403) (lf 1144040757645885542) (lf 6778298403) (lf 6778298403)) (lf 1810525) (lf 3473749) (lf 94565113970732)) (node (lf 450611) (lf 57731273269289) (lf 1008900880973791243) (lf 1008916274136809526)) (node (lf 97926681115943860034904068) (lf 2023543) (lf 1035911484024356888) (lf 1144024264971190336))))) (node (node (node (node (node (lf 548875) (lf 112157300195392) (lf 548875) (lf 548875)) (lf 125907840344261) (lf 8523800631) (lf 7379472332187444281368)) (node (node (lf 14161240211) (lf 9371900864724097204300) (lf 14161240211) (lf 14161240211)) (lf 12470404363979179180050) (lf 3211535) (lf 109955995058216)) (node (node (lf 6778298373) (lf 1130494776270176282) (lf 6778298373) (lf 6778298373)) (lf 6510321749) (lf 3440987) (lf 954857684640202796)) (node (lf 12550824083) (lf 61030211084331) (lf 4295409675) (lf 1144024264971190326))) (node (node (node (lf 11074084997) (lf 1144037459110920256) (lf 11074084997) (lf 11074084997)) (lf 126457260597442) (lf 1007707) (lf 7379535382582227583000)) (node (node (lf 1253401) (lf 8412697198885266473044) (lf 1253401) (lf 1253401)) (lf 117112149942421) (lf 3375405) (lf 126450682822696)) (node (node (lf 26940786663433) (lf 101164197412872) (lf 26940786663433) (lf 26940786663433)) (lf 140202833862875) (lf 3457387) (lf 7822338316140471222316)) (node (lf 11585104751532957909034) (lf 1941677) (lf 119852807749643) (lf 1117012562409111606))) (node (node (node (lf 79791760605869320014209030) (lf 918844282260521032) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 13691871426) (lf 1941725) (lf 900803495471939608)) (node (node (lf 172045) (lf 9372062998708729348180) (lf 172045) (lf 172045)) (lf 2040009) (lf 3391803) (lf 981901273039798312)) (node (node (lf 59926672416811) (lf 101166076461092) (lf 59926672416811) (lf 59926672416811)) (lf 1876069) (lf 3219847) (lf 9150566939844758159404)) (node (lf 1564735) (lf 1007735) (lf 1008922871206674443) (lf 1026922976333267002))) (node (node (node (lf 9961593097067841011718) (lf 9150593976835685220424) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 990904631520952460) (lf 2105569) (lf 9371954879332323426328)) (node (node (lf 1335331) (lf 1035951066711900256) (lf 1335331) (lf 1335331)) (lf 52232909840411) (lf 3457357) (lf 126450951569448)) (node (node (lf 1958065) (lf 1071965575314260038) (lf 1958065) (lf 1958065)) (lf 1108016365720846534) (lf 1008889885857349643) (lf 1008908577555300406)) (node (lf 15235326147) (lf 2023635) (lf 126450951569419) (lf 1008908578226700346)))) (node (node (node (node (lf 1335429) (lf 1008922871206674496) (lf 1335429) (lf 1335429)) (lf 125908377247941) (lf 2040055) (lf 774702705905336344)) (node (node (lf 5704458261) (lf 1008918473831350348) (lf 5704458261) (lf 5704458261)) (lf 14295916691) (lf 3227927) (lf 126450682740776)) (node (node (lf 94569074278532) (lf 1130534358689366042) (lf 94569074278532) (lf 94569074278532)) (lf 761941) (lf 3318163) (lf 94565114052652)) (node (lf 169328146415636) (lf 109412288176133265261412394) (lf 119852807667723) (lf 112157300195382))) (node (node (node (lf 13221601413) (lf 1144039658134208576) (lf 13221601413) (lf 13221601413)) (lf 44535120453641) (lf 2056379) (lf 900803493190172696)) (node (node (lf 1677893641) (lf 8412724220483030745172) (lf 1677893641) (lf 1677893641)) (lf 1826967) (lf 3522861) (lf 954873077803057192)) (node (node (lf 57727112224777) (lf 7453223273088327909388) (lf 57727112224777) (lf 57727112224777)) (lf 6510338129) (lf 3359091) (lf 918828889097732140)) (node (lf 105016045559987) (lf 1957999) (lf 7114063883) (lf 1117015860944044086))) (node (node (node (lf 109961364447364) (lf 8412670170690432434248) (lf 109961364447364) (lf 109961364447364)) (lf 1679437) (lf 14093884496544902529086) (lf 9150503878454858579992)) (node (node (lf 253975) (lf 9150593986731289870426) (lf 253975) (lf 253975)) (lf 16711950549) (lf 3522875) (lf 116555346772008)) (node (node (lf 11068532859376786243596) (lf 891813892429758502) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 13134568224772871192612) (lf 3441021) (lf 9150593961442522431532)) (node (lf 69823350956063) (lf 1007715) (lf 1117009263874179083) (lf 7822320309438543102010))) (node (node (node (lf 663569) (lf 9150611991234194735176) (lf 663569) (lf 663569)) (lf 5436465227) (lf 3293443) (lf 1116976278525526040)) (node (node (lf 11476967587) (lf 1144037459111002208) (lf 11476967587) (lf 11476967587)) (lf 104576584816600607743361050) (lf 3244369) (lf 139646433312808)) (node (node (lf 1564839) (lf 999906876395864132) (lf 1564839) (lf 1564839)) (lf 1108016365720617126) (lf 123151745089547) (lf 123151745286198)) (node (lf 1613893) (lf 1859795) (lf 1144050653250650123) (lf 954873077803057216)))) (node (node (node (node (lf 1597603) (lf 1117009263874179136) (lf 1597603) (lf 1597603)) (lf 8412670172896167502018) (lf 2039929) (lf 900803493190090776)) (node (node (lf 117108257235091) (lf 9150611993433217990732) (lf 117108257235091) (lf 117108257235091)) (lf 14698569923) (lf 3440925) (lf 900822184887795752)) (node (node (lf 125355869642884) (lf 138001058676774) (lf 125355869642884) (lf 125355869642884)) (lf 14832853197) (lf 3424613) (lf 7822320301741961707564)) (node (lf 11437512780695877238806) (lf 7315742821) (lf 954865381221548043) (lf 1026937269984591926))) (node (node (node (lf 73735) (lf 136347495776320) (lf 73735) (lf 73735)) (lf 110514274869385) (lf 208915397443676) (lf 83569997774872)) (node (node (lf 6107389979) (lf 9371954912317672259668) (lf 6107389979) (lf 6107389979)) (lf 1108007568218308758) (lf 3473717) (lf 1035937872303685672)) (node (node (lf 58827831877675) (lf 828753600833699860) (lf 58827831877675) (lf 58827831877675)) (lf 7181475939) (lf 3375481) (lf 8412670155297269645356)) (node (lf 105015911276699) (lf 1958119) (lf 109958276907019) (lf 1117018059967332406))) (node (node (node (lf 614411) (lf 8265123239698251857992) (lf 614411) (lf 614411)) (lf 44535388872717) (lf 9445881521099733975230) (lf 9150539907251877609496)) (node (node (lf 4228112407) (lf 9150612001129799385178) (lf 4228112407) (lf 4228112407)) (lf 16711950537) (lf 3522881) (lf 1026943867054456872)) (node (node (lf 97318390243469) (lf 101166210678822) (lf 97318390243469) (lf 97318390243469)) (lf 9003074083391570215076) (lf 3359103) (lf 9150611975841031946284)) (node (lf 175926223028272) (lf 811059) (lf 1026943867054456843) (lf 8486403096093294919738))) (node (node (node (lf 1812127763) (lf 1117002666804592712) (lf 1812127763) (lf 1812127763)) (lf 6375989323) (lf 3547567) (lf 900814488306286632)) (node (node (lf 15235113123) (lf 1117018059967381604) (lf 15235113123) (lf 15235113123)) (lf 9224371956933029675162) (lf 3375445) (lf 954857684640120876)) (node (lf 35737416605737) (lf 57731273498665) (lf 94562295316491) (lf 139646432968758)) (node (lf 55531042054213) (lf 2040053) (lf 918817891967893528) (lf 1035937872303685696)))) (node (node (node (node (lf 2483200005) (lf 1026943867054456896) (lf 2483200005) (lf 2483200005)) (lf 1630279) (lf 25233924200) (lf 1026904284635512856)) (node (node (lf 116558232961156) (lf 1117004865827848268) (lf 116558232961156) (lf 116558232961156)) (lf 1531274456545771588) (lf 3309863) (lf 116553870213160)) (node (node (lf 15436406946) (lf 738665112659066888) (lf 15436406946) (lf 15436406946)) (lf 1826911) (lf 3457383) (lf 8486403088396713525292)) (node (lf 16644513944) (lf 7315693613) (lf 1116994970222805003) (lf 1144030862041055286))) (node (node (node (lf 1122313) (lf 8043699260418551283784) (lf 1122313) (lf 1122313)) (lf 58829174317131) (lf 2105581) (lf 8043681219631762702360)) (node (node (lf 14631256219) (lf 9371972926716181774420) (lf 14631256219) (lf 14631256219)) (lf 1745049) (lf 3408183) (lf 954875276826345512)) (node (node (lf 12550774955) (lf 828753601236353050) (lf 12550774955) (lf 12550774955)) (lf 15369789603) (lf 3473785) (lf 9371900847131911159852)) (node (lf 9224218816401005428890) (lf 15973843120) (lf 1035940071326973963) (lf 1144050653250650166))) (node (node (node (lf 11543879812) (lf 9150566955237920948296) (lf 11543879812) (lf 11543879812)) (lf 100344827939107644646129676) (lf 2105599) (lf 8412724187497681911832)) (node (node (lf 794649) (lf 8486529217773582450784) (lf 794649) (lf 794649)) (lf 1117015867118911640) (lf 3227975) (lf 1035953265466703912)) (node (node (lf 8707709976289488437388) (lf 891817192172601406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 57731273252903) (lf 83565568262155) (lf 1144008871808679980)) (node (lf 5570617411) (lf 2007251) (lf 1144037459110920203) (lf 8265096210403906191418))) (node (node (node (lf 14161191059) (lf 8412670172889455689804) (lf 14161191059) (lf 14161191059)) (lf 12396644407632502292496) (lf 3227913) (lf 1026915279751708712)) (node (node (lf 3020234789) (lf 1144050653250650218) (lf 3020234789) (lf 3020234789)) (lf 6510321755) (lf 3490133) (lf 1116987273641377836)) (node (lf 483379) (lf 66527500738633) (lf 1026915279751708683) (lf 1026930672914726966)) (node (lf 125907571876035) (lf 8523817079) (lf 83569997578264) (lf 954875276826345536))))))
set_option maxRecDepth 524288 in
private def p17250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11641ee81c7089606ac50b45099446142428f89fe8b27014c02a81c314190e3e2d685d90652288c284851f0b5a17641c7831b0b7e14d402a83af1312179a1c7c38f035a179a1c7ca230a0e14ec2c98452835b288c284851f13fe1434267842b00a6015c02a83af071e0e441cd839707ae16042f081ad07f2166c512c1c308950f7e51185090a3e27fc28684cf0856014c02a83df07ce112c22b8453038e0e3c0d585e70736166c0e1858093f70c044fd4a238b5a176450a83290661164e205859312ee17a2510c53b12ed27fe1ca89fe943f02540664a1d8362112a50dc41308ad286628f84f4942f06c42cd4a1580a6015c17e83130632174c4fd85ca942713142494a118b020e6c2f345ad81c616b2507c437078e1072506c59b141705fc0d64a098752179c2f08a0780ae01544fe4a058a761492501c9e3083928060d684c90a7610721c7c05700aa0ebc1c749ff80ae01541d185e10bce27f619b838c871f0e3c2f349fb850a0bba22dc41308b527e6006810e93ef0c5c17c49eb805e018221cc439008526fe011806085e3020405d408785e2021a4d4c41308a925f61fa80f300320cf408a45598472012a2aac4b5031d154e20984610652115a2a8c31d0895153e0ec803c8a9b05fc0d345478476013a2a2c49108d906960d284788a7b05cc22945358826114a299c0d300ee262a297c99b069d079e0f0821a83cb079c0f283f48a5b1184209832908a5122e012804881ab0354245411180760442228c42308a114ae03589ea850309cc14044df8846137a293c42f1351028e06780a2890f10a42434521885215121c9c42312f9011621189be806f00dc0224043806e010a023c037008d0e462128392871f10941c7438d884a0e421c5c42507190bb6212838a85d3109c1764221884e0ba209dc055027500f601e8220889b108c22641a78852069a177c42705dd0bae21382ea835b10a40d641ab885206aa0d4c4290351113e211844e8a2f14f429944c18a7a1302288c53d0a2d138e2a6852e89b3153427144a98a9a12a224ac54d092911a629a846889af136426b44cf89b2133a25dc4d9097512be26c84ae8937136424d450b8a22142a27fc51109fd13a628884e88933144424c451f8a5a149a28cc52d0a3d139e29684e68a1f14b428c43db8ab20f6a268c5590a410a1e268828689e31344278449d8a1e1272239c52b08e5136e2a384da886f155421b454b8aa610da297c54b086d13d62a8843689e7153c21b43db8a5e0f6a143c4f5050d11ce2798286801711cc005446f88de002a236c46d001511a6234800a898710ac26149af87ee26ba1aac3f906a9116e215845a88b310ac22c4455885611520ddc42f0375114e215845288af10ac22b42f7885a0bda17cc42d05f10bd621682f486a70fe41a9435987f20d621abc3f906ad0aae1fd82aa88430fdc21041c1885e07020dec42f037906e621781b885f710b417d49f588c2112a4f9c4b7095714b425549f1875a0562276c4ed04fd27be013804893a7040c4c34439893e11ea0b2c1650781059e21c816713a527b60b183c493d708cc13e40a3806e02b4051411d88fe13ba088c111023914c62a6853107b50a061978280894b143c252413980aa04e2259c54d096527a60e581d693cf0a14180829e898f1534263415782ae11c24f2c08d012a195220dc41b13c710dc29c854d0a9527861ff841a8a0b153428249df8806106c0c9812903ad277624784a293b705d41d783bc8a7714f429d44f98a9a13e24ecc17f0319275e0bf818a93930cd42abc373130d15160c181d1035112862ac8557139110ee076810e887310e421d83c4890f05fc2a240678276019c24384a088ff14d423f498b8072028a2a2c18b137206a2262c5590989148e0c589c7083512ce259818a88f30f6c21b898b0a5d114623c845089bf11e44e444898912019a26ec53509bd123e29a848e891b1514246448b8072122a24fc54509b9121e2a38486891701dc235c067091211ac24780a288e300b402f41178a9a148a088c49f00ce11c4245400f8222003c08b49d5885e10b405f49d3887610e41dd49d1802e043a4e7c405139b113c23cc55708f215262a4843692fb0ffc4be44c388be0ed422a447788ee130a4dcc9b90989272e2008379083127261ff89bc936b26d426249c78a7227162a684b288eb14ec23a84d503ad270e0ba81d6938303cc00c49bf880e114225ec559097926f621184509377155c4dcc559096126660c684b5886e266425a45338a660f6a27dc53d09f526de215840b08a9140e2ac8502936b156429b49b385d60f6c283853d0a650d161a283f4936314f425a4345802600541a249af88ba10824d6c407039a064a4d5c0f101de26824d4c1bb134f05ac4d049a583d209324d1c6bf110a0e0443f41bf885e070c0df49a1885e06fa4cfc415044d267627084918a5612424cdc4370a2e266629e854e81e703c407983f4932f0eec0b383c4932b09bc13f4993863609b24c8c43703ae152c2a684d2931f0c0c213824307320ba44c6c4370a06262e2ac85489313109c1cc8243071d261e20d834b130b14e428ac54d0a29260e21b84ab0a5a15424c0c31b089525fe213830304860bba4bec41b089e25ee29b89798ab2155a043c087017925de201841c92eb0a34147801892e710741e6818a92e310a40c181c9034d) (ReplayFast.packedGroup 6 0x108c271853913c12b1e5028a6c958b0ffc4c34ac382da05841df4ac18a72106255fc0df0c692af606f863695772ae40af4ab3854a28d651a819094df05b41de4a07801a02ea0a8c44b02a20f12500c40b08ad24be2128397125d278e15089b787b20632497c337071924b60bf8a008b3702542cd490f884624361ff8a029217278c20f4261862209822ecc4070bb124261b98a6e800701ac0014907872e2aca174c2ff05d117a61d283c4850301bc14043eb872e17a21f1c1cd00890dc6029842d00ae24344d2890b00aa24240b4890702da243c1f583e306e1104622f84108047008c02645cd88ba26da2dbc3110b7515e62db805100aa15f42eb8a070bb515ae1d383a5048e0044032406380c615e40288057074e0e8c2b5800f125d15ae1d183a70ad516f60f182aa8b6f15f408285d68af315e4031805100aa0e9c1d1800f0ad624b22c1c011048d15e60b485830af2093c0b6824703d210941ca805700aa0dac2de81ac80c715e412783a700c515fe17b83f3134115ae2b5810301fe15fa2c1c579072a015c02880550b060e8c2f18105029a12b4274825f03f207d42e682bb0b6d17060298055141515ae2b881050ad516f619c838c86e30d841b881ac8b070e9c2c14579874615e41d285bc8af30e941d3839500a201542bc81050b82281e0a684a7140d172e1bb8101073e172a55cc013001a044a076c0ed023d2ade502841c956b0cac1c74ab383f217a2558c095109d2abe14582f6955b0d0c00c4aab882a0d9a554c02f00bd2a9e1ce834894df100419a8a6f083111e60be8478954b0e744c34a8f81d22a3a550c0cf15412a8e0878356954301b42354a9f88be112a54ec0cf00e701cc4c54a9b862e09aa54cc3ef05552a5e18e828905552a5609b8970952712ec0c84a918832271c0c64a8f8242044251dc30114752a361e6818c89c314e44e28a44800b138426e8491091200144c54a8b866e0e5c1a54a8986760d52543c33506910dbe4e2819086d70dbc1f2836a950b0a244c4c31d131111361ff844c950712cc29c4a818206275a52ac17d0736295253fc3a306a529f604882a494f729240c549af839a01140eb84d70ab9120620589ae80071204270822f007a000c0214a79838606ea025c0230095151e014854687870a4c0f683f4877f0efc21f83c294ef07b41234a7589ea29ce28f82ec94e3023404a865094df14e428a834893670c142138183016e26ca208c3b50822114a536c4010831299e1ce8a6694d700940274a69866e0d2251cc3cb079a28e22dac29105ea16d415b4a6783ea0dfc1a4429d87aa0a741a74a6586760d4a130c3a100b613d4273826094c70bfc19082208a27144c26882ec94c307fc106801894bf0e7c0808177029d297619d822306d9296e044818e94b30ed41dd4a578616280a52ac409067211e2261c4110985294e0e889bc94a305d40a74a4f820a063a526c4ff053d24d61d7844e925324d406189289497063425d85430839292628784b6948f05f4046818c948b05f40c64a43820a261a1c9c1d10725166e2cd8436948312d44eb4a3f8a7227144eb4a3d866e0d2a51dc285054128e61508a37831a28d625d85008717147c1c54a3394320e2a518c42909c526f621489bc945b100c5164a15942a0652516c1951457107450ac4770a8528460bf899885f30a4417c49ff93fe13ca504c3ed053d273e211839b0762273a4dec39b026e152426281a681eb03d407b83f4930b101422744a1894214da2f5c985083117a619b834e8bcf278c4bb4439887200f2235c03908d5178615c82c1043113564d884d48bb307444bb897b1379174e030815a8b970cd41a545bf8632112a2d6c4630841028603d80ba813b0284006809c835b06b42f485ad058617622dac1e9044d166e24d80cc8b271444292421d87460f1210bc21700220872282c463089513660be84bb03150fb627f854a835b06b429c859a835b06b42f081170bce0cce1cb8a0684b713e428a834907aa0a7a0d6c25b0bb2119c199859b0a72141412d85d9142a13642df83ed07460fe40d6844a87db014c02b842d07da174c10785b4835b0ccc2cd8539098e141412d85d909b216fc2e581ad0bd6108c2c98a1109c5172e50a8305061e174c50485ca941b0a2c15541ab839606aa26cc3110b3614ec0d685eb0846136427943ed80a6015c1f6842d0556174c2dac9fb0b9513661cc85e684b7166c29c85050666136412d85cb092a0c1c0298051143d096e0d685eb00a6015c0288a2b141a0ba42e98315055607bc105820f0b6a16fc13d825a94570bf417f83090ba616fc504c28b1313083c155458182fa07340ca438d89ea147c1c644a789a2129a199c98906660c3c2e54333835a17ac1ff841d13120c442df8a2b0ba60fec21682fd086a015c02880550a7212a42638117141228b422585930b02053407c85e7140e0e342f08333145f083c1ab4a2d93120c2c23385d894570c144c44a298992289e4d889d894470cfc00c4a178892110c1dd42e986420ba2506c05300ae0a0c14582ef0ba5150627f85410839141e142850713ff13ec15049898112014c028859b0a721254066459b835a17ac284c3ff0839116629c841c835b117c0d643df867e0cf400c438f85220bda0d6c5e70a1216b42ec838f0ba60c4c1938a230a1a133c215805300aa0f7c0d682f708a6)) (q (ReplayFast.packedGroup 6 0x2b7e5ae84250822117c11e887f117222f41888ade94eb0ebc53a4a5196ba1094208845f12020cdc52883110f920ebc22d81c7168e2642528c72711021e24481c1050812155a480cb5d084a21fc45c879706221024501478f88120dcc20d4513875e144a08ac10502fa102c528818a80cb2d3c5c48b5f012a0c3c11e8065022a07e45868a450dfa1cbe02d8b74822b01945af878f0e5e291408284bb048e10dc00b80150022045404f890280cb2d7c3aa88950f6a016c52284bb048e10dc00a801100ca027c48044e583f2016c2724b89969e13ac11e8b81171129ce53984b695c32b841764b8d9362063a528ca51096d2e265ae8425061e117c21b854b097613a45b28095061e2e245c5805b04be07cc5c68a450ee12e360718a450f6e1dfc16b87aa9717291437d4b89948a1e325c0c095061e13e256fc33909ea102c528c51f08a60ebc17644eb969e160c2758b4f061e2d5418888870e4e2d4452882c31109294643f8105066e10d420b83ff1346261a275cb4f0b062d3c2758a510e76220c02d88c5117604141d08423086e12bc0a78175121e2b7c4614a51969e160c5284b7981c622da528c4eb169e08f45c48b81047a2d7421284f50a3e2d9c5c584e30ab610dc2578b79020a1f241d78b8d00b629425c6c1e91102221453b8aee96f307a445e88b91022091c0f68aef16f21e5a5c5c23d0e6e1cf43e4846315c12e265ae8b81170f0ffc5c2c42514052e0e1ff8419070219ea5c0c42516ba10dc25788870e7e22fc02d81050f922dfe0a78b7d875e05d41df4b7b87322dba5bcc3af16012dde0828b7382fa062a275cb4f0b062d3c275823d16e52dd608281f9161a097c0c784e707a613d25b9cb5f012a2cb45b9805b16ea108c21b854b097613a4522825f03f21ed25bac09511f204140fc8b0d03212dce5af8895114204145b8c42315272a4c21b4b2d96be02543978755165a1d7a275cb4f0b0613aa5b7c4f50a3e2d9a2bfc441088615fa5b6c0f9151113ae5a78b6c89cb025412f84e509d613ec24d82a3143e0a0c05a82f696db02542128b5d13c52dae23384630e9e038c3884b1b9636166a5b4c10503212d761cb8b5c9547005c0088aa294a329441df4b6786720ec41764b6595c21f225b1c4630775136626c843696c305d41e24555884605f42aa4b5f96be0e7c1ce872e96bf1d541d0889496bb0e6c1cc872a96b7260c0a64b5980b6152c274825e8b07160c1238017154707b40f18aa296af0c3c5aac30b062221f2030c02d00c12d4e188888496a30c444414b4f8386282c09f8b34969b05e41e24b4b81c622d25a4c40114052c960be8b24968f05d41de4b4582061aa25a1c51b0a3a12ec27f8b31031d2d0608186aa967f05d40ac4b3d959a1eba59dc37314d92ce61cc83971005278e21b854b097613fc4f14b378732280a59ac179048e056c008806096670ec45804b3187b20a8a597c399072e222a596c42303f20fb2595c399072e225a594c0f902b12c9e1d887c8964b03e40c54b2381c623ba590c80901c6224258fc33b06a62c760f18246963702d41c74b1988ce0c4c32f4b17853202e417b4b0d897212ec27f843707a20a8a418c90910612c2e41580e311c12ba647b8adb812a13e251cc39915d10fb61f682a489f328e427c4abb812a27fa0f4c1e9048d282e505817302f20efa512c15706b1282e56181c3141606e40de8187017924b60bc892d02160562505cac3062e070c2bf80b9048a281e0bc892d02b203c40dc8173077d26d62128337072e266c1a5499f82fa2a0a49ac173078124b60bc801900ba056a3e4c425066e0e5c53a45c78b4a038c2e347c786761b7e20a83f48cbf10bc51245bd870a0de436f415181c6054209ec0ef063a2c2c15f8161051204f40b5455d95ce10720b5c019013616f20b0c31d04220174136415181ba197a07bc2bf013503d60f1824c80f70c741028b0d00f60aaa077c28b063a0bdc077807b02c20aac0b6820f04c60f042218aba81df0c7421683fb05160bdc09f8a0702d605a405a8245026608f400c8b0d01ee03bc07a8a2f07fa267c0a8846708c61f2449787c715b61f8c43088e311ca26d450581cb06f2133c46f855d126a0daa3e3c92f0f8e24bc071882c8f931f2441188ed0fce238443288ef06fe26d23e4c7c901c620da0a8c31d07f610b40a847c7925a038c3e34b15905a2c4e07188e28f9324b43e480e30fcd2c4641b80e311d9286e22f8a1a961f11745004b0d863a081415582d301352c2e00a824c961302240c64b07838e064a582c3f708ca112a4fec39713f92c0e1c086ee9603101c0e6844e95ff109419c84010a622b0257ec42914212bee18d8ad4936b072c4f089b50a9905ae0b6816b08b52be60f681e306a52bde0e68a451376113a57ac20714c913e620e8539138a13e44f14af39506107a283c50715c92bc6165809c931b26345724aef881a0d9a575c2cb15d52bb629289b103212bae0f58015081e029415b4ae986720e32573c36f0a712b961428a6295c700640c38295852a0fd2570c3af07752b7e23183c493a70e044e94add81c622ca56dc92f103d14161fb850495b300440894ad781c622ba56ac467066126e650589b913ad1286250841c87230ce41d8839089c313844bb4ad3821a0d5a568c3d703192b3e4d8818c959b13cc565c9b114890e36212838c9593) (ReplayFast.packedGroup 6 0x24c216bc3af077d06c60d8842500ca0e9c1d28145074611241ca823d077a0f9c08284a7074a22143ff8337084a0e9435f8105074a0e540bb89c30a3a10dc1a58b5507060b5c41e43e7884a0e940f483a3074e11241ca823d0e7e1c9c39e831109c624bc3e48a17097e04cc1d78aef06d60fc408c86f7037205f42038b06877b1cdc408842510fe0c442a484d10a2603fc36541b1828a019421283a507460e5411e81b1077a04141f384a78622016c27a87c909562dfa1f3c1b1110e0ffc1b7c105066e261c1bf883d170a2d5416c841d0c9a14e4046836e877b0e541d383a3074a06c4212873f0e4e0c442718539170506c645f887f07fe0c445c2414580ca0e941d183a7088e111421f8395047a06c40db81451702227c47b83bd0eb906de217840b1402091c53b81eb05ee06dc1fa41b180ca08f40a283a507460e9c223839503610ef618784e483630c3c0d88095077a04141f38b7111410f9e04a830f0e5d0ef61878b2c83630c3c44a88f90eaa016c2118b1a829328dc152414580ca0e5404a830f084a278a032c42f00ca0c5c0a4845f036201940a4814508222d3c1de873b117623043cd810516e6172c25b43bd862e117c1ee83af082210bc1de82a1847a0a841f3839b094e22e42ab88bc894f0e6c19b810505da164c253455786720bb4510852487cf1cdc39e8739072e0cdc59d8a0505d90a863ce86f70f2e1e641b9839b066e04142008986828b0524032831708be10bc0a281b187f2112c2098ab50362115a0a2c14900ca2d3c11e8145062e117c21783e7077a0a8227cc3350802155a150c095061e13e41cf8b810f7a291425c84bb09fe10dc1e882a089f313e43ae43e7862e117c2bf882a828b0c3c18b83dd075e117c208842f07ce280428281af03620bdc1418145084a1f24385882914aa1dc20a2c411012a0c3c3e48145084a2e2c3a986fb09620ce41edc17d08120f6a305c8f30f6e0ce45398a4487cf0c3c3e4860a87bb117c217845b08a60f9c1ee8a1d05ed182e2128095061e2e043ab8ac90f6d0ef6500850503622ad20d9c4e30a722cea0a4c065062e2b540a48463132d05260a48b4f0366203c40b8819102a1c1c1ff84230736295a0d9c3bd02922de45a58b4f0f622b745a78065062e2c5c0d9824507361c2407c860b08861c2407c8423078a05d44e18543086e2784185884d070a1b224e1c4af09762af2384c35906aa084c511460b848a182c21185250a3e26c427a8b7306161e52305c23d08460fe42178b670a260c2c458833b15120d4c01a8291082a2702289c43709ae12ec0c583d702f60e341768133075e06e41df81c713850ef6032831715aa05240328317169e10bc11e860b08461c2423185050a2620544088707101e0e7c082830b086e1f2425784bb075e0ef40ba8abd829e031c0c845138a262af22e5c50f0b961b3a50bc737164e1ce2289c463086a0c2c45988af0e6a041419b84a70a26285a55ecadd08c6108c3d8839b09ea143c56b8105094d1ec607187348e132d3c03281490c161ec4384897d8616203a384c709102e0c5c11e881508460e6c21b84f5095e143c4088105136a0e041cd86cb020a1f241f583af03de2b841df4821949206423d8c7b1061622bc45a8735020a0ffc20e8539138a03240c847b188461c243d888bb11860e7c48647b18e120e6c4878b4a8e13108c39b873b0e7a0e5c486460b916e038c40c41b3862e10bc4be414980ca0c5c56a8b4f02920c3c11e8b81012a182c3d8842303661c24411839b0a9613d427f851f16ce208453281ef054906ce03281491702025430587b1061e08f459e8b47085e0c5c2828423012a0c3c1fc8b17048a0a44207838f03660b2c1fa833f0032084c1ac80f9032212ec21b839b15792d1e2118837073610dc2a584f5097613fc28f82a116ce0f644198b6d031d2cf65a787110596037c30247b19076209c06f82cb0c75182e04a842f169e019418b8b81061e08f43d880e30c162cf4282838f03660b2c0a2866381ba198a59ec42311da0e6c59e4b23948a1eba305c74f0596037430547b1812a0c3c07188ef0ea210941cd8437097629143d8497d840e0d4c1f883f9040e09b41a9835907de0f94016897c95c309b40ba8059029d2b7e27c83070e9a1eb4541c105133f267c4bb455595061072253c337072e0fac0f7826d07760f1402c83af02ea0bb4253814e829301945a78149012a0c3c5c08adf10561c3c082839f0ee6155441c4adf862e2b7c5708105073e2b5404a8191061e12ec21b842316452b863ae846301c60cc43a64adf91ee118c2bfc0e3066223820a4cb4f00ca0c3c11e8b810292109404a830f062e2b7c2bf839b13c515fe38580e306621d220a4c92f0f9204cc1d783bb084a0c3c1cb84f30a220c5c2bf8b6b016a04142cd83eb00b207bc1364145884a0c3c1cd8437093613cc4d88095032206341eb838d026605240a28a1f132202d40e381c095bf119c2318b14959329141cd84b494a30dfc56444eb861e08f45b241158816114a032cb4f09d6117c2c18065022a1cec441879b16be22ec082805b16e612dc2558b61029d045622f823d16ba045440887070eda04140be8ae1096e062a08acb5d08be08f45288adf022a2c361888b0c95c30cdc28f8ae0961b10943e484f3075e26c4229840b0f3a2ddc39e4115866e1c9c3c481151109))) (q (q (ReplayFast.packedGroup 6 0x194145831505ee0464102845300f60c5456a830b0e9221842aa80ff0dad155639283c907ae1552392c30b086a08f4392837911be104447283ff083a14e42a1811713862df41764725861610d420f8543138605dc36b4453862a2b54229464d90420faa274c515138a13461f5864d0321114e2688337086a0c441858729020a0aec420837f04bf261c1e68af2840b0464032820505160c5417b807b074a097c12e8453062a08f43e483af07ba109427483bd06fe24343fe44e98e2629443814453884a1fd4279853b139620a4208890d105d09761cb825c84bf0e9418a8425047a097c27989b10a76114c3e483af07ba243c4b9841f020a0dfc3924453862a2b5421284f30a76280c4bb8453080210443d94453921e06da12fc315072e0e6c0718ad50e91081608c823d00ca1094145831505ee02d45ae8ad5040a097c19b87c9075e13a422f845307fa280a274c4f30a220aec486880b14ce1ff212fc8030e16152c02d849909d2097a102cb5d00ca1094279854b136214ec24c84e9040a038c4b98977020a1be2355c90f12e604143a8420585160c5417b80b5047a038c44586ab0e9101ee1d2820500f60aac015826c8d57016c12fc25f019a19360f780890555046608c8065062a2c5c12283a7038604fc503450782fa2bca08cc3a700ca0c541fd865f08be2c64145842502322cac2ab8507105a13cc4d88511168a0fac0f78775055605f452d455786220c2c44845079656070c11e80e3084a23c447187af125e13640e6813301f22cfc4c8436791e22d9c474411980ca0fec1d38b190232155c0328425074e0c541fd865f02322ce422f890d084a20bc3bb84f302fa26c45a0818a823307a41d38065062a0fec32f845f163208f41b381ed09a2141c185811889cb01b4547411987fe0c443c5888d02fa07340648af7031a0ebc4e2811889a30c2c2684367874e01941fd8b1906ce13922e5c397121d13961d38065062a0fec32f845f0386109411e84e509e614ec2e5892f02662cd22e5c9770f71155e1858311100114765a089b507021aaa268c31111150d9e1ff842501c62cbc50141ed86160c4444941b781c623920d8c315051600d401882aa80cb01940d881b7074a172a0dbc1b1074a06dc0f68065115222ec1828a0b0e7604141cf88a9084e13643cd42a1839a26420f6c06503620e9428e83670a3a06c415081b700ca269412681ed09a20edc57744d188c613442b5823d0aae0ebc3268a01038e10943e488110e6e1b2c1cd872f82ee2642326c7c9117e204445c87970e6e07344e74557874a2d8a28ec51d03610bbe1cc839710fd046625f819302320daa150c1b700ca0bbc15088170c9a06dc3b6841110260ce4201806510220e5c1b982490a3a290c38342a180ca193417781b700ca092428e824915f6117c2088249074a08f422d83af0aae0a822b5c305061622922abc2fd0f922b5a23ac475083113ae1d184ea85df0194177856b0aad1bde1d1833b06a6080412646c7956e2d9a2b5c3a300ca15fa2abc3a315f2092a177c06509a206dc032856b05de206440b880f07fe06dc032880d05fe0e5c5c242ef872e10942ab86c7047a0c141cb84250a96142c27989b114060f2c1e682ef01820632363c397084a2294456830b0d8d17ae1cb85eb14d11b1e1ff84f30a7610641c086c68ad701940db8249074a109445388bf117a22bc17f890d0736282c39b45579156231c45a832105fe15244bc83e30f3913ae275860a8a0f0e5c5b38373158d06de032864d00ca26942b581b115f601940db84110aae06c428e85070dee1cbc47d87bd11b61d7419a8409084e0a141cf84788e5f01942ab81b10a3a1bdc04a8ade8e130e7c27146f78a0e2ba2326c60b0a3a092228dca4d0a35182e1d183668aaf155c1d180650b9706c42bfc51d06cd155e03289a50aae15ae575824c8aaf06dc0d8851d082208f422d83af061e1f2404a8b810c160e6c3ab445b83a6116a28ec3a51415144e4cd8a68836f01940db83a50491141e1808307119913ae1fc84670cbe0c6c12444e587320e5c44c44a7850a28221f3c17d0a6211621b7c301061a0c1c44441b780ca0dbc1b381b7061e01941b78095094e108c04a830f047a13441f38b0a89a32bec12443e787ce1d14283874c894f237447c875f084e0f9e082839f15250dbe0328a0b049106de0d88a0b00ca06dc1b3caa3049906de5c081b1141601941b38afb012a0c3c11e83e716ca10944d2823d06de09340f681b7073613cc2a489b109a22d9c25383af15a20bb2253caef11a6141c46f43e7812a1094187844308c60dbc1cb892f09e6152409989b10a060f9c082818f02f6268405a89fb119e038c40e43e78e8e2b943a7436f884a238c3ab88d7073626321b3cb81061e06c4505809500ca0d9c275836e877b04144da436f884a23643ac8285073627fa1b3c095084a0c3c2318761073613cc4d88a450f7d09761cd870a836f1d0c283874883630194124414587d20fc41b34065847a01941ca843f088a111c1d383a3074a05140d88411036e097439d88bb11821e6c46181050812272212ec25d110a2c3445e425d8822240412e83110f920ebc22983fd1709097639388810f1210241b741b1828a01941d283a30ad60e9c2238395047a06c4462888316a2108c39d805b1176041427a84e704ba2b54459832f001e) (ReplayFast.packedGroup 6 0x7c61cf828c83db0c2c0dfc0e303d905761d28111838605e409f815a81cf019418a8b1705160e940f840db85160c5403d83a5104623bc47688e110ca0ffc1bf84190a72271406d82ab011206fa06dc3ff083214dc25e89790a72271428a85db048a07bc10882630032039c0ae87ad02fa2dcc58083e3135a036c070810304f204420aec33512120d341cf80f902ba1d320dfc3a5037e06440e18179027e2ca2125c28b062a0e9410781f186ce0aaa0f6c82b0e1e1fe41cf8a5083d7038c41c41bf91da23840df874c82bb070c09f815c82d70af403240ef863a093400b8015002207ac16a816a8193019415e8065019203bc0e0c31905a207b41258017002a00440f5816a81df032412480c901de01940f883a507f6117c18e865f0c1608f41a481c116290a3608284d883e3019418e80ef0192109411e828f072e0a340e1813f023203d41558089069213cc2a489b10a060ff459183bd0642298c17483cb016a07c4228428d88b60a34126445b81ea0c741d282ab04da00ac02f43fd948a1e9a1eec10502061a0a147c0c900ca0a3c09f8119063a03d415583a502c2093400a80f6877b23c4071883a86930c2c18288ce851f03bc064860b162906fe1ff81050ab906de1bf869c82330fcc14780bd037d03be064824900ca07b4032831d074a03bc19b839701920fec08c845f0822197c0db823d03831f241d7845a836f0c1418587410f42240c4654119863a0cdc1cb8425047a04641c6854b0f9204cc28583af036e070c07a83bf02ea070428e83ff13a61a8c350832105d2137c05a81f1838e06f20e0c1f11322071c0e041b78232172c0db80e30e260ef415d837f0ff907061f9828f017a07020f8c4f313620aac0448a8d140506de1cb842509e614ec4d886aa82330cdc1cb8305061623441ff89d30da503be064824900ca0fec1d2831d0232197c233845f01de04fc0f881b701ea0ffc22c828904bb271424a831d04da0aac02c8089031a03340bd80b5037d07c61d2831d07f6197c22f846702c2070c10786f704da28940ac80f9021625d4155808903e20ffc2ae41f183e2064425d854301c6128a0f8c6dd11d60dec0c889c714d903be11e8435060a0c2c07788c907fe083c22986c711950466032831d074a0fec2178119035f117c2258413049a115c0d783c2823301940f681190c1606dc5c3839b04ba038c3a441b7836e20ba0f6c31d15a90466032831d060a0c2c3058ad5119103be46c84eb11a103260328315019203bc0f68ad506920f741d183fb0cbe117c08c823d07fa038c404839903e10ff6212889111d22dec47843dd8746160a0f8c3fd106507b60328315048a03bc0648b170af207b411e81f1062a0e8c107828b0556022422982f707f61c44419839b06720ff41ee8555075e0f943ba82ed145e05f429280f917190ff62128b6f107507c618a820f15aa08f407181f086cf09b401580f683e3114c1d184250e9e0e6c50c81f083db0c541228b170af207b2102c30b104907b618583150746083c14582ab15aa10d40448453047a1d3c0f68aed03e323a419c82ed03e20d9a0f6c0ff0db503be0648065062a2c5c11e80ef03da09142bc83150746083c14582ab15aa022421a82f707f60ff42aa830b08a615ec29c841d07fe08122bdc453138a045c0c8857b16ce1d2c07f86d88af71d4407f86dc83e30ebc1ee41ed80ca0c5456a83a30b060e8c18a83fb047a197c08c845f03da0ffc21a831106161b1c44640ef819201940f880ef084a152c24c820f05160c54155808905ee0e8c05a80cd00b209b22bcc3a3038604fc49644d1940613cc1e68ace81df032403281f1041e114c14583150556022417b807b0736134407787030e1a272c29c89c5148a1bca268c06505160c5417b81f10192083c155808907460fec0778ad507fa13442aac42f08be287422b43fd87ca0ff451784e9883a03e457344d1873613441ff841d0a7227140718a450df11346071875081df019418a824507462c5c0e180ef1259114e1d18a6483e3019418a8ad501920e8c21281f108a6160c1d1831507f6197c08c845f084a13cc29d890d094720d4200841c88a70e8c2c183a3062a0fec32f811908be038c4878a03040b100447541f180ca0c541d183fb047a0e641cd82050e0a070c32f811908be07c4405841d100a0ec418a8b170a7214dc08b89790722261409981c703720fa415d82bf014a16d2102c39b0732019418a8ad5040a038c394420587320e8c032831507f6197c08c845f03e2038c449888d083a0ec41cc853712f22c043c541f187fe100444e411987462c7a083c33f02160d52064c0650232041c18a81f1040a0c2c56a874f104a041418580c90196064425b84ab14be1b6a1a4cad50aad081618a830b15aa238a0f8c0650232041c0f8831515aa081441280df057e18e2102c31515aa038c3a78105072e0c54145842509e626c428884d083e3019418a8107105a2b54589410780ca0a2c18a82f702320814229807b086a068c11e830b03e2041c15c881e83e30814185806505160c5417b811908a601ec21a81a3047a1554083c31515aa15e4083810503e214e420f841d16760ffc1bf8863082221a20f8c315051613a2083c337062a0a2c2bd871b06fe107c29c8515138a045c1a5834913fa03f408381ef03e20aac09c8089094606340c084688aab)) (q (ReplayFast.packedGroup 6 0x24e2240c2cb090114161d3850484d30c741078a9904d12016212839910070c4427144e7872e139a400c30b061e1f7a03dc38100f514d621589f483db006405c81ec842b0eac10a8ad283030cac29a408b8302022c0c647bd84c627aa143c0950cad002e0ed828700151eee04a884c800701ac00147b980ca0bd226fc39709bd1ece082866a86c710241b147ad839225c40eb8133167d1e9e187899884b7096c560479b876a130c208816f055a0daa03dc10300f51e661d583548f170fec216831508951cb6190844c834f07440c181a687530ea41ac4667818e199a395c95f06be252a230c4090236118233cc30f09c5199e060892a8c77040c07f86fa8a8b009c0874197830606a20c4c017002a062206dc3ab06a500ee01d882701be18ea01dc0e301ba199a01cc0390076065a06bc19701ae00e42a2407b81b60f2403d40db81b6106210cc67904321cc41bd8381070a1cb439587150877088c20a833b08a610ec1b342198cf20af416382188877083421d836c84331c541be83830e5a086439540d78326065c06b898a83c700d40f1436186c20d744b240d991ee0e7444f407381b201ca13ac27503ba00f23c4c315155d12460e484908ed30254522456b82fa1da2248c17f035111860c181c90325111e0548a9c83a7117c0e942ed872e0bb20dfc42b037d10e6187856a864b0e5c5344269875228ba133c3130649041e1d5810681ab014c06a400580720012051c269088e099a001c233003a010a000c0ad000608bc24880a30012000421c433188c20c4c19847778746160a3b4c08d14950cc619383308ebf00a40274203867a080c1a9411586020452174c2e9060e0c3442047398e7220ea3a9c37b0fed0c96192838e8e9b05fc3a1474781fe1a623a2c1330a990a5620a82948e87072c0d442198746114c10c8a888e8300d41a940818102029239fc01313f1078e0f180188e771b2408d88b08b03101c2c047398fd607243df43f587fe2854284425987ea0962399c99f0f0d1ca60e587648e4f0e840a74725902e072c3f047138496280a228c3ff08a11c3e4eb839909691c361e5829e8ddf0dec37742598f9607443ba41e587320962093c92712ba049c4ab418983120792382c7c303a21db21fac1cd03961da203fc07d00fe0fd2098c131129204ac49146f9947e2782285c50b16011bde08d89ac8da71b6c08d88e8826304a4098892086d310541b446c78cba0c0c32742ed866e0bb2355c1cd03ad1a0e0fc86828d430ca420843d387a61522341c1f71091144e0fc851283a7074c1dc84548a2707dc41f434b85b606620e0c4250606070203dc07b06950d0620a83f506822ab2155c39f055512861ff84a087d729ec1f542ab820a13cc28889b10322062c04483d70a260aaa28bc17d080e145a305c3a504d9172e1cf83970eb9160e22f8a588aff117c22a457b87021a222bcc37307021b621f3c40307cd15760fc81f7108112060cc84808aab02444f1451d860e0244549451383de0d3a285c9bb16e513ae1d2850489cf040c26844df884a144a268cb73149228f2253ca7b1479128e213842511a90e2e27a833707150d8e08d8362892b2dcc07f86e088b72d745af4459884a266c4834451883a25ec22743fd875e0c7c07a43d38a060baa1e6c31f038e2c3a10cc03513a208621e3c177135d0dbe211842511fd0d9e1d18a8885ef0e8c1aa427b86de0bda12cc285048607cc13d829f04b2139c27e434d863e104217fc2ff07420e6439d42ff91060e6c39342f785ee0c2417f887a85ef21f418188a485d320f4184884c851f07ac25d818b07a60f34501428d851a0de41bd86ae851b21441c286cc850705f4201819284bb05dc0eb424b87fe100c20087ba83db06ec0c2c185030e00620f5c543141d07062a4850312fd06fe1fc83a3153d06be0d7839907361cca0d7c75f0742228209ec28307b204f20b5c0ff031505861d48af4827b2c24155410f81e6043a08cc0ff16e5045621384a681eb117408a40ef89a20f1c1e98a4a81b7261c29c83d7096501ee1e68a7a80cb019403d81c101b5039e573841e81b7036c03d824881b7019403d831d074a0fec21781af0192019403d80ef1622019403d80db074a058407380c902d60c2c09e80f503d60c2c1d283ff023105ae032807b01b60e940b080e701922334477830507fe04f407a811984ba116206dc1190192019403d80ef02d623fc46e88ef11f2036c3af842705fe138c27981050a7226c44b9416b962205ac18582bb037d05ae1ff8423119a0c143a688e1073e280a08cc3a500f615fa073c119028225d203dc065062a2b540b5807a81b71d7c1cf88f880f70194064807b062a0fec073845f03da036c0aec3a70cbd036e588841104962d7c208831505160bdc05a815d01120aac0f780e301b5092e44788e10e9a239c082833506e6100455241ed8746197c2c140e78192019403d8315162e039c58881ed0616038c415880710720e7448741ed91de223c470842307fe0e740d8c31114050576185815d01c60334403805b0e1d057624b849b136210dc1e9818c81cf2c7407340f787460d62073c28b062a0aac07b83a303620d6203dc065062a0a2c17b83fb074a01ec209855481b720ac387839f106101ee064806505160c5417b807b162e092c06d80e704c605740f5842303da23dc3ae87bd0616) (ReplayFast.packedGroup 6 0x1321e4c0f5064e0c4c1e0c41105e10c0e1ce8397108d0bc620982f083531f540d480f506061f342158317089213aa181c7cf08620e7416187d30aaa20aa180c53904b727143b441a98fb62e043e74115861a07e412d83c90796146c55340f581ea0e9408a87cf109e160c428817f0d5e040c1bb84a710a5045607a83a5022a0c0421c83030b0606a41a6c7f101c6215a0d4c285069a1fd43fb876b012a05fc19a8409016e22540d483cd13650d3605b834d092213241c6c9b10ed10d36071877c86071f542c187d70d2e040c1bb89b50fb10c0608a83f701ea0e9418d8535038a0e9422f817907720f020d2c58310c5045608a87cf0fde212c05b81a485d72cec2088850834b212c1828855109e10c4429839716920bac1a68850822b045404c81a51702217a0d2c30106060e5c0d243038862223a176c39f072e1c820d2cadb10ed04565c087da81eb03d441f87cd107a210c42386ad072e0c0421884f313622a0207ac0f51096213c08a879b10a104561ce83030f9e1fbc218877b09e6130423086ae81eb069418680f503f20bb408a885d071a216c2c184c3074e071c38c83fd053e0f644de43fd89fa143c0828906871b045442e81f9061a1ac41bb84de85db1f4411087d881eb216414280f508220c7c4c7886c81eb2164142830d10d621b419c82ed114a03d2176c243073210c453a41a5834a20f441f828510861f3421882ed08220c7c423839710750bb64248301108621141b98401108e0e5c21941b387020dcc35b41a58862069442c884b10be144c1ce830d09e614ec27d853c834b0bb418181a5073a0ff4429885504860cdc1c681370e2e06cc1d3889e87fb0e7421888d48257090c09541b3886206ca0d2c30305da10c4427886f050a21b41cc82430382263c18f841110d6100419c81a514710bb63ea87d10f9e04560fc839d02290886121830303f20a144f384fd09ee147c28182ed07fa088246ac28503f20c3450444338862106a173c96f12da0b9c4a14431884a1fe421880e310c910c616184250866214c04a84308d072154341886e88670afc15c843291a704143214433884a1fe432380e510c910c62198425086203bc43b487f83f21fba43ac3a5132507660ec81fa8dd30e942a84319863214d22c9c377150d156618a8a0c807b09c401e425b873a096a1b6c36d0ab223cc1c188748ab30df41bb886e86db1aec37183750dd105161f883e906da05c40a245498a320d8a153c3fb00fe0a9c43f412b864a001e2c982ec800b04ac00380048373070c0dc42eb940615241e5850305d6038c2ac48d182d2056a14bc299052e0062466c02d02251fae21184290fd502ae055892491970c3c04a8a928aa30fec2a848c992ee25ec58048c38846136245fc311108522b61878b5291330eac44c810714c122a61358aa904c9229e453889707421d5a453c39f073a1cc22e5c5cb0eae0e6c47b48a5863e263a318c0df0c61225626484fb147518c616586308cb7038c32d47c5912a1f123eec7290fb9228640888a1072e2052450c07b0d3d227e2c18850913b0ce41b1489991320d4a0dbc1b707020e143fa41b7836e1a9244cc3df021a0d623b1c7690ec5208e0468822850f0234143489581ba0afc314489386161fa2405c2bf0bf50d164058345017522460bf8103094d223e187809514212236187897c82770e1c09d488b872e214a444c8af072e22ca443c81307622052411c0950c61198e5c0876c8b6b2b2c24b44578656104c22b4127824e17ea184c3090cc6208a224c4430892265a178c2f10b690e3e410842085e30abc178838e81332e044374097812e026400c428987f60a2228bc4230a2d220e1878a1e89ab09c426a402581660092253c397094d11661ce84588b370c3c2cd44d1872e13420f2c30103c916f61bf85bc90ff00c44e0430981be038c31b425b861207e412d487d8282268243dc31b0a6920ee18280b707a5197e1d6865e8b7f0fec2df4839841e114a41ac05b0622260c0a74831840e29fa033c05500cd02b649d80ad124120be201841a90570b2c16386268aab0c1c2aa48219042066a000c27100011c3610383a88a470dcc20085228ca7025404686528a7b1c3420e426d84da0c5c12680a288af14f422b46bd839207443fe42f982da05cc0dc40a181420be22bfc6bd070221c2027c4130afd009e013804e8f5310a450147a1874a119c4c045bf88ce16fa1c5c3970715156620185590f411e960bc83c08ab31e9429685590f4b0ffc20187a88ab30ed420084030f4912761d08b5889070e8402d831116b5048e0a589f30315042625a811881d32c941b34037861e0c2c45a4025804a156200dc12301d2006c01b8109093a120a39cc2f30499153e26e84ef05010016002803c89ab08ac2a7448980aa122201bc06b006d097612e84d502d5199e333892884b3096439c46a3858e0b240d04659812a205a247c0950cb111ae04680950c1104be2478446813f00cc04f412b88d60014004803c824b04944a389570246249a092c12f0256049448e412f928a04bc490434b86961082093c131024d17ee2fd80df01ba1a8a2fdc5fb01c617ca410c2cb0331202e04280ba8e530734394404d873a1c52014c02900991b7e04a8b31133107061cc81c085130a2436f47a7812a1e9a404c08d01dd201e165840d0b5b06642d640ab8156)))) (q (q (q (ReplayFast.packedGroup 6 0x12ec0388241047e0e2409a844f0322022c0e78489012611a2176c2ed0e2a0e6439042ed87360e8442342eb886213620c0c1e505da019c0c082d105d50bb60f281b7836e051c1c080e30d65051e0a38860822b0bb408a429f875a154213dca2b0505079603382b900ce0e14405406186d2058c03088d0825b0c3c55d4067825a1ddc1b380f900ce0d6c13d8509070a14e44e281e480cf04b41b380f908a607bc3bb83c506fe0e14033829f0e650dfe1bf899f0d290dfe187829f87fe142414f853907b212ca1adc99f0f3d09ee4cf868883cb2dcc3bd419588ce17a20c0c38106fe10ca096c12d00f60dfc22f8583076a1a841ca83a5030209ec25185e70f2e1ed43d5878d03ca1e8a096c19506b611140db85090a72150c4e284d708a207342508b73025a075a250c5090a6e25e41f188c904f207342a184d7097a14e44e2857116e6160414181d7019e1392228c68d070a1dfa222c42306fe0e0434386af0d7205f41cb87a6886710cc35a8a830ced10ce343837f0d190fd60b483f485f703bc32982fb13c9102e1d18831040e09b619e826c875313a41d443fd8846109447e43f582c605621e6c6ad06f621121e5c87307361c7a1e4c42509c620141cd8218878b119c1d18996878323ac1bd86dc853f150414f434d81ba038c330434581ba1d4c34e4341804e1d7c1ac432b86560dec1c28644865717d41bc85fc8403080453f40978406083c5428353067e025a193c38506f21b62183c46706070e944cb42fb884a2d22178c31308950ba61c083730616243c1cb86e6856f20a41bd86a485270a4c15b426784ce1b5a15bc6e506f623d2149c37307021baa133c37b11bd06ce2de81b30b7a0bc435a40a1862a02820e8c3970d01069e18783111345065e222843d0789060e0c1830310d9056e0ac88cd02b506562bf838506fe1b920c1c3030732210a0a3c0e30fe904ee211842511f103ae5c088b881c30c443bc40d585260d02069c185051102de25e828280ef01143fd81e9008a1fec3c280dd0c921f6c0c182d110de10c442a82b70f4d019e187830b1099011603d813700ce01dc06982b90a12099c29c8537098e01140cb80b70699034e03d87fd028e0b4417440778ed60374071861705a21df2033c07b026e07442018077083a14e429b84c7097a0384053819508a2099c0c18521034e0fd401c819301a603ac03380d50806107429c8431111a1ea4384813b13ba14ca133c7c101c61f4a0cac7fd028f038c43440e185be01de0e8807b058a01da033c5090a86135c250845104f214e4218884f0fea19e40eb8387028e03840334077880604dc17485090942114429c85370a8609e426384bd09ae0bec0c18521032a014c03b826713d203745504267816a02dc13387f085f71f0406e862685d71fd406e864285d31ff406e864a83a301ec09b87870efe1d943b5877b07fe1284187831f0f52038c1ce877d15f61de206ac18312ee17644648a2d0a72150c13c84c709ae1d0c06a89e8808b07444bc84c5008a0c7c0cb80b50f11035603680d483e302545484137826e1dac09b86bd0f8104de3ee81c90e521e1a047c15b01e6233203dc08f057a01ea04cc17d0a4501ee03d87fb011e0ae40f4407b88be023c215813700f61fd404c82e9073e070c381409980f60bac3fa407b826e01ec04c81c305da04dc03d80990386045638e839b10d902661ca845f011e10ac2a8830308be023c1ca842b0aa2210c1cc886c80f704dc04c82fb011e045403d81f106161aca0f8c0e308621c6c0f8877c822b117c1fd83a702ba0bf407181150ef90bee04c80f485d701ec34e4137826e0afc047413785d6117c047842b0c86189c09b8607074e0bec1ce863d0892154217dc07b0be904de321839f11a6275c27c84b10c8a131426181c70a9a04dc32342f186f621aa175c09901ba037c3f942e9872a0e742a887ec856f0e5c43b422186220c2c42040bb86560bc204cc2b9011f023c3f782eb0586023c3f782eb011e213c42a80990a7210c405d822110960c1444584e284430c9c57d40bb886220f41818802813325dc3bd408f811e02643f983070fea02ec3f683a50b061fdc34e810306ee26d43fc40bb8fe60c1c218839d03f202541f640998176023c04c822106560a6618b82910f71088614c8221072e217435c8095020628d451d4221861e10c427984fb01c6088214ccab110b228ec28084bb148a1dfa110c8570f7628ea05dc08f05d2088421880f5054a0134279851101760cac20880e305310a9622f83a7169903d60718860817710c418180bb0aaa0b2c07a863c85331acc2ae859310c502ee05d88408443023c5c081e981c6219a0d2c3af038e013a08ac4310f1e0692047c2c3022a1fd43fd808f03530ca457d408f811e0b14317408f8fda07e4181830f011e0a9427e850f0d421fdc1b98a86822b0b1418780dd15b61922052c39f014903d632382210c7d02ee432822110ad029608288ca813303d404c840b07ee10ac08a831705220cac20880bb05f607a412382b7002a0b2c0524115822a03d205dc0bb05320d1204cc0f501320c5c08ac32b078102660d480f50132213c41e839d10aa1fbc1888a310a720454175c0e31099045619382ea813303d418783c901320cac2088431060613cc29d81150d0621dc1b684de822b2cec42288630d6e0e0408a404d873e) (ReplayFast.packedGroup 6 0x11400d80830c2a107c29c89c5100a186401d861f07f22e0430d831d041e114c09e862115fe05fc30980ab01c6187201dc03b0be1020e06e80830036011434286f3011a03fc073408381ba006c02286630d0a00ec3b883ab02a2037c3b7403b866e0e5c081825e8043100c5b9847502420a0a00dc021008a006c01d81390806106429f85190a7227145b98a4501f20d9c0b182b90ca60ce41b18083075e291c296848e82c7271415c8a470ed217e209cc403083214e44e283a30272054622481628273208c522403b8806106429c8151027205a420184190a7227145b980f906ce00ea0b4c41705be27145b98a4501f202241348a47100a17da09cc403083214e44e28169023204e20a8c18106ce05442fd803b8806106429f8519069a0ce4041811b06c600ec0d2827a82a30d9c20184190a72271420b819f02d2041c08f815080370b0401080450806106429c89c50bf6006c5b98a45023203e4024846a8037105c0cf801b030303e4283401b86ce050c00d8107023d006e1a3822901ee251c4ab8547124e006c4b4415181ee151c09240218806011420c8539138a00840a88a711489054615c8150804306040228403083214e421283970cf200820c0c0450806106429c89c50a2a06740c08a8a833b291c31a4181820605a6522808d0be5058e0b385be80431094022882f0806106429b84bd0a72045c26389c50a2a0c945458b77004104e6522808d0c0900860108333066e1094201817d148a03f41f3803903b601d4237846d094a11cc17182e513fa124409c4161948e19a20a8c151157e207a0aec1b306d90006034800082b701ec4384149867a08020a3c30f0dbd04ee2128a32826f10bc571412788ca0d2a08ac425071503ae2148a4081a70c3422c40ab88ce057204bc3a70b7d024e21f844302b1020e1d888c880e3025448287a680cf05f40384049841603da022c04905760112030c30b15b62062024c061054a018422483a7008a105c0338899020e0034041811f012e04dc0ce804902f2049a041c09302c205a40b185d280cf018402280830892088c03340838496020c149409788ce265a041c0d3083a14dc4bc84bd01060dec1b980ab0d19020e075838117021b32033c3a702f20edc555836b068605a40ad4061808a0aec02282c1008a025c041845f026e019c08a8b5700c20dec2fd406180c20bea09bc2c9008904561d1870d040e20c42f4815704d9025e02282c100ce045407180d280c3018410c839b1135020e04183c500ce0a4c0418045059a020c1838417034e108c04b4083808a0aec04140d3856e0dcc1c086a681570734580835d0505020e033804501060a4c1e0830b027602aa041c067049604dc03380450276020c08a82e901a60ada055c1af04961c4c05586ef07f904de5ab890f026e0dec05586c307421a0209dc40b08e21c3209bc0610156226a08ac57904cd025e22d80968107223408a830f0105034e08a80d3121d04564bb854309ae23245be86aa81a7034c37d83970df9034e1cd839f0f69019e022843b00cd024e20a8a5c80cf0114033809301a60e04187830b0e6e0b343a440d3861e0c2c33d82cd0cf9024e02280930702034c08a413586160c3c4574115861e0c2c04182cd0f55024e022809315060c3c18586cb059a1b5a049c045061e0c2c04182cd0d15019e022809300ce0454201813507022b6c2b5873705a6183209ac1d10cfd019e1cd839f00ce1b84069c0ff133d024e06981150126086409a83810eaa1c2c402817d097e134c29c89df038e07342618758826b045434084250bcd045637d83810ce9034e20b819b001e07ac25d80d30806280c2128913020a1252069c0d30089024e1d285830126025e4878a030806025c34a40d3812e034c40485f081a72e041698082812f18ec147409388461094581813a810715ec3cb40678f6a0e04348406187420e643ad404581a6020c022809300ce025c1e6811507320c440304115808a1ae41bd887280c304d40304097874e025c1a2832a81c3100c2b540938126038418880d3008a0f32070c09301c2034c176813481c3034c070837b0d0d024e08a80e10802024a08ac0e106e6034c21881150efe04dc45f85e6826f0c1c0a340e181a60114070884506221e041e581358862179a070c04501a603843c084030125038638f8781150621aa069c379070a020c02280e100ce034c373868f0d82109420183990361038602281b301c20de41c283270dce1a3c360830b084a100c59b40e186f20e14542808909c21a3a069c4670746083c2f4899302ae03da055c41d079214e2049c083041e2a1404483a8810701145c0828c80e30c3c04a814880cf01140d940618d0e0dec3c0404580e207940338045067620e43cc80f900c2267c070406180e2011403383ab0406020c3bb806081070cec10a80d280c30794038804506761e6407c80671072024c0388045082e066c0f2813703aa2464033833b042a041c1d5820300321e6407c8353107210542248289054e020c15f893d00c2009c05583af0c5e142c32540d3885e034a049c4310f061de43878764808b01c40f28067082e01141d3842f038616fc0db407183ca019c0c0883906ce03e422981ef0eee01c415c82ed04420baa038c2ed08621e0c37a85890b161dac3c380e10ef20f241ff843704c2127424188350ab6)) (q (ReplayFast.packedGroup 6 0x11c4a6822b04e201bc01f82af1276033c002406b8006254c023894d045609c4037824f12aa0cbc0e74069933a111a001c953008e253401f89bf1242000c23d8025808e253424f848d09aa00944a740478f7a010a012c2ad12aa000449b803f05620092021c93300670004063402580e624ea00ec003023a067a00ac03f045208dc490895700d60024277847f008e0054098400180020b140404009849e098c0e8827c800300041648008802b055c092400980120272000c00100122bc2000c001129a002416f80b31242005400482df0166248400081be802b0074034803f00861214278895303920a044aa40018002002404f400180f224ec0048015004a253c01982df016624840008952806700fc48a89170596103c535807f12420d444ab8125046217d2012c0330012245448b81e7013e01f4012833b052900960f0822680130aec4a98009057a0afc04d4009857e254c154894d004a0a6c01f864114d6248400e800308f611f424684db03b207ec0fe894f00120d1c03d82ad0c960ac44aa8323131624ea012c22b0466253c012892081370aa44a68089007e094c12b82551266012c490823301de1922040c2b9013900fe053803f1242020449d80a9091624da040c957014e00fc49089530562151c157894f129a2554116854f09a900fe04d8933007e02b405380810185026e01f80af126e00ac0568079014e026a0e9c2ad129d072615681c9129d07461378950839f09f427784dd09a907261578001127506fe4a6823512ad030e061893e818f031c49b403788922d5c005803705fa10e421684ea831f20cc06e866d01c60b14474401f831e2d0c25c834f09fe007a0dbc423054106ce04a879c83630f7437180ff0ead016e02d803a835f284c44141a7808a2b1200dc4bb099e006a085c10d021600620a3c1f9028d0696080869281e70ad415980f2833f09bc128852a802b003400a419d8f6618420cac05d0c1504d62a584ff0a3a29f407c813483030c2c36d4169812a1b420b1c0950e79058608189b481ab07dc06a83cf07a2146c1a74151863a099200bc01715b105361cf81050846232a09ec175032904e618980aa826f04040a640998206026209ac1ef01ed048620a81368107119c0414115875e045208bc65d0486193a06ccb2b01b103f61d387a481f71d7426f875681d3276c4e640d589ea0fb4504850f05390136026884307421c72064c0c901aa22f2073c30f060a22aa06ac1f303ee225a064c1f503ee221205bc0df01ba2092045c66501c618e2041c42d05e1016e1128144809f016c393403b852a035400c4015802a086a01cc921129e08bc4a94007800e2a2a010c96712b20d7c4b5401b8e9a03044ec400b811604e4005801b17021e5200dc00b0272038c331400b880600ec02284190a6e12f429c89c5001605f428380f90036013c041876906ce1b3c46080210dee071c01c40838806011420c8539138a1da4041404f8572006e005803b0036100c02284190a72271415f876915b900ee005801b17020afc40a401f87aa0a8a005c4030076011420c853712f214e426384250036002c15f80b7003e0b1406487b101ce038c3a88701009e19e2073c403083214dc25e877701c61c043a584610cf9032620184190a72131c212839b152a2004417401f8036007c01d8403008a106429c80b704b60afc22483a501c60b1420184190a86135c29c84c70fbe048428340b78036007c005803b008a03f41fc842f08921e8415f8403083214dc4bc80e30a0e03e41b388b1016e2ccc45b40b78826074a030c0231241013e02789708017006c1628045003600ec20184190a72271415f800b0ed20114212882f01c62222005c00b0269013e1c38b008077006c16280e700360afc2018045019200ec03084190a7214dc4e289790602203440780e90e5900ee15f8403008a1ddc027803b0806204c34f8419067203ea027c3af009e071c05b80fd880600ea05bc40310261a7c20c811b016e14da064c0e70892007c18b81bf008a006c20182bf083214e429b89c512f2018406480fd089e0e4c3b1870481930c5c14880fd0192113207ec76901d10186030882681d32064074888681930c7c06482f481cf006c1628139008a223421284030832106c29c8397138a039a00fc01b058a007a07dc5490a7d035e0fa887e81170b1400d401f880603f4212801b014e011409c8b5708360e644bb85370a7e146429c89c50806141c52280f9003e0d9c5c0817d097a10942dc86bf1102045c04580fb06720f6c1b281df01ad04e615f801a81fb100c00d8045057e10945ab80fd0835048607c87ac822f220408d86be81fb2e0417740e78ed2204201cc5531189002e20184190a7227145228507003e14dc25e817d0072045c2128397066e0ccc2f580fd0cf220bc298808b060a002a01dc17d03e1006e00d803b0c4603743b940cb83de2a5a01dc01b008a100c20c8539138a03842ff803b0232183a01dc01b01c218dc2ff80450806106429b84bd0a72271401d862b0392008201dc01b01c2011420184190a72271401d87690ca900ee0e183fb0036038431b85ff008a100c20c8537097a14e44e28021007607340b0867107560c6400d8308810722ec367803b82062dca00dc045084a006c04186150be2107c29c84a90076180c1cd81771216032c07f814e8077) (ReplayFast.packedGroup 6 0x108c04583f701c602bc1cc80ac815f04e42dd40ad8116027c02980510a0a0c4c18a859b0045026e04881c30846022c02980510b5e168c1cc8463074e1e2c2cd85a48123070c045809f062e13aa045c5b10116038c2ee408b878a179405685d50626022c2e783fb0bda026c19985850a5202ac2678090811702b42ea83310bde108c04540ad8b62014c02880ad0a1a126c06e856905a2220c2e740ad80a6015c4fd82b90b9d029e4d881190ad9027e4ea837081370ccc29484af072e15d40288055026d024e4fd850d0936014444140918b82167a047ca290b81022e02980511106166c24984c50b82167c00185c3073217b2043c5a70b660cc42d4404993b20122040c1e90ff501fe15e807980160afc039c2b900d501be005806b816e022a034c0e50045018622f821c80bf02f44d5401f873a07e400f405b8772059422a404d8292005a024c04d0092009a026c2c30097002c316404981c61892020c99101d610dc0ba80f9099e1d140ac403f884e232a010c021048d00ce0b980fc805f10bc19d83f90756041c008805b0241009600586ba801b1fd43bf802f063e056c0e68025109e003438e8431061e00cc026872f0d6900ce57d80f4805f056c006871d078e1ad2012c7f5057203d2006c7f5001a002c437400d804a060c01787d5038610bc28282fd08c6056c3bf81cd080e0e9c218800c804b00bc3ea81c3074e10bc01280f4805f00bc3fa80dd0596190a017c1a300ed00ae36987ae804f009c163802e804f00bc3e2802b00661f94013836680671f4c01f82cb00661a64314802b07461f143e980410682009c48f4033809603e4024803280970e8c015404980561f4c54487e5007f0df434c40338f8a008c04a80330fd200ac3e9803f00920b2c31486990682010448d404980560eac3a38700807f1f1404e803305961fa2019c7c5006e2b6c011402b80561f8a017c00b0fd100ae34c800b0fd20b1c3e983830d321d9c27387e6804f00dc01180f9058e0b2c3e98629004e024455981ef08a61a6431480410fca0df431480230122027448d4015802a1bfa010c0030499004e08b866e80231d041aa400d81d22642001c00d062e0e94454830308ce117c009803f0022118c005836f001a110c010803700ca1ce4293817b07e2000c2e584f3136206c40c54003874a114c001835680430c5c0098559004200ac305402180260e9401081508027004c108803e80270c0c233803703de003422f84630886012410f804b007e0044104802f0066019456187390a4e06f40a281c700160574009404b842600fa010c3030886008403240498606118c14c803f0022084c104802f00920c0c22183a50a4e0bcc54d40498336012415681448093089c0ae8964807f0c5c18183a5001a110c14c802100be09aa010c2450e72061429340138b9603ec1b780130e5e0082001c00b01da00fc0cd818f0086046c001404787f21f1a021c00b0eea038c3d7403f801600f601086a88073103c1c74015834a1eda009c837105a081426f400d874a070c0098179001a29bc0ac400d801a0e9418b81c3085a004c225801502aa2a6a00ac17907c20e9449a81b88027070c006803300ba004c05c813f02f227c400a8149021500560e1813f087a0034019829902f227c402e8013010e0e942168015082a023a00ac42d062e070c275813f087a003401982990016063c0bc89f100ba066c08980ed000203c407982f90029004e0e189f707e621f414b400d8532070c1d28317085a0bcc009800d0895004e0e183e1134e29e2006c179001a091414c82f3062e070c1d28013135600640f181948027070c0af809300ba050400c400d8532091417981c3002600340c389a703d900ce1d28a9a804b0c6c58240238f2a1b240118735006e0e9c01288af0066160c45b81031112230a019c025115e1e5436488b106ee040c26888b2804b00e407c8033100e009201cc02508c6008c39a83a70f2a2a2439d89ed10420002019c80f11621b24012879508121cec019817d16e612dc2588519097a064c37b81c7116e17341d782dd109a22cc1be889c80671e54076873b03320002012c00b1169008e01186c9004a1e5401b8108804b10944594023873622ca010c0e30db50076002801d05ee0cfc1b3811f0d46049200ec0f7041a0b1c386800b00921b4437681ff0bc21b6c362830d0732109409a82c90c010016002823b01ed00260c78259001100561b0802080131cac4b04005859227ba000c033126600544a68001049e27aa000c001127600141588009006624cc4a7801d007202c4025401d800625440ee84dd007a254a002c00512a60cbc037800312a213bc4ca4001800224dc0028953065e01bc001895104ee09fc09784ee802b00240198933000a254c197800312a200fc00e8060801300144a9832f0006254401f8009129e00544a6801d0472248200ac009129e00cc499800512a60cbc00a89ea801308a40198933000a254c197806f000625440ee8023129a00f426e80088047000c4a881dd000a254c197806f04ee094413e84ef09ba00f2004c4ef001227aa002c955055a009400280330072008c499400592aa0ab44a7800312a200040028936804b0ab44a7800312a2000449b8229000b0abc13a80691275000e021800312a600144aa832f04e601bc127802509d900160e9806b12a6))) (q (q (ReplayFast.packedGroup 6 0x138c21b855b005d006e21b84bb09c6156c25f8405066a11e45808a450b0206dc03a83b30152012a006c02d0016006c42f843101020f1400680250e460e7c0828305014a2a4c42a808d05a2004a012c01b10be020401481c3085e025c42a8285078a00342188877072e04b200dc01b0e4610c401c83c510ce1e140be8025000621241d080df00261e9c15f8854804b1e1401c83c510ce0c2c00d8723086200ec42483a1096a05f4391816b004900ee3ed878502fa00e41e288670616006c391803b10f2294c43b403b862e00e43bb80ba8073006c391842d08620034052885505160c54155830b0622219c424846700060714374401b807600e442483110fb610c443b8009073201ec21b887900361fea01dc877009a003401c8849073210c418884f309f6051c03c88548073000c014c077078a020200ec42707a500460e5844900810026004804d020e0eac008801d03aa104c014401d8336047c000800b031e112450d825912c20d744b1816d02f205644ad80f902520112008c19b00160024026810707560fe419d845306ce104420a801103aa09640b38189021600ec042807d1282030449c4009807a01441e28009065a10b40234009805a00e43cc833d007a112402683ab0016075400e83f50336089c0044039805a0f14005803880a300f402882cb03360144165804d020e002c0ea82ad028a047c004405180a20f14037405187d216b2027c00b031d01361d5804d02f2070c09f8158809b0eac0bc8111009e0cf402689eb01b5013e08681c3030a0be41df40458d261aa428586f0807b05e4030403981da066c01580008063000c01080650786104c196402b807a063c015811b01c61dd2017cb0107c609e40e6817d09ae12ec23b81d716e626b403680d1009d00b6231803880470144002c0050016205a002c0050c62008a002c69f0eda0b0c40b83c51022001404c8812800b00b440b8005078a2282016c005081a049a002c02d0eee20443b6800b02fa205c2c18815074a0e9c3ff8707000a041416e80d707d500b640a8819084600dc01687c3100e205c022890d0df20e5c07c8030805b20642118037005e1c1c1cd802d121a205a017c81900aa00bc4088337005a014c02b402d805a1a7a02bc1a7102d01561cb802f1021014e081869e80630d9c408402d9032108c01b802d0e0e0e6c084876c805b0b1c3f7802f10220e0c01b8160800b109417f802d006e01a430484f313622ddc0028650805b05f400588170ffe1c1c0028811020a0fac16380d6800b014c22f802d03de002c20988210842001436880670d250016005841308be208421080570eee063c00083c5005a07bc0028053006e049408d80f90f3a06cc559402d87460d641a9873f07be00b41fc83ef07ca00c402d80550179016e41086668053117c02d40058746104c002802908560fe41ac835307de151202bc3a308be27b202ac45f08ad014e1e2800b057e0af40354031806210ac087405181c6008a027c051151d012e0288aa0808f0a4402340498092037c06e881a8093196c31940138cde014c335839700961974213830509e613ec00980550c9d004e035846700961974213866f00a619ac1cb830509e613ec21b84bb0026013c0248a3b085e070c3748656809f0ae414340138cde012c32e84270c220e6c02b864f0d8e004c21b84af00a61844335819d0f922df4027405780ae014c33540578cde18441cd804b0cba109c19b8105060a0294549852f0cae0224065404b809619cc198806a8097012c029c3c500d5012e029804b0006193c211866b073a0c4427984fb00ab051c03c865680a705fc0d080730cae01ac04e8071078a19bc1cb866a80a3002c02880530aca022c16180df0b51014e0288053057e023a029c0510b0e015c2bb80a7092d0146028805700a6038c2be405380a2015c04580dd05b61582028c05101c603742b780870abd014607f817700a6014402a814b095a126407180dd1106018c2c8856305a21632031c17d00a201540bb80ff0245015e04582bd0136018c2e3805300a2220c02b8497071a163a047c05300a2220c2d2408785b6022a02bc05300ae024a031c0870116014c02880ad00c61174048809f0b2a070c04785a5110602542da409f81c60246045806308ba0cc40568087013e014c02880270386024425c84991106008c058829f0b6e0332048c331148a1da4058802280c7024404585b301c6177c2328062815b022c2318091015e16cc03180e30bbd018e04380910b42070c04583f7013e0c4c056865f00c60c442e240af866216440718586811f1e2c1858062810f02440458087015e023c16785de811f023c058c331011a0b542b340af810e014c02880b1066202bc01140b18122014c02880af0ba1021e04880e305c2022c0298051010e170426684991106037c2d282d50ac902be0d785c0815b0c4c582409b8586022a048c05300aa024404d859d0b5e06ac26489b101c6176c1e285e3150215ca04dc09b0122108c045805300a217040578599072e166c05640af8122026c2e08595078a038c013409b8122022c029805700a2015426584cd0a3e12641998391035a220c04d80ad857a165a04dc08b00a60144441809b0b56172407182cf0bad026e029805507562a2407c89b88123026c04881c30116027c05685050626038c2ed40ad8386) (ReplayFast.packedGroup 5 0x36187803c800f003403b8075006e019c14589890112001c21a80031072023c050804f047a2d9c5138524801b01d403b8003001600dc0478097057600341c1889100cd001e000830b00a10006240845f000205c40b789a88003066c3cd800700560002003c1a9000d005e08283970c9a2da40f784b710ea12ac02c813d029d001e15c82c3078a002c003801700d60414161833100de019c1cb803f0049005e0198552800f0b0c198802500ce090c1618067078a002c16086a10a5a003400b804f075e0dd4003401780ce00341a383310a5a1a8415c8025075e013c1ba80170352022c0958019820a01aa00bc00d0d42013c1ba8331004a0ae41948553068e0e9c224800f005e02fc124808b042e0b9a007c07903860e9c007801902b205d400b8033038e019c02680910149006600b803301f2019c026800b0136034c011401780d2070c02680031572005c02f80210032017401a80a280d3070c007817913e1003e05383a7085e01a40a98033036a003c135844100ce0134005800300ee04cc08a83ba814f0134048806902ea019c01981c7014b109403a809b001613cc4c884fb028e01e4002406980ce04cc019804d00160e5c19b80a5000601dc03440a580ce01340058337072e04cc019807500d2019a019c467006501a616b813a80cf01a4033801381ba0b14009406780ce038c0344031878a002e00580308057002c015409f801606ca04ec00b02d1004e00580128137002c59040158016005204cc00b0779025e00581808127002c0b1409180160362047c00b1125023600580e68117002c064408780161faa042c00b1159020e00588a68103002c32c407d80161c9203dc00b06dd01de005834880eb002c2ab407380161f2a038c00b104901be005888480db002c3c8406b80161cc2034c00b106d019e00588ec80cb002c3ce406380161cf2030c00b0e9d016e005871080af002c3b0405580161eba029c00b1145014600588f08097002c3df40498016231a023c00b0fc1011600586fe8083002c34d403d80161b42018c031002603744164031858a2c52007c00f006100ee00780828073003c055402f801e21ea014c00f0f41006e211801a804b00941e28029001600bc16d88d6805f0094014800b005e0b6c36a402f8072040c01780290016009416882d901ce22ac06a800c805f002c01c803b005d00a60058029004a0b0c009403b878a0092014c02905720092014c0390052037440e402981c200a201cc2c3004b00e4024401b8036009201cc2cb0072002c40e403981c6002c467402f91ae0e5c46d402997021e4a007c19702f20fdc0cd83f9001e244400581b0804b)) (q (ReplayFast.packedGroup 4 0x2c0c881030081001e003800b072e019a003c00700250016026800b00ce0e5c03d8003001e002403f80210016019c1cb80e30006001404089e28013002401c400f801e02d4026800b00ce0e5c03d8003038610bc03f8017003200a40108437002a0c8425d89b70039006619b8397086e13cc00a84bb136e0704011400f80fe000c026800b00ce0e5c00781c3037605ec03d84370976063400bc003013e020400d802a802b2b34025401380fe00bc1e2800b002a006400b839f0026016a00bc3c50016000400f80570056005c033401f82fa000c211801b09e6016c04089b1149d00661e2800b000201fc0228065029a012a00ac02f078a002c000800300fe020c00c8031013e0194025801503f2108c00f83d70a5d00c6001817d0066006c02b8049005600c2019c00300b602040028031820a007a00cc06d00a60064461402f8086000403f817d005e024c040802b039a097404e402f800202640188003084600bc566403180b6038c030402f8736019a015c0950091009604a80468047145c036402180a201c400d8054801b000c57e400986260092003c02d0011000e00182b9000d000e00680070062000c0808021061e018a010c085011a001c1d684490075000e0108085011a000c187804700fa03142434021800e0234198830f0091) (q (ReplayFast.packedGroup 1 0x2402d800500e6020400640098286004a001c01301c600040028087074e000c0038009001a004401540098002021c0018007004a009c27983c51362) (ReplayFast.packedGroup 0 0x5a01fc0018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17250 : (runProg 6 (evenMask 217) (s17250,get4 s17250 0) p17250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h91 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s17250 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5601 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1744,(R u57 Z3020 57),(R Z4766 u84 84)⟩,⟨⟨(R u65 Z424 65),Z5712,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z2055 u56 56),Z3355,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z877,Z6031,Z877,Z877⟩,(R u62 Z2354 62),Z3715,Z5228⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2681,Z4235,(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5633 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1787 u43 43),(R Z3119 u116 116),(R Z4808 u91 91)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5749 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,(R (R Z2159 u44 44) u58 58),Z3519,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z971,(R Z6808 u28 28),Z971,Z971⟩,Z2404,Z3801,(R Z5254 u117 117)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R u62 Z2792 62),Z4419,(R Z5481 u91 91)⟩⟩,⟨⟨⟨Z161,Z5656,Z161,Z161⟩,Z1877,(R u126 Z3202 126),Z4842⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5779 u117 117),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,(R u108 (R u107 Z2273 107) 108),Z3575,(R Z5143 u84 84)⟩,⟨⟨Z1054,(R Z7353 u28 28),Z1054,Z1054⟩,(R u121 Z2547 121),Z3863,Z5285⟩,⟨Z1499,(R u120 (R Z2928 u104 104) 120),(R Z4539 u117 117),(R Z5509 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5687,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,Z1950,(R u126 Z3293 126),Z4884⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5839 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,Z2295,Z3647,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z7739 u28 28) u116 116),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2632,Z3983,Z5312⟩,⟨(R u65 Z1689 65),(R u121 Z2953 121),Z4675,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5606 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1751,(R u57 Z3033 57),Z4774⟩,⟨⟨Z440,Z5725,Z440,Z440⟩,(R u121 (R u107 Z2112 107) 121),Z3385,(R (R Z5092 u84 84) u91 91)⟩,⟨⟨Z887,Z6248,Z887,Z887⟩,(R u62 Z2362 62),Z3738,(R Z5240 u96 96)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2735,(R Z4321 u91 91),(R Z5454 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5638 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1818,(R u62 (R u57 Z3131 57) 62),Z4819⟩,⟨⟨(R u16 Z547 16),(R Z5764 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,(R u108 Z2177 108),Z3528,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨Z977,(R Z6891 u28 28),Z977,Z977⟩,(R u107 Z2433 107),Z3809,Z5261⟩,⟨(R Z1470 u30 30),(R u126 Z2815 126),(R Z4443 u96 96),(R Z5487 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z5661,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u126 Z3208 126),Z4847⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5817,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,(R u108 (R u107 Z2277 107) 108),Z3593,(R Z5150 u84 84)⟩,⟨⟨Z1082,(R Z7578 u28 28),Z1082,Z1082⟩,(R Z2581 u58 58),Z3873,Z5292⟩,⟨Z1554,(R u57 Z2939 57),Z4567,(R (R Z5517 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u16 (R u7 Z339 7) 16),Z5692,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,(R Z1973 u104 104),Z3321,(R Z4890 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5845,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2316,Z3677,(R Z5185 u84 84)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R Z2661 u116 116),Z4043,(R Z5429 u91 91)⟩,⟨(R u65 Z1698 65),(R u121 Z2957 121),Z4703,Z5570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5611 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1756,(R u121 Z3055 121),Z4782⟩,⟨⟨(R u26 Z456 26),Z5736,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u121 (R u107 Z2121 107) 121),Z3427,(R (R (R Z5098 u84 84) u91 91) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6362 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u62 (R u14 Z2368 14) 62),Z3763,(R Z5245 u96 96)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2744,(R Z4343 u91 91),(R Z5462 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5643 u96 96) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1828,(R u62 Z3181 62),(R Z4828 u96 96)⟩,⟨⟨(R u108 Z581 108),Z5769,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u108 (R u107 Z2224 107) 108),Z3563,(R Z5130 u84 84)⟩,⟨⟨Z989,Z6956,Z989,Z989⟩,(R (R Z2504 u80 80) u104 104),Z3835,Z5266⟩,⟨Z1476,Z2836,(R Z4463 u96 96),(R Z5493 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1925,(R Z3234 u64 64),Z4862⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5822,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,(R u108 Z2281 108),Z3613,(R Z5155 u84 84)⟩,⟨⟨Z1104,(R Z7591 u28 28),Z1104,Z1104⟩,Z2596,Z3877,Z5297⟩,⟨Z1566,(R u57 Z2943 57),Z4587,Z5524⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5697,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1984 7),Z3326,(R Z4900 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5852,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2334,Z3696,(R Z5192 u84 84)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2665,(R Z4167 u84 84),(R (R Z5437 u91 91) u96 96)⟩,⟨Z1715,(R u121 Z2962 121),(R (R Z4753 u84 84) u91 91),(R Z5590 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5616 u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1760,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4802 u91 91)⟩,⟨⟨Z481,Z5742,Z481,Z481⟩,(R u121 Z2128 121),Z3456,(R Z5108 u84 84)⟩,⟨⟨Z917,(R Z6536 u28 28),Z917,Z917⟩,(R u126 Z2386 126),Z3780,Z5250⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R u62 Z2780 62),Z4399,(R Z5468 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5649 u96 96) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u108 Z1853 108),(R u126 Z3195 126),(R Z4836 u96 96)⟩,⟨⟨Z644,Z5774,Z644,Z644⟩,(R u108 (R u107 Z2269 107) 108),Z3569,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R Z1044 u23 23),(R Z7128 u28 28),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u57 Z2518 57),Z3859,Z5272⟩,⟨Z1495,(R u120 (R u87 Z2860 87) 120),Z4515,(R Z5498 u91 91)⟩⟩,⟨⟨⟨Z247,Z5681,Z247,Z247⟩,Z1945,Z3261,Z4867⟩,⟨⟨(R u7 Z723 7),Z5827,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u108 Z2286 108),Z3620,(R Z5173 u84 84)⟩,⟨⟨Z1124,(R Z7596 u28 28),Z1124,Z1124⟩,(R Z2612 u116 116),Z3881,Z5302⟩,⟨(R u1 Z1663 1),(R u57 Z2947 57),Z4655,(R Z5528 u117 117)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5707,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1997 7),Z3341,(R Z5062 u84 84)⟩,⟨⟨Z864,(R Z5859 u117 117),Z864,Z864⟩,Z2346,Z3708,(R Z5215 u91 91)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2674,Z4211,(R Z5443 u91 91)⟩,⟨Z1729,(R u126 (R u121 Z2996 121) 126),(R Z4758 u84 84),(R (R Z5594 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5602 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1746,(R u57 Z3022 57),(R Z4769 u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z5713 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,Z2083,Z3357,(R Z5071 u84 84)⟩,⟨⟨(R u26 Z879 26),Z6115,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u62 Z2356 62),Z3733,(R Z5235 u96 96)⟩,⟨(R u57 Z1248 57),Z2682,(R Z4239 u117 117),(R (R Z5450 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5634 u96 96) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u107 Z1799 107),(R u62 (R u57 Z3125 57) 62),(R (R Z4809 u91 91) u117 117)⟩,⟨⟨(R Z515 u43 43),Z5752,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z2161 u58 58),Z3521,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z973,(R Z6829 u28 28),Z973,Z973⟩,Z2411,Z3803,Z5256⟩,⟨Z1447,(R u126 (R u120 Z2809 120) 126),(R Z4427 u96 96),(R Z5482 u91 91)⟩⟩,⟨⟨⟨Z163,Z5657,Z163,Z163⟩,Z1879,(R u126 Z3203 126),Z4843⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5784 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,(R u108 (R u107 Z2274 107) 108),Z3579,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨Z1076,(R Z7375 u116 116),Z1076,Z1076⟩,(R u121 Z2548 121),Z3864,Z5286⟩,⟨(R u126 Z1535 126),(R u120 (R (R Z2929 u104 104) u116 116) 120),Z4547,(R Z5511 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z5688,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1957,(R u126 (R u120 Z3301 120) 126),(R Z4885 u117 117)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5841,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,Z2300,Z3672,(R Z5181 u84 84)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z7740 u28 28),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2635,(R Z3991 u91 91),(R (R Z5418 u91 91) u96 96)⟩,⟨(R u65 Z1692 65),(R u121 Z2954 121),(R Z4679 u117 117),Z5566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5607 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1752,(R u121 Z3045 121),Z4777⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5732,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,(R u121 Z2115 121),Z3388,(R (R Z5095 u84 84) u91 91)⟩,⟨⟨Z897,Z6268,Z897,Z897⟩,(R u62 (R u14 Z2364 14) 62),Z3739,(R Z5241 u96 96)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2740,(R Z4323 u91 91),(R Z5457 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5639 u96 96) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1819,(R u126 (R u121 Z3151 121) 126),(R Z4822 u117 117)⟩,⟨⟨Z548,Z5766,Z548,Z548⟩,Z2187,Z3531,(R (R Z5126 u84 84) u96 96)⟩,⟨⟨Z980,(R Z6922 u28 28),Z980,Z980⟩,(R u107 Z2439 107),Z3823,Z5262⟩,⟨(R Z1471 u30 30),(R u126 Z2816 126),(R Z4447 u96 96),(R Z5488 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5664,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R (R Z1922 u69 69) u117 117),(R u126 Z3210 126),Z4848⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z5818,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,(R u108 (R u107 Z2278 107) 108),Z3594,(R Z5151 u84 84)⟩,⟨⟨(R Z1097 u30 30),(R Z7588 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2582 u58 58),Z3874,Z5293⟩,⟨Z1557,(R u57 Z2940 57),Z4571,(R Z5519 u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5693,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1974 u104 104),Z3322,Z4892⟩,⟨⟨(R u1 Z823 1),Z5846,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2318,Z3679,(R Z5186 u84 84)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z7768 u28 28) u116 116),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R Z2662 u116 116),(R Z4123 u84 84),(R (R Z5431 u91 91) u96 96)⟩,⟨(R u65 Z1703 65),(R u121 Z2958 121),Z4707,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5612 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1757,(R u121 (R u107 Z3056 107) 121),(R Z4799 u91 91)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z5737,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u121 (R u107 Z2123 107) 121),Z3451,(R (R Z5100 u84 84) u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6363 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u126 Z2377 126),Z3775,(R Z5246 u96 96)⟩,⟨(R Z1363 u28 28),Z2745,(R Z4351 u91 91),(R Z5465 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5645 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1831,(R u62 Z3182 62),(R Z4830 u96 96)⟩,⟨⟨(R u108 Z587 108),(R Z5770 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,(R u107 Z2226 107),Z3564,(R Z5131 u84 84)⟩,⟨⟨Z1023,(R Z6961 u28 28),Z1023,Z1023⟩,Z2507,Z3837,Z5267⟩,⟨Z1479,Z2842,(R Z4467 u96 96),(R Z5494 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5668 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1935,Z3258,Z4863⟩,⟨⟨(R u7 Z716 7),Z5823,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u108 Z2283 108),Z3615,(R Z5165 u84 84)⟩,⟨⟨Z1105,(R (R Z7592 u28 28) u104 104),Z1105,Z1105⟩,(R Z2607 u116 116),Z3878,Z5298⟩,⟨(R u87 Z1594 87),(R u57 Z2944 57),Z4631,Z5525⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5698 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1986 7),Z3327,Z4903⟩,⟨⟨(R u65 Z847 65),Z5855,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2336,Z3703,(R (R Z5209 u91 91) u96 96)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z2668,(R (R Z4175 u84 84) u117 117),(R (R (R Z5439 u91 91) u96 96) u117 117)⟩,⟨Z1723,(R u121 Z2963 121),(R (R Z4755 u84 84) u96 96),(R Z5591 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5625 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1762,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4803 u91 91)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5743 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z2136,Z3458,(R Z5113 u84 84)⟩,⟨⟨Z926,(R Z6746 u116 116),Z926,Z926⟩,(R u126 Z2388 126),Z3782,Z5251⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R u62 Z2781 62),Z4403,(R (R Z5469 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5652 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u108 Z1859 108),(R u126 Z3197 126),(R Z4837 u96 96)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5775 u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,(R u108 (R u107 Z2270 107) 108),Z3570,(R Z5136 u84 84)⟩,⟨⟨(R Z1046 u23 23),(R Z7217 u28 28),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u121 Z2535 121),Z3860,(R Z5273 u117 117)⟩,⟨Z1496,(R u120 (R (R Z2925 u104 104) u116 116) 120),Z4527,(R Z5502 u91 91)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z5682,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1946,Z3263,Z4876⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5833 u117 117),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,(R u108 Z2287 108),Z3633,(R Z5176 u84 84)⟩,⟨⟨Z1126,(R Z7688 u28 28),Z1126,Z1126⟩,Z2613,Z3882,(R Z5303 u117 117)⟩,⟨(R u1 Z1668 1),(R (R u57 Z2948 57) u58 58),(R Z4659 u117 117),Z5530⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5709,(R u65 Z418 65),(R u65 Z418 65)⟩,Z2041,Z3351,(R Z5063 u84 84)⟩,⟨⟨(R u26 Z866 26),(R Z5864 u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,Z2347,Z3710,(R Z5216 u91 91)⟩,⟨Z1235,Z2675,Z4225,(R Z5444 u91 91)⟩,⟨Z1734,(R u126 (R u121 Z2997 121) 126),(R Z4761 u84 84),(R Z5596 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5603 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1749,(R u57 Z3029 57),(R Z4771 u96 96)⟩,⟨⟨(R u65 Z430 65),Z5715,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z2089 57),Z3359,(R (R (R Z5089 u84 84) u91 91) u96 96)⟩,⟨⟨(R u26 Z882 26),(R Z6131 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u62 (R u14 Z2358 14) 62),Z3735,(R Z5236 u96 96)⟩,⟨(R u121 Z1279 121),Z2686,Z4247,(R Z5452 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5636 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u107 Z1805 107),(R u62 (R u57 Z3129 57) 62),(R Z4813 u96 96)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z5761,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R (R Z2162 u44 44) u58 58),Z3524,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z974,(R Z6839 u28 28),Z974,Z974⟩,(R u107 Z2428 107),Z3805,Z5257⟩,⟨Z1464,(R u126 (R u120 Z2812 120) 126),(R Z4431 u96 96),(R Z5483 u91 91)⟩⟩,⟨⟨⟨Z164,Z5658,Z164,Z164⟩,Z1902,(R u126 Z3204 126),Z4844⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5785 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,(R u108 (R u107 Z2275 107) 108),Z3589,(R Z5146 u84 84)⟩,⟨⟨Z1077,(R Z7491 u28 28),Z1077,Z1077⟩,(R Z2556 u117 117),Z3866,(R Z5288 u117 117)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R u120 (R (R Z2930 u104 104) u116 116) 120),Z4551,(R Z5514 u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z5689 u117 117),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1971 u104 104),(R u126 Z3302 126),Z4887⟩,⟨⟨(R u16 Z777 16),Z5842,(R u16 Z777 16),(R u16 Z777 16)⟩,Z2302,Z3674,(R Z5182 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z7752 u28 28) u116 116),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,Z2637,(R Z3999 u96 96),(R Z5419 u91 91)⟩,⟨(R u65 Z1694 65),(R u121 Z2955 121),Z4687,Z5567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5609 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1754,(R u121 Z3046 121),Z4778⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z5733,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R u121 Z2117 121),Z3422,(R (R Z5096 u84 84) u91 91)⟩,⟨⟨Z909,Z6272,Z909,Z909⟩,(R u62 Z2365 62),Z3741,(R Z5242 u96 96)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2741,(R Z4331 u91 91),(R Z5458 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5641 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1821,(R u126 (R u121 Z3156 121) 126),Z4824⟩,⟨⟨(R u16 Z551 16),Z5767,(R u16 Z551 16),(R u16 Z551 16)⟩,(R u108 (R u107 Z2220 107) 108),Z3533,(R Z5127 u84 84)⟩,⟨⟨Z983,Z6947,Z983,Z983⟩,(R (R Z2451 u79 79) u103 103),Z3830,Z5263⟩,⟨(R Z1472 u30 30),(R u126 Z2818 126),(R Z4451 u96 96),(R (R Z5490 u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5665,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z3232 u64 64),Z4849⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5819 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,(R u108 Z2279 108),Z3595,(R Z5152 u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z7589 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2584 u58 58),Z3875,(R Z5294 u117 117)⟩,⟨Z1560,(R u57 Z2941 57),(R Z4575 u117 117),Z5521⟩⟩,⟨⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5694 u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,(R Z1976 u104 104),Z3323,Z4896⟩,⟨⟨(R u65 Z840 65),(R Z5848 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2319,Z3689,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z7806 u116 116),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R Z2663 u116 116),(R (R Z4139 u84 84) u96 96),(R (R Z5433 u91 91) u96 96)⟩,⟨(R u65 Z1704 65),(R u121 Z2959 121),(R Z4715 u117 117),(R Z5587 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5613 u96 96) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1758,(R u121 (R u107 Z3058 107) 121),(R (R Z4800 u91 91) u96 96)⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z5739 u117 117),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,(R u121 (R u107 Z2125 107) 121),Z3452,(R (R Z5101 u84 84) u91 91)⟩,⟨⟨(R Z915 u90 90),(R Z6410 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u126 Z2380 126),Z3776,Z5247⟩,⟨(R Z1364 u28 28),Z2772,(R Z4371 u96 96),(R Z5466 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5646 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1834,(R u62 Z3191 62),(R Z4832 u96 96)⟩,⟨⟨Z599,Z5772,Z599,Z599⟩,(R u107 Z2232 107),Z3566,(R Z5132 u84 84)⟩,⟨⟨Z1030,(R Z7058 u28 28),Z1030,Z1030⟩,(R u57 Z2509 57),Z3854,Z5270⟩,⟨Z1484,(R u120 Z2856 120),Z4495,(R (R Z5495 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1936,Z3259,(R Z4864 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5824 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u108 Z2284 108),Z3616,(R Z5170 u84 84)⟩,⟨⟨Z1108,(R Z7594 u28 28),Z1108,Z1108⟩,(R Z2608 u116 116),Z3879,(R Z5299 u117 117)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R u57 Z2945 57),Z4643,Z5526⟩⟩,⟨⟨⟨(R u1 Z396 1),Z5700,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1990 7),Z3333,(R (R Z5058 u84 84) u91 91)⟩,⟨⟨(R u65 Z854 65),Z5856,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2342,Z3706,(R Z5210 u91 91)⟩,⟨Z1182,Z2669,(R Z4183 u84 84),(R (R Z5441 u91 91) u96 96)⟩,⟨Z1724,(R u121 Z2964 121),(R Z4756 u84 84),(R Z5592 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5630 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1764,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4806 u91 91)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5746,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,Z2145,Z3495,(R (R Z5115 u84 84) u96 96)⟩,⟨⟨(R Z940 u23 23),(R Z6796 u28 28),(R Z940 u23 23),(R Z940 u23 23)⟩,(R u126 Z2391 126),Z3783,Z5252⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R u62 Z2789 62),(R Z4407 u117 117),(R Z5471 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5653,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1871,(R u126 Z3200 126),Z4838⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5777,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,(R u108 (R u107 Z2271 107) 108),Z3572,(R Z5137 u84 84)⟩,⟨⟨(R u87 Z1050 87),(R Z7248 u28 28),(R u87 Z1050 87),(R u87 Z1050 87)⟩,(R u121 Z2541 121),Z3861,Z5275⟩,⟨Z1497,(R u120 (R Z2926 u116 116) 120),Z4531,(R (R Z5504 u91 91) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5683 u117 117),Z292,Z292⟩,Z1948,(R u126 Z3291 126),Z4881⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5834 u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,(R u108 Z2288 108),Z3642,(R Z5177 u84 84)⟩,⟨⟨Z1127,(R (R Z7695 u28 28) u116 116),Z1127,Z1127⟩,Z2620,Z3886,(R Z5308 u117 117)⟩,⟨(R u1 Z1672 1),(R u121 Z2949 121),Z4667,Z5531⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5710,(R u65 Z421 65),(R u65 Z421 65)⟩,Z2052,Z3352,(R Z5066 u84 84)⟩,⟨⟨(R u26 Z873 26),(R Z5865 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2348,Z3712,(R (R Z5218 u91 91) u117 117)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2676,Z4227,(R Z5447 u91 91)⟩,⟨Z1738,Z3018,(R Z4763 u84 84),(R Z5597 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5604 u96 96) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1750,(R u57 Z3031 57),Z4772⟩,⟨⟨(R u65 Z431 65),Z5716,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2105 u43 43),Z3384,(R (R Z5090 u84 84) u91 91)⟩,⟨⟨(R u26 Z884 26),Z6244,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u62 Z2360 62),Z3737,(R Z5237 u96 96)⟩,⟨(R u121 Z1280 121),Z2723,(R (R Z4319 u91 91) u96 96),(R Z5453 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5637 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1814 u67 67) u103 103),(R u62 (R u57 Z3130 57) 62),Z4814⟩,⟨⟨Z546,Z5762,Z546,Z546⟩,Z2171,Z3527,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z976,(R (R Z6846 u28 28) u116 116),Z976,Z976⟩,Z2430,Z3806,Z5258⟩,⟨(R Z1469 u30 30),(R u126 (R u120 Z2813 120) 126),(R Z4439 u96 96),(R Z5486 u91 91)⟩⟩,⟨⟨⟨Z166,(R Z5659 u117 117),Z166,Z166⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u126 Z3207 126),(R Z4845 u117 117)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5788,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,(R u108 (R u107 Z2276 107) 108),Z3591,(R Z5149 u84 84)⟩,⟨⟨Z1080,(R (R Z7529 u28 28) u116 116),Z1080,Z1080⟩,Z2560,Z3868,Z5290⟩,⟨Z1553,(R u57 Z2938 57),Z4563,(R Z5515 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5691,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R Z1972 u104 104),(R u126 (R u120 Z3304 120) 126),Z4888⟩,⟨⟨Z811,(R Z5843 u117 117),Z811,Z811⟩,Z2310,Z3675,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z7753 u28 28),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R Z2660 u116 116),Z4023,(R Z5424 u91 91)⟩,⟨(R u65 Z1695 65),(R u121 Z2956 121),(R Z4695 u117 117),(R Z5568 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5610 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1755,(R u121 (R u107 Z3047 107) 121),(R Z4780 u117 117)⟩,⟨⟨(R u14 Z453 14),(R Z5734 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z2119 121),Z3425,(R (R Z5097 u84 84) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6292,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u62 (R u14 Z2367 14) 62),Z3756,(R (R Z5243 u96 96) u117 117)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2743,(R Z4339 u91 91),(R (R Z5460 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5642 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1825,(R u126 (R u121 Z3157 121) 126),(R Z4826 u96 96)⟩,⟨⟨(R u16 Z557 16),Z5768,(R u16 Z557 16),(R u16 Z557 16)⟩,(R u108 (R u107 Z2222 107) 108),Z3534,(R Z5128 u84 84)⟩,⟨⟨Z986,Z6953,Z986,Z986⟩,(R u16 Z2463 16),Z3833,(R Z5264 u117 117)⟩,⟨Z1474,Z2825,(R (R Z4455 u96 96) u117 117),(R Z5492 u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5666,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1924,(R Z3233 u64 64),Z4857⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5821,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,(R u108 Z2280 108),Z3596,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R Z1102 u30 30),(R Z7590 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2585 u58 58),Z3876,Z5296⟩,⟨Z1563,(R u57 Z2942 57),Z4583,Z5522⟩⟩,⟨⟨⟨(R u16 (R u7 Z343 7) 16),Z5696,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,(R u7 Z1981 7),Z3325,(R Z4899 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5849 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2320,Z3691,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z7815 u116 116),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R Z2664 u116 116),(R Z4163 u84 84),(R (R Z5436 u91 91) u96 96)⟩,⟨Z1712,(R u121 Z2961 121),Z4731,(R Z5588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5615 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1759,Z3071,(R Z4801 u91 91)⟩,⟨⟨Z470,Z5741,Z470,Z470⟩,(R u121 Z2126 121),Z3454,(R Z5103 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6412 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u126 Z2382 126),Z3778,Z5248⟩,⟨(R Z1365 u28 28),(R u62 Z2777 62),Z4383,(R Z5467 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5648 u96 96) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1848,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨(R u14 Z609 14),Z5773,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u107 Z2241 107),Z3568,(R Z5133 u84 84)⟩,⟨⟨Z1032,(R Z7097 u28 28),Z1032,Z1032⟩,(R u57 Z2512 57),Z3858,Z5271⟩,⟨Z1485,(R u120 (R u87 Z2858 87) 120),(R Z4499 u117 117),(R Z5497 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5680,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1937,Z3260,Z4866⟩,⟨⟨(R u7 Z722 7),Z5826,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u108 Z2285 108),Z3619,(R Z5172 u84 84)⟩,⟨⟨Z1114,(R (R Z7595 u28 28) u116 116),Z1114,Z1114⟩,Z2611,Z3880,Z5301⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2946 57),Z4651,Z5527⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5703 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1992 7),Z3339,(R Z5061 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5858 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2344,Z3707,(R Z5212 u91 91)⟩,⟨Z1193,Z2670,(R Z4203 u96 96),(R (R Z5442 u91 91) u96 96)⟩,⟨Z1726,(R u126 (R u121 Z2992 121) 126),(R Z4757 u84 84),(R Z5593 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5632 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1765,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4807 u91 91)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5748 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R (R Z2157 u44 44) u58 58),Z3505,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6804 u116 116),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2401,Z3789,Z5253⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R u62 Z2790 62),Z4415,(R Z5472 u91 91)⟩⟩,⟨⟨⟨Z141,Z5655,Z141,Z141⟩,Z1874,(R u126 Z3201 126),Z4841⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5778,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,(R u108 (R u107 Z2272 107) 108),Z3574,(R Z5138 u84 84)⟩,⟨⟨(R u87 Z1051 87),(R Z7322 u28 28),(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R u121 Z2542 121),Z3862,Z5276⟩,⟨Z1498,(R u120 (R (R Z2927 u104 104) u116 116) 120),Z4535,(R Z5508 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z5685,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,Z1949,(R u126 (R u120 Z3292 120) 126),Z4883⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5838,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,(R u108 Z2294 108),Z3645,(R Z5178 u84 84)⟩,⟨⟨Z1128,(R Z7734 u28 28),Z1128,Z1128⟩,Z2623,(R Z3979 u84 84),(R Z5309 u117 117)⟩,⟨(R u1 Z1674 1),(R u121 Z2952 121),Z4671,Z5544⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5711,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z2054 u56 56),Z3353,(R Z5067 u84 84)⟩,⟨⟨(R u26 Z875 26),(R Z5871 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,(R u62 Z2351 62),Z3713,(R Z5220 u91 91)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2680,Z4231,(R Z5448 u91 91)⟩,⟨Z1741,(R u57 Z3019 57),(R (R Z4764 u84 84) u117 117),(R Z5598 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17250 ok17250)
