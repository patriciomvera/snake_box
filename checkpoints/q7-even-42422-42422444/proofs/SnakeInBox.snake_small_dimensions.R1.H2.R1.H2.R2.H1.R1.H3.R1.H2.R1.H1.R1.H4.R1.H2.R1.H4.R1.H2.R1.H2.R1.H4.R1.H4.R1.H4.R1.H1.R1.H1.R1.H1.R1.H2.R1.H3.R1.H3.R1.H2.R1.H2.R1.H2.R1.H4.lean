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
private def s27947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937874786959432) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 1117004865827602496) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 74773770665992) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 684626317392527492) (lf 1026904284635398168) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 9371972922318135263308) (lf 7449600047) (lf 7449600047)) (node (lf 15101305037) (lf 828747003763834900) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 96766755176584) (lf 1008908577555300392) (lf 96766755176584) (lf 96766755176584)) (node (lf 855787295844221082) (lf 1103478675661520916) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130857387704518) (lf 101165405372442) (lf 130857387704518) (lf 130857387704518)) (lf 3309935)) (node (node (lf 172045) (lf 8265060173910305767468) (lf 172045) (lf 172045)) (node (lf 15503794375) (lf 6493920521460625080328) (lf 15503794375) (lf 15503794375)) (node (lf 1007699) (lf 1071953475720249392) (lf 1007699) (lf 1007699)) (lf 126453166161960))) (node (node (node (lf 1138823) (lf 1117004865827602443) (lf 1138823) (lf 1138823)) (node (lf 58826892337187) (lf 1144039658134208576) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832804037) (lf 666609717644263436) (lf 14832804037) (lf 14832804037)) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 9150422813661565763608) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 9150621005030519259220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2089183) (lf 855785094202769428) (lf 2089183) (lf 2089183)) (lf 3211591)) (node (node (lf 117108257235091) (lf 1035937872303685672) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 1103489670912180246) (lf 17114325151) (lf 17114325151)) (node (lf 13282128667113555558440) (lf 101166076264484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3416479)) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 693629116385280008) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 130854232637544) (lf 2039929) (lf 2039929)) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 1144030862041055243) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 8486457146985404858440) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 2040009) (lf 6493992581253686394892) (lf 2040009) (lf 2040009)) (lf 3490077)) (node (node (lf 385055) (lf 7822338305145354944536) (lf 385055) (lf 385055)) (node (lf 20669825044) (lf 1144039658134257764) (lf 20669825044) (lf 20669825044)) (node (lf 15369789603) (lf 1071938082557263892) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 10671562903) (lf 123152416636968) (lf 10671562903) (lf 10671562903)) (node (lf 46734412161093) (lf 134702523793446) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693613) (lf 101166210482214) (lf 7315693613) (lf 7315693613)) (lf 83572212170776)) (node (node (lf 2886000675) (lf 900822187169611834) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140421) (lf 7305658325498614562824) (lf 51132727140421) (lf 51132727140421)) (lf 2105565) (lf 1035930175722176523))) (node (node (node (lf 73735) (lf 125353654567012) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 1117002666804592712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14899970250) (lf 101164465848332) (lf 14899970250) (lf 14899970250)) (lf 3391789)) (node (node (lf 1695919) (lf 8486529178191163850776) (lf 1695919) (lf 1695919)) (node (lf 16711622809) (lf 134699302060040) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 8191237156723686408214) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506533)) (node (node (lf 12416393367) (lf 900814488306450476) (lf 12416393367) (lf 12416393367)) (node (lf 125908377247941) (lf 134703462809670) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114718415) (lf 882798990822244394) (lf 17114718415) (lf 17114718415)) (lf 1035911486507892760)) (node (node (lf 6778363941) (lf 1116994970223198266) (lf 6778363941) (lf 6778363941)) (node (lf 1062970472097415308) (lf 909828288926007304) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203773386943) (lf 126452897726528)))) (node (node (node (node (lf 155659) (lf 1117002668079775816) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1035944469373550656) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 5682263784414951669772) (lf 53331750395977) (lf 53331750395977)) (lf 3211529)) (node (node (lf 900803498022609030) (lf 6862963498122637312024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468655) (lf 1144026463994724428) (lf 16040468655) (lf 16040468655)) (node (lf 1576312652513787934) (lf 693635711844433940) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506491)) (node (node (lf 10134659219) (lf 109955995140136) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 882786899080019988) (lf 12685107373) (lf 12685107373)) (node (lf 130857387475110) (lf 828753601907441700) (lf 130857387475110) (lf 130857387475110)) (lf 3252619)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7305577260705321746440) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987)) (lf 139647305891880))) (node (node (node (lf 1204363) (lf 1008922871206674439) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 136347495776320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827015) (lf 7453160222693544607756) (lf 1827015) (lf 1827015)) (lf 3211543)) (node (node (lf 112711552835717) (lf 1008889885857677336) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 8486529217773582450784) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843297) (lf 1071957876316946452) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 116558434312338) (lf 1008918473160097832) (lf 116558434312338) (lf 116558434312338)) (node (lf 1597507) (lf 134700241584150) (lf 1597507) (lf 1597507)) (node (lf 59930564976683) (lf 891802893152731172) (lf 59930564976683) (lf 59930564976683)) (lf 3539325)) (node (node (lf 14966841503) (lf 1144008871808679980) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 828752500516749320) (lf 1663051) (lf 1663051)) (node (lf 25233924200) (lf 891820485338775620) (lf 25233924200) (lf 25233924200)) (lf 102263910039610))) (node (node (node (lf 9463472261) (lf 1035951066443415563) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8412724213885960978504) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950549) (lf 8191093036038052151308) (lf 16711950549) (lf 16711950549)) (lf 3162407)) (node (node (lf 1187975) (lf 918817893981454360) (lf 1187975) (lf 1187975)) (node (lf 12819308711) (lf 1103463281693196296) (lf 12819308711) (lf 12819308711)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 1302679) (lf 1117018059967332392) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 96765278486576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941677) (lf 7305793449980110340134) (lf 1941677) (lf 1941677)) (lf 83571943931928)) (node (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 747672311913824264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007229) (lf 1116994971498381370))) (node (node (node (lf 1122439) (lf 126450951569419) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 8412670172889455689804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899822746) (lf 909804097522712588) (lf 14899822746) (lf 14899822746)) (lf 3522861)) (node (node (lf 139277) (lf 9150620972045170425880) (lf 139277) (lf 139277)) (node (lf 11585104751532957909034) (lf 1103466580496564236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 909809593470238742) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 12416393353) (lf 1026915279751872556) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167502018) (lf 5460866824533992112136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248936113) (lf 891806191687614506) (lf 17248936113) (lf 17248936113)) (lf 94560953106443)) (node (node (lf 125905692565637) (lf 954873077803057216) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1071957875511640072) (lf 6376005711) (lf 6376005711)) (lf 140203706269886) (lf 7114063883)))) (node (node (node (node (lf 548883) (lf 954875280517398604) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 1026943867054456896) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292496) (lf 6493920523659648335884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326217)) (node (node (lf 352267) (lf 8412490000317058220056) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1008922871877861460) (lf 12819226791) (lf 12819226791)) (node (lf 1843423) (lf 7231862348601457147924) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 12013756563) (lf 126450682822696) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 134700107366420) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731273498665) (lf 8781397866791225835556) (lf 57731273498665) (lf 57731273498665)) (lf 3449251)) (node (node (lf 778271) (lf 9150539918246993887276) (lf 778271) (lf 778271)) (node (lf 57729796874311) (lf 828744803935240200) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859763) (lf 107764488405060) (lf 1859763) (lf 1859763)) (lf 918828887084204043))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 8265060189303468556360) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14899789974) (lf 6125012663782550487052) (lf 14899789974) (lf 14899789974)) (lf 3326231)) (node (node (lf 918828891648401546) (lf 1143997876692058136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1532083) (lf 1035951066711900256) (lf 1532083) (lf 1532083)) (node (lf 140752589668572) (lf 882786896194338836) (lf 140752589668572) (lf 140752589668572)) (lf 3490125)) (node (node (lf 1237015) (lf 1008922871206674472) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 134702523777060) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261412394) (lf 828755801064947750) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473791)) (node (node (lf 794649) (lf 1008908577555349562) (lf 794649) (lf 794649)) (node (lf 13758980291) (lf 8191093033839028895752) (lf 13758980291) (lf 13758980291)) (node (lf 1007723) (lf 8781650085962545086532) (lf 1007723) (lf 1007723)) (lf 954865381221548039))) (node (node (node (lf 10000375941) (lf 1117015860944044043) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9371954905720602493000) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950537) (lf 7453250294686092181516) (lf 16711950537) (lf 16711950537)) (lf 3309863)) (node (node (lf 1302667) (lf 8412670144302153367576) (lf 1302667) (lf 1302667)) (node (lf 12819259543) (lf 1103473177297993736) (lf 12819259543) (lf 12819259543)) (node (lf 13134568226422340206660) (lf 855785094336987158) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3318163)) (node (node (lf 1677910025) (lf 136347495776296) (lf 1677910025) (lf 1677910025)) (node (lf 117111747289283) (lf 134703731900490) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 91266445082662) (lf 1957999) (lf 1957999)) (lf 900803497686532120)) (node (node (lf 12013887651) (lf 9150539925943575281722) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 7453250292487068925960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153055660864929980) (lf 112155286831115))) (node (node (node (lf 1122313) (lf 1144040758518464614) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 794717) (lf 5682272796012252938260) (lf 794717) (lf 794717)) (lf 3309873)) (node (node (lf 3288473609) (lf 94562295316520) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559979) (lf 1103492968776024076) (lf 105016045559979) (lf 105016045559979)) (node (lf 56631493189671) (lf 6493992588950267789338) (lf 56631493189671) (lf 56631493189671)) (lf 3359083)) (node (node (lf 10671579283) (lf 7527172396562072010796) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 6272523563778688778248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753462198448) (lf 93465468338218) (lf 140753462198448) (lf 140753462198448)) (lf 4295294987)) (node (node (lf 1026915284114751620) (lf 109958276907072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 882780300735184904) (lf 7449731147) (lf 7449731147)) (lf 2105593) (lf 139647037456448)))) (node (node (node (node (lf 1138821) (lf 1035940071326973963) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 1144037459110920256) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531274456545771588) (lf 7305577262904345001996) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3326221)) (node (node (lf 1400971) (lf 7822257240352062128152) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 1026937270387376212) (lf 35737416605737) (lf 35737416605737)) (node (lf 17114603743) (lf 828753600833699860) (lf 17114603743) (lf 17114603743)) (lf 3522881)) (node (node (lf 204821) (lf 918844280247222312) (lf 204821) (lf 204821)) (node (lf 12819325087) (lf 1103473178237517846) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 7010555471708161441828) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 4228112407) (lf 1008900881645305900) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 6051225685288554807304) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 1071965575314260038) (lf 2007253) (lf 2007253)) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 116557293109332) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9150503904843137646664) (lf 1417261) (lf 1417261)) (node (lf 1745049) (lf 7305604284502109274124) (lf 1745049) (lf 1745049)) (lf 3326235)) (node (node (lf 647185) (lf 8486403077401597247512) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 1144037459111002208) (lf 12550824083) (lf 12550824083)) (node (lf 6778806339) (lf 891794097059708948) (lf 6778806339) (lf 6778806339)) (lf 3260753)) (node (node (lf 1252017190627065862) (lf 1117009263874179112) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235342531) (lf 1103492970386636836) (lf 15235342531) (lf 15235342531)) (node (lf 7315742821) (lf 855785095410728998) (lf 7315742821) (lf 7315742821)) (lf 125353386082315)) (node (node (lf 10625756967207314849808) (lf 7822320309438543102010) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 59928820162635) (lf 6494001586253917896712) (lf 59928820162635) (lf 59928820162635)) (node (lf 893021) (lf 999907975907491910) (lf 893021) (lf 893021)) (lf 1008908577555300363))) (node (node (node (lf 13221666949) (lf 1144037459983581280) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 9371972920119112007752) (lf 103915728511117) (lf 103915728511117)) (node (lf 1117015867118911640) (lf 792710507210866700) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3162411)) (node (node (lf 1433735) (lf 8412724187497681911832) (lf 1433735) (lf 1433735)) (node (lf 104465954128022) (lf 1103489669972656136) (lf 104465954128022) (lf 104465954128022)) (node (lf 13134568226422339960868) (lf 1071957876451164182) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3375461)) (node (node (lf 101715094462613) (lf 7527109346167288709164) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840344261) (lf 134706147819630) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503584176538181550126) (lf 7453277332776530870314) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008889888475185176)) (node (node (lf 6778298403) (lf 1008908578226700346) (lf 6778298403) (lf 6778298403)) (node (lf 990904631520952460) (lf 792708308187611144) (lf 990904631520952460) (lf 990904631520952460)) (lf 14093884496544902529086) (lf 123151745286155))) (node (node (node (lf 79791760605864921497911300) (lf 83567179005976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 9150593979034708475980) (lf 4228243499) (lf 4228243499)) (node (lf 1843421) (lf 8191029990041315360788) (lf 1843421) (lf 1843421)) (lf 3424565)) (node (node (lf 5436219409) (lf 1144008871808172072) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 1103472078591655956) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 7305676349792728727578) (lf 131407143526599) (lf 131407143526599)) (lf 3506539)) (node (node (lf 221205) (lf 8486403088396713525292) (lf 221205) (lf 221205)) (node (lf 12027736542807803314182) (lf 7305541231908302716936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974947) (lf 7453376415266868084784) (lf 974947) (lf 974947)) (lf 123154362794024)) (node (node (lf 10846892702916925472774) (lf 1008918473160097856) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198023) (lf 891787499989942280) (lf 13893198023) (lf 13893198023)) (lf 3195139) (lf 1008916276754251848))))) (node (node (node (node (node (lf 155653) (lf 109960223342664) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1144026463994478656) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 999873891047030792) (lf 16040845519) (lf 16040845519)) (lf 3449251)) (node (node (lf 7379382255801213173892) (lf 1035911484024356888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 9150621000632472748108) (lf 11879702699) (lf 11879702699)) (node (lf 14832804045) (lf 7010456383720266088468) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 1204243) (lf 1026922976333217832) (lf 1204243) (lf 1204243)) (node (lf 855787295844155546) (lf 134702523645972) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 130857387704486) (lf 891797393983979546) (lf 130857387704486) (lf 130857387704486)) (lf 3342703)) (node (node (lf 761877) (lf 8412634126500250615852) (lf 761877) (lf 761877)) (node (lf 15503777987) (lf 828743704423596040) (lf 15503777987) (lf 15503777987)) (node (lf 1007667) (lf 882809992917844030) (lf 1007667) (lf 1007667)) (lf 9329000488))) (node (node (node (lf 1204359) (lf 1117004867103031372) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 126450951569472) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832803989) (lf 8781316788803793485836) (lf 14832803989) (lf 14832803989)) (lf 3293455)) (node (node (lf 95117487743109) (lf 9371783742546483036184) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681310224) (lf 1117009263874359380) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1826975) (lf 891813891221798932) (lf 1826975) (lf 1826975)) (lf 3227975)) (node (node (lf 117108257235077) (lf 1117002666804314152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019321196232862) (lf 1103492969447112726) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282196222757367775272) (lf 999900283352629284) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3441021)) (node (node (lf 14966579355) (lf 9371972904725949218860) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 6125057697579801018376) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161192) (lf 7305793463174249873470) (lf 206716307161192) (lf 206716307161192)) (lf 94565113888779))) (node (node (node (lf 2483134469) (lf 1026943869403299936) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 954873079279550536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1646745) (lf 828752500785184780) (lf 1646745) (lf 1646745)) (lf 3522845)) (node (node (lf 647215) (lf 8265060162915189489688) (lf 647215) (lf 647215)) (node (lf 12819308723) (lf 1117019159479009382) (lf 12819308723) (lf 12819308723)) (node (lf 15504007363) (lf 999880488116797460) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 10671562903) (lf 1117015860944044072) (lf 10671562903) (lf 10671562903)) (node (lf 55530505183301) (lf 134702523826218) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315497005) (lf 999900283486847014) (lf 7315497005) (lf 7315497005)) (lf 774702701744422923)) (node (node (lf 11208532131) (lf 9150485882748046737466) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162629) (lf 7453232278088559411208) (lf 59928820162629) (lf 59928820162629)) (lf 2105533) (lf 1035930178205564986))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 1144024264971468872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14899970202) (lf 882782498147827724) (lf 14899970202) (lf 14899970202)) (lf 3440941)) (node (node (lf 7600842271574581133446) (lf 1026904285038542872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644513944) (lf 1103463281961631756) (lf 16644513944) (lf 16644513944)) (node (lf 1099004218327990436) (lf 882787997316579350) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539301)) (node (node (lf 101715094446217) (lf 918828887084367916) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 134703731048522) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718383) (lf 8191237167718802685994) (lf 17114718383) (lf 17114718383)) (lf 83569997447179)) (node (node (lf 6778298373) (lf 1144016568390074426) (lf 6778298373) (lf 6778298373)) (node (lf 1695823) (lf 101164197216264) (lf 1695823) (lf 1695823)) (lf 140754603065566) (lf 126450682822667)))) (node (node (node (node (lf 286731) (lf 1144024265575612488) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 116555346772032) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 6051198665889813790732) (lf 53331750363153) (lf 53331750363153)) (lf 3227913)) (node (node (lf 1138699) (lf 774702703086764056) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 9372062994310682837068) (lf 11745452199) (lf 11745452199)) (node (lf 12913288357932668928030) (lf 8781343814799604269076) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522875)) (node (node (lf 10403094675) (lf 116553870213160) (lf 10403094675) (lf 10403094675)) (node (lf 12685099180) (lf 1103492969312894996) (lf 12685099180) (lf 12685099180)) (node (lf 1071983720075411622) (lf 747687703466000420) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375481)) (node (node (lf 253979) (lf 8412670155297269645356) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 666607517010395144) (lf 44535120453701) (lf 44535120453701)) (node (lf 13651140118577370775602) (lf 909834889216999492) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 837764098019508268))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 139646433312832) (lf 102816082665643) (lf 102816082665643)) (node (lf 1826967) (lf 675616915288408076) (lf 1826967) (lf 1826967)) (lf 3227927)) (node (node (lf 774698310208405636) (lf 1026904284635594776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1026943867457142880) (lf 1466419) (lf 1466419)) (node (lf 6510338129) (lf 855765300040679444) (lf 6510338129) (lf 6510338129)) (lf 3195211)) (node (node (lf 954846693886673028) (lf 1026932871938015272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4765294659) (lf 1103472078994309146) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 90166933454884) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 999903581552459926) (lf 9372062976718496792620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12175202411205714526218) (lf 7010501413119470108680) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17249018041) (lf 107759119499332) (lf 17249018041) (lf 17249018041)) (lf 900822189115768890))) (node (node (node (lf 10000343173) (lf 123154362876000) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511147) (lf 8486511190180933402696) (lf 103915728511147) (lf 103915728511147)) (node (lf 16711852233) (lf 828753600296828940) (lf 16711852233) (lf 16711852233)) (lf 3211559)) (node (node (lf 1302673) (lf 9150503878454858579992) (lf 1302673) (lf 1302673)) (node (lf 12819308695) (lf 1103464381204840456) (lf 12819308695) (lf 12819308695)) (node (lf 59930430971941) (lf 747680008495218710) (lf 59930430971941) (lf 59930430971941)) (lf 3211615)) (node (node (lf 1253401) (lf 1144039658134208552) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 134702926594110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 882796793409601574) (lf 15906676941) (lf 15906676941)) (lf 83567178874891)) (node (node (lf 11476983971) (lf 8265096210403906191418) (lf 11476983971) (lf 11476983971)) (node (lf 100344237589254090412032012) (lf 8781397851398063046664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941725) (lf 1144016568389681163))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 8486457149184428113996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810525) (lf 8781559983183671934988) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 3288473613) (lf 1116976278525526040) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 1103472078054785036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616135) (lf 82470352060438) (lf 61029942616135) (lf 61029942616135)) (lf 3228009)) (node (node (lf 828746454143238280) (lf 94565114052652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7822338331541218279556) (lf 5534653800828964536328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17181819116) (lf 909820588586516522) (lf 17181819116) (lf 17181819116)) (lf 94567328481320)) (node (node (lf 94569074278532) (lf 1008916274136809536) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 7305766411889671651336) (lf 7449747535) (lf 7449747535)) (lf 17249067257) (lf 136348502523968)))) (node (node (node (node (lf 548899) (lf 1008918475777507404) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 1035951066443415616) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502259728) (lf 828743704692031500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765)) (node (node (lf 614411) (lf 837753097870065688) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 17114603743) (lf 738671709728833556) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 801725406134829203) (lf 7114063912) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11732696719620923834398) (lf 1103512760522489876) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66527500755017) (lf 6494019616045590200356) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 2080595991) (lf 9371900847131911159852) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 7305586267904576503816) (lf 44535120453641) (lf 44535120453641)) (node (lf 16376414386) (lf 1071964475802632260) (lf 16376414386) (lf 16376414386)) (lf 954857684640038923))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 8412634141893413404744) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1843413) (lf 6272586616372495335436) (lf 1843413) (lf 1843413)) (lf 3522841)) (node (node (lf 918828891447050372) (lf 7527172385566955733016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466531) (lf 9150621011627589025888) (lf 1466531) (lf 1466531)) (node (lf 1859683) (lf 8191237155624174780436) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 10256524826167014998022) (lf 1026937269984591912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624713411) (lf 101166076616740) (lf 13624713411) (lf 13624713411)) (node (lf 109412288167125515646877738) (lf 765703203097755686) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539327)) (node (node (lf 532497) (lf 102261695447098) (lf 532497) (lf 532497)) (node (lf 927853687049044106) (lf 738665112659066888) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007675) (lf 1071964470836527172) (lf 1007675) (lf 1007675)) (lf 954865381221548043))) (node (node (node (lf 11074117765) (lf 1117015862219309152) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 8486529204579442917448) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101141145) (lf 765688907835981836) (lf 15101141145) (lf 15101141145)) (lf 3326247)) (node (node (lf 1433739) (lf 954846691000483864) (lf 1433739) (lf 1433739)) (node (lf 12013854871) (lf 1103475376321282056) (lf 12013854871) (lf 12013854871)) (node (lf 13134568226422340206628) (lf 882806692101259286) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3342687)) (node (node (lf 1677893641) (lf 139646433312808) (lf 1677893641) (lf 1677893641)) (node (lf 125907840311491) (lf 16443179088) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 999890383721447462) (lf 69826438324327) (lf 69826438324327)) (lf 918817895927611416)) (node (node (lf 15235113123) (lf 9371900854828492554298) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 765686710423339016) (lf 112713566560397) (lf 112713566560397)) (lf 2089087) (lf 116553870213131))) (node (node (node (lf 40134926082057) (lf 136348770959466) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 8412724216084984234060) (lf 4228259887) (lf 4228259887)) (node (lf 6241820749) (lf 6493929535256949604372) (lf 6241820749) (lf 6241820749)) (lf 3326257)) (node (node (lf 5435957257) (lf 954857684640038952) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 134699570298892) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029808136231) (lf 828753601236353050) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 12550660251) (lf 7822320301741961707564) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172896167501956) (lf 828739306377019400) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17181819056) (lf 101166881767472) (lf 17181819056) (lf 17181819056)) (lf 9328656424)) (node (node (lf 125355869642884) (lf 1117002666804314176) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 7453376393276635529224) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 139646432968715)))) (node (node (node (node (lf 1204357) (lf 1035940073810214988) (lf 1204357) (lf 1204357)) (node (lf 10920688686960707141640) (lf 1035953265466703936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1531274456545771540) (lf 7453151215494289850380) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3162383)) (node (node (lf 1663115) (lf 8264979098121896673304) (lf 1663115) (lf 1663115)) (node (lf 35737416572945) (lf 9150611997831264501844) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101321375) (lf 747678908983590932) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 5704458261) (lf 954873077803057192) (lf 5704458261) (lf 5704458261)) (node (lf 17114325179) (lf 1103475377260806166) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 7305703376888051138596) (lf 66527500738601) (lf 66527500738601)) (lf 3219847)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 6125012661583527231496) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 111063023091786) (lf 8523817079) (lf 8523817079)) (lf 1026915279751708683))) (node (node (node (lf 1409359877) (lf 116555346771979) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 9371864833728054919240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843401) (lf 7453178237092054122508) (lf 1843401) (lf 1843401)) (lf 3375389)) (node (node (lf 385035) (lf 900803495471939608) (lf 385035) (lf 385035)) (node (lf 20669939748) (lf 9372063005305799114848) (lf 20669939748) (lf 20669939748)) (node (lf 7181492323) (lf 8781541973183208931348) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 87421443301523) (lf 1144030862041055272) (lf 87421443301523) (lf 87421443301523)) (node (lf 15235375299) (lf 134701180911652) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 882806693175001126) (lf 7315742797) (lf 7315742797)) (lf 9060565003)) (node (node (lf 1335331) (lf 8265042167208377647162) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 828753600028393480) (lf 44535388921869) (lf 44535388921869)) (node (lf 208915397443676) (lf 122052770775120) (lf 208915397443676) (lf 208915397443676)) (lf 1008908580441292858))) (node (node (node (lf 13221798021) (lf 1035953265466703883) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1035937872572366920) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967087259) (lf 882806691430170636) (lf 14967087259) (lf 14967087259)) (lf 3195179)) (node (node (lf 1695879) (lf 1008889886529028120) (lf 1695879) (lf 1695879)) (node (lf 101167016493206) (lf 1103490769484300296) (lf 101167016493206) (lf 101167016493206)) (node (lf 125909316706469) (lf 7305793441184017317910) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 10268893333) (lf 7822257251347178405932) (lf 10268893333) (lf 10268893333)) (node (lf 112713432342661) (lf 134703328395332) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114718439) (lf 891813892698193962) (lf 17114718439) (lf 17114718439)) (lf 1008889885857349643)) (node (node (lf 3020234789) (lf 9150593969139103825978) (lf 3020234789) (lf 3020234789)) (node (lf 1062962225558880396) (lf 855785093397463048) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14093884496544902398014) (lf 125353386082368))) (node (node (node (lf 79791760605869319544422404) (lf 900803493189976088) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468971) (lf 9371954907919625748556) (lf 7449468971) (lf 7449468971)) (node (lf 1810645) (lf 6051225691885624573972) (lf 1810645) (lf 1810645)) (lf 3473717)) (node (node (lf 9731940489) (lf 102258876825640) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 738671711003901972) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 765696604417376282) (lf 131407143526567) (lf 131407143526567)) (lf 3539307)) (node (node (lf 221197) (lf 900814490588217388) (lf 221197) (lf 221197)) (node (lf 12027736546106405347334) (lf 630578719991365640) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 891809488611885104) (lf 974931) (lf 974931)) (lf 125351036780555)) (node (node (lf 88859811084653856798556166) (lf 1026932871938015296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 8781541966586139164680) (lf 14966972619) (lf 14966972619)) (lf 3227907) (lf 1026930675263766600))))) (node (node (node (node (node (lf 286725) (lf 109958276907019) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 1008922871206674496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 1071931485487693832) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3383707)) (node (node (lf 900799099506311300) (lf 1116976278524985368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 9371981929517390020684) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 1543675923) (lf 102261695397928) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 1103486372243030036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1071983720075411622) (lf 891797395594592282) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023)) (node (node (lf 761869) (lf 918828889097732140) (lf 761869) (lf 761869)) (node (lf 15503843527) (lf 7010429355525432049672) (lf 15503843527) (lf 15503843527)) (node (lf 811091) (lf 891817192172601406) (lf 811091) (lf 811091)) (lf 136348770959400))) (node (node (node (lf 1335431) (lf 1144026463994478603) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1117019159478976576) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295802005) (lf 6124994649384040972300) (lf 14295802005) (lf 14295802005)) (lf 3326223)) (node (node (lf 112709673787525) (lf 900803493190172696) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 1144030862041235540) (lf 11879702701) (lf 11879702701)) (node (lf 17114587343) (lf 999900282278887444) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 83572884127876) (lf 1144024264971190312) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362592305) (lf 134700241387542) (lf 4362592305) (lf 4362592305)) (node (lf 13282196222757233557544) (lf 101166076461092) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3473789)) (node (node (lf 12819095703) (lf 9150620983040286703660) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 6272631650169745866760) (lf 13490495625) (lf 13490495625)) (node (lf 206716307161192) (lf 891820483728162884) (lf 206716307161192) (lf 206716307161192)) (lf 1116987274916986924))) (node (node (node (lf 4630618117) (lf 1026943867054456843) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 9150539933640156676168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 2039961) (lf 7010501415318493364236) (lf 2039961) (lf 2039961)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 8412634115505134338072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606375) (lf 1144050653250650218) (lf 12416606375) (lf 12416606375)) (node (lf 15504007331) (lf 1071938082557460500) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 1253527) (lf 1144037459110920232) (lf 1253527) (lf 1253527)) (node (lf 55531042054213) (lf 1103503965905731626) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941733) (lf 101166210678822) (lf 1941733) (lf 1941733)) (lf 837753097467133963)) (node (node (lf 11476967587) (lf 7822338323837052616762) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 747672310303211528) (lf 44535388872717) (lf 44535388872717)) (lf 2007277) (lf 102261695397899))) (node (node (node (lf 319495) (lf 1144039658134208523) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 9372062992111659581512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122060556288154) (lf 891789697402585100) (lf 122060556288154) (lf 122060556288154)) (lf 3457325)) (node (node (lf 1187857) (lf 9150611964845915668504) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 666609718919331852) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 891795194960723990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 10268876937) (lf 954857684640202796) (lf 10268876937) (lf 10268876937)) (node (lf 125907840311429) (lf 16442523728) (lf 125907840311429) (lf 125907840311429)) (node (lf 1144045712428351662) (lf 882798992432857130) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1116976279532273688)) (node (node (lf 88255274378863047984037892) (lf 9372062984415078187066) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465227) (lf 999900281473581064) (lf 5436465227) (lf 5436465227)) (lf 140754603065534) (lf 126453166161984)))) (node (node (node (node (lf 548875) (lf 954875280248963148) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 1117009263874179136) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260681)) (node (node (lf 106507) (lf 7379472332187444281368) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 12913288357932668928030) (lf 6125057704176870785044) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211583)) (node (node (lf 12013707411) (lf 123151745286184) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 134700107169812) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 8191102056431446442020) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 253975) (lf 8486457131592242069548) (lf 253975) (lf 253975)) (node (lf 57729259987013) (lf 666607518621007880) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 107764488208452) (lf 2007267) (lf 2007267)) (lf 900814492534374444))) (node (node (node (lf 1597579) (lf 1008922871206674443) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 1144050653250650176) (lf 102815948431523) (lf 102815948431523)) (node (lf 1630359) (lf 675616916899020812) (lf 1630359) (lf 1630359)) (lf 3277079)) (node (node (lf 918813498284261508) (lf 83569997774872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 483379) (lf 9150612004428334268512) (lf 483379) (lf 483379)) (node (lf 6510321745) (lf 7305793440084505690132) (lf 6510321745) (lf 6510321745)) (lf 3391821)) (node (node (lf 116558232961156) (lf 1117004865827602472) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 134702523695130) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 999889284209819684) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3383707)) (node (node (lf 532511) (lf 918836583665762362) (lf 532511) (lf 532511)) (node (lf 12175328513094859710474) (lf 7305649318299359805448) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 140754200461496) (lf 1071964470836330564) (lf 140754200461496) (lf 140754200461496)) (lf 900822189384204346))) (node (node (node (lf 11074084997) (lf 123152416636939) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1008916274808094792) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295834777) (lf 7453232280287582666764) (lf 14295834777) (lf 14295834777)) (lf 3227943)) (node (node (lf 1433745) (lf 9371864807339775852568) (lf 1433745) (lf 1433745)) (node (lf 12416508055) (lf 1103466580228128776) (lf 12416508055) (lf 12416508055)) (node (lf 57731139018789) (lf 765694405394120726) (lf 57731139018789) (lf 57731139018789)) (lf 3244383)) (node (node (lf 1677910037) (lf 1117019159478976552) (lf 1677910037) (lf 1677910037)) (node (lf 97926681115943860034904068) (lf 134703329247300) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676909) (lf 891803991053746214) (lf 15906676909) (lf 15906676909)) (lf 83572212367384)) (node (node (lf 12013854883) (lf 8412670162993851039802) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 828755799051681800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941693) (lf 1144016569262653498))) (node (node (node (lf 1368199) (lf 1117019160754192486) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 954875278302806092) (lf 1433647) (lf 1433647)) (node (lf 6510321749) (lf 76972793921548) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 5435957261) (lf 1143997876692402200) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 134702523580428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61029942616103) (lf 999881587628425238) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 1269787) (lf 1116987273641459756) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 5682227753418909384712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140753462198448) (lf 8191264189316566958122) (lf 140753462198448) (lf 140753462198448)) (lf 102263909990440)) (node (node (lf 125355869642914) (lf 1026930672914726976) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (lf 2105599) (lf 136347495432203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 123152416636992) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632368042000) (lf 7010429357724455305228) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3195149)) (node (node (lf 1155211) (lf 7379535382582227583000) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 9371954912317672259668) (lf 16040583343) (lf 16040583343)) (node (lf 15101321375) (lf 8781388850795878055956) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 1220629) (lf 136347495432232) (lf 1220629) (lf 1220629)) (node (lf 11732696719070832476190) (lf 1103466581167652886) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66527500754985) (lf 7453250307880231714852) (lf 66527500754985) (lf 66527500754985)) (lf 3506553)) (node (node (lf 4228112411) (lf 8412724198492798189612) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 675614716265152520) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 108863999836230) (lf 2040053) (lf 2040053)) (lf 1008900880973791239))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 8486421118188385828936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1745097) (lf 828747003226963980) (lf 1745097) (lf 1745097)) (lf 3195163)) (node (node (lf 139275) (lf 8265042148516679974936) (lf 139275) (lf 139275)) (node (lf 1466515) (lf 9371981940512506298464) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 882786897804951572) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 10256524826167014998022) (lf 1035944469373550632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235326147) (lf 1103489671851704356) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176132714901618730) (lf 828759099599880230) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 83571943604235)) (node (node (lf 794689) (lf 1116994970222854202) (lf 794689) (lf 794689)) (node (lf 1679437) (lf 8781388844198808289288) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 909835983359918150) (lf 1007725) (lf 1007725)) (lf 954865384912748602))) (node (node (node (lf 13221601413) (lf 1144037459715145824) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 1026930673317609544) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711950489) (lf 765688909446594572) (lf 16711950489) (lf 16711950489)) (lf 3408169)) (node (node (lf 1695883) (lf 9150539907251877609496) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 134702523547656) (lf 12819161239) (lf 12819161239)) (node (lf 13134550210374361710628) (lf 999900282413105174) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490145)) (node (node (lf 1261021641035644936) (lf 837764092986343468) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125908377182403) (lf 134705074077790) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291503) (lf 1071947978162110502) (lf 69826438291503) (lf 69826438291503)) (lf 954846692946640920)) (node (node (lf 8338730055520019054755) (lf 8412724206189379584058) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 828759097586614280) (lf 121509793800333) (lf 121509793800333)) (lf 69826438225983) (lf 116557561364544))) (node (node (node (lf 79790579942186610048679940) (lf 1144050654123114616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485359) (lf 8486511192379956658252) (lf 7449485359) (lf 7449485359)) (node (lf 761941) (lf 828744804740546580) (lf 761941) (lf 761941)) (lf 3375413)) (node (node (lf 401425) (lf 1008900880973791272) (lf 401425) (lf 401425)) (node (lf 103916399648923) (lf 1103503963892465676) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798918) (lf 6494019610548032061466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441003)) (node (node (lf 12550627475) (lf 8265042159511796252716) (lf 12550627475) (lf 12550627475)) (node (lf 12027628456416746422278) (lf 7010393326728413020168) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17181802672) (lf 7305766433879904206896) (lf 17181802672) (lf 17181802672)) (lf 109960223064104)) (node (node (lf 1368103) (lf 1144024264971190336) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 891787498379329544) (lf 7449731143) (lf 7449731143)) (lf 2105569) (lf 918844284475113544)))) (node (node (node (node (lf 1335429) (lf 112157300195339) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331913224) (lf 125351439925312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12544200348022960848916) (lf 666609716033650700) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3211535)) (node (node (lf 1155085) (lf 8412553050711841521688) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 9371972926716181774420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140202833862815) (lf 8781397857995132813332) (lf 140202833862815) (lf 140202833862815)) (lf 3195205)) (node (node (lf 5704458261) (lf 1008916274136809512) (lf 5704458261) (lf 5704458261)) (node (lf 140200551866527) (lf 134702523662358) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139051561) (lf 7453277329477995986980) (lf 57731139051561) (lf 57731139051561)) (lf 3375485)) (node (node (lf 6375858207) (lf 9371954890327439704108) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 6272586614173472079880) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 111063023288394) (lf 8121147495) (lf 8121147495)) (lf 1026915282369413164))) (node (node (node (lf 2483101701) (lf 116557561544788) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8265096218100487585864) (lf 24741897609229) (lf 24741897609229)) (node (lf 2040033) (lf 8781343810401557757964) (lf 2040033) (lf 2040033)) (lf 3391773)) (node (node (lf 647179) (lf 9150485864056349065240) (lf 647179) (lf 647179)) (node (lf 20669939732) (lf 9150621013826612281444) (lf 20669939732) (lf 20669939732)) (node (lf 15504023779) (lf 909808493958610964) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 10268893331) (lf 1026943867054456872) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 891813892429758502) (lf 7315742765) (lf 7315742765)) (lf 136348770959367)) (node (node (lf 2617548835) (lf 8412616119798322495546) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (lf 2105589) (lf 1026922976333217803))) (node (node (node (lf 7231862348606289805445) (lf 1035953267949748324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 9150620998433449492552) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832722075) (lf 909828289194442764) (lf 14832722075) (lf 14832722075)) (lf 3244331)) (node (node (lf 1433759) (lf 9150593950447406153752) (lf 1433759) (lf 1433759)) (node (lf 104465954029718) (lf 134699301863432) (lf 104465954029718) (lf 104465954029718)) (node (lf 130307497435301) (lf 7453367393773962166294) (lf 130307497435301) (lf 130307497435301)) (lf 3424613)) (node (node (lf 101715094462601) (lf 8264979109117012951084) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377215173) (lf 134703328591940) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911055) (lf 101166479114282) (lf 16040911055) (lf 16040911055)) (lf 1026904286984699928)) (node (node (lf 55528357437477) (lf 9371954898024021098554) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 882806691161735176) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 14093884496544365527102) (lf 125351036977163))) (node (node (node (lf 79791760605869320014209030) (lf 918817891967893528) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 1026932872340865100) (lf 4228243495) (lf 4228243495)) (node (lf 1810637) (lf 6125012668180596998164) (lf 1810637) (lf 1810637)) (lf 3506485)) (node (node (lf 11879456909) (lf 900822184887795752) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 1103473178103300116) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 765696606027989018) (lf 127008828350631) (lf 127008828350631)) (lf 3260783)) (node (node (lf 1812111373) (lf 9371846803936382615596) (lf 1812111373) (lf 1812111373)) (node (lf 12027736546106338197510) (lf 630578721601978376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 891809490222497840) (lf 974899) (lf 974899)) (lf 125353654517800)) (node (node (lf 10847144904496058220550) (lf 1035940071326974016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16040714443) (lf 909801896888844296) (lf 16040714443) (lf 16040714443)) (lf 3252619) (lf 1035937874518523976))))) (node (node (node (node (node (lf 548869) (lf 1117002667811340360) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 1026937269984591936) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 5534689831825006821388) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 900803497552822404) (lf 1143997876691861528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 1117004865827848268) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701855) (lf 7453178241490100633620) (lf 69825498701855) (lf 69825498701855)) (lf 3473723)) (node (node (lf 1812127763) (lf 1116994970222805032) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 1103489670777962516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 127008761233574) (lf 6494001601647080685604) (lf 127008761233574) (lf 127008761233574)) (lf 3359091)) (node (node (lf 1279072873453092876) (lf 9150503889449974857772) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8486430125394151096454) (lf 7231790284410349322248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 104465953521726) (lf 811059) (lf 811059)) (lf 139646432772107))) (node (node (node (lf 1597575) (lf 1144026464867303500) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1144040757645852736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098999269653250196) (lf 7231799293808627335180) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162391)) (node (node (lf 112711552868493) (lf 954846689523925016) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9372062998708729348180) (lf 11879686289) (lf 11879686289)) (node (lf 17114587295) (lf 101165002719252) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 954846693886673028) (lf 954875276826345512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 1103503964563554326) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030211084331) (lf 891802891542118436) (lf 61030211084331) (lf 61030211084331)) (lf 3506557)) (node (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 110514207752328) (lf 6493992579054663139336) (lf 110514207752328) (lf 110514207752328)) (node (lf 25233924214) (lf 8191246189211708604484) (lf 25233924214) (lf 25233924214)) (lf 102258876825611))) (node (node (node (lf 4630683653) (lf 1035951068658057312) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 9371900862525073948744) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101239497) (lf 7453223273088327909388) (lf 15101239497) (lf 15101239497)) (lf 3195173)) (node (node (lf 1187979) (lf 8486421091800106762264) (lf 1187979) (lf 1187979)) (node (lf 12416606359) (lf 1103458883646619656) (lf 12416606359) (lf 12416606359)) (node (lf 1035953273856082082) (lf 6493992586751244533782) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285)) (node (node (lf 1237139) (lf 1035953265466703912) (lf 1237139) (lf 1237139)) (node (lf 55531042086981) (lf 134701583761450) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941709) (lf 1071957877524906022) (lf 1941709) (lf 1941709)) (lf 837753102903230488)) (node (node (lf 12013838499) (lf 8265060181606887161914) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 8191102041038283653128) (lf 59928551661581) (lf 59928551661581)) (lf 2007261) (lf 102263910383674))) (node (node (node (lf 581639) (lf 1144039659006836836) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 8265096220299510841420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14765605018) (lf 891789699013197836) (lf 14765605018) (lf 14765605018)) (lf 3506477)) (node (node (lf 1140957193) (lf 9371972893730832941080) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1103464381473275916) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 891795196571336726) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178857)) (node (node (lf 12416393365) (lf 1008900880973955116) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182341) (lf 134705073422430) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960177) (lf 891806190077001770) (lf 16040960177) (lf 16040960177)) (lf 1143997877296545816)) (node (node (lf 125905692565667) (lf 918844280247222336) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 101164197412872) (lf 5436465223) (lf 5436465223)) (lf 140754602934462) (lf 9060565056)))) (node (node (node (node (lf 286739) (lf 954875276826345483) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 1144030862041055296) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 6272559594774731063308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293449)) (node (node (lf 221195) (lf 8264916047727113371672) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 8486511196778003169364) (lf 16040452267) (lf 16040452267)) (node (lf 1576329145188204574) (lf 828752501322055700) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3309887)) (node (node (lf 10403111059) (lf 125351036977192) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 1103503964429336596) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498697) (lf 747687705076613156) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)) (node (node (lf 516127) (lf 954857686116761644) (lf 516127) (lf 516127)) (node (lf 40136939708425) (lf 6124994647185017716744) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 999906881764573252) (lf 2007219) (lf 2007219)) (lf 900814488306286603))) (node (node (node (lf 1335443) (lf 1008922874092453972) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 7822338331533634011208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966907031) (lf 6051225687487578062860) (lf 14966907031) (lf 14966907031)) (lf 3293463)) (node (node (lf 7527046280383705464964) (lf 1116976278525181976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417811) (lf 9371972933313251541088) (lf 417811) (lf 417811)) (node (lf 1585320401457348688) (lf 7453367392674450538516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457357)) (node (node (lf 116558434312324) (lf 1144026463994478632) (lf 116558434312324) (lf 116558434312324)) (node (lf 5033746499) (lf 1103473179177041956) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609002) (lf 1071946878650482724) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408255)) (node (node (lf 532505) (lf 954865381221597242) (lf 532505) (lf 532505)) (node (lf 13893214411) (lf 738665111048454152) (lf 13893214411) (lf 13893214411)) (node (lf 1040507) (lf 999906876395864132) (lf 1040507) (lf 1040507)) (lf 918836587893719098))) (node (node (node (lf 13221568645) (lf 1117015861950873696) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 9150593976835685220424) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711852185) (lf 828755799320117260) (lf 16711852185) (lf 16711852185)) (lf 3260711)) (node (node (lf 1695889) (lf 8265096191712208519192) (lf 1695889) (lf 1695889)) (node (lf 12819259559) (lf 1103472077786349576) (lf 12819259559) (lf 12819259559)) (node (lf 59930162274341) (lf 8191120063133374562326) (lf 59930162274341) (lf 59930162274341)) (lf 3277151)) (node (node (lf 13745439023113) (lf 1144040757645852712) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571876035) (lf 134703463465030) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906480301) (lf 891803992664358950) (lf 15906480301) (lf 15906480301)) (lf 900803497418096664)) (node (node (lf 15235080355) (lf 954865382698156090) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 7305676339897124077576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1810621) (lf 109960223064128))) (node (node (node (lf 1630343) (lf 1144040757645852683) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 6510321741) (lf 1071933684510949388) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 139273) (lf 837764092583575592) (lf 139273) (lf 139273)) (node (lf 11585104749883086422042) (lf 1103489670241091596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273252903) (lf 6272631660065350516762) (lf 57731273252903) (lf 57731273252903)) (lf 3342697)) (node (node (lf 10404224882845061103626) (lf 1144008871808335916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8412670170696942895236) (lf 6124949611188743929864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973843120) (lf 909820590197129258) (lf 15973843120) (lf 15973843120)) (lf 9060220968)) (node (node (lf 125355399856260) (lf 1035937872303685696) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 882780299124572168) (lf 6375989323) (lf 6375989323)) (lf 17249067233) (lf 136348770959424)))) (node (node (node (node (lf 1106053) (lf 1026932871938015243) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1117015860944044096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 1269899) (lf 7527109335172172431384) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 8486529211176512684116) (lf 1450033) (lf 1450033)) (node (lf 15101321423) (lf 6494001592850987663380) (lf 15101321423) (lf 15101321423)) (lf 3473729)) (node (node (lf 172051) (lf 139646432968744) (lf 172051) (lf 172051)) (node (lf 12819325103) (lf 1103472078725873686) (lf 12819325103) (lf 12819325103)) (node (lf 57731273269289) (lf 828759099465662500) (lf 57731273269289) (lf 57731273269289)) (lf 3539321)) (node (node (lf 6375596059) (lf 8486511174787770613804) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 675614717875765256) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 108864000032838) (lf 2007269) (lf 2007269)) (lf 1008900883591462956))) (node (node (node (lf 1089541) (lf 1035944471856726100) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 918844282260521032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040021) (lf 7010456379322219577356) (lf 2040021) (lf 2040021)) (lf 3244315)) (node (node (lf 385041) (lf 8412616101106624823320) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 1117015860944126048) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 891794095449096212) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 1252017190694215686) (lf 116555346772008) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 13624729795) (lf 1103490771363348516) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 792724800862027814) (lf 1941613) (lf 1941613)) (lf 123154362793995)) (node (node (lf 6510092313) (lf 7527172404258653405242) (lf 6510092313) (lf 6510092313)) (node (lf 44535388921925) (lf 6272640657369000624136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007709) (lf 108858631127110) (lf 1007709) (lf 1007709)) (lf 1008908580172857402))) (node (node (node (lf 11074183301) (lf 1144037459110920203) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9150611991234194735176) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711753881) (lf 7453277316283856453644) (lf 16711753881) (lf 16711753881)) (lf 3457321)) (node (node (lf 1302663) (lf 9371900836136794882072) (lf 1302663) (lf 1302663)) (node (lf 104465954128038) (lf 1103486371437723656) (lf 104465954128038) (lf 104465954128038)) (node (lf 13134568224772871192612) (lf 101165136936982) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3514795)) (node (node (lf 84122774184073) (lf 7379535393577343860780) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 16443179112) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503516619794991923246) (lf 7305703380186586021930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954846693215076376)) (node (node (lf 1351717) (lf 8486511182484352008250) (lf 1351717) (lf 1351717)) (node (lf 1062970472097464516) (lf 7305703361494888349704) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 14093884496544902529118) (lf 123154362794048))) (node (node (node (lf 79791760533807327459983364) (lf 774702701744554008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 1008918473831350348) (lf 3154468903) (lf 3154468903)) (node (lf 761933) (lf 7305586274501646270484) (lf 761933) (lf 761933)) (lf 3391797)) (node (node (lf 663569) (lf 1116987273641295912) (lf 663569) (lf 663569)) (node (lf 103916399583387) (lf 134699570495500) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 7231889373497756303386) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387)) (node (node (lf 837756402512576650) (lf 8412616112101741101100) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98531217785703672605851654) (lf 7231754255613330292744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007735) (lf 7305793455477668479024) (lf 1007735) (lf 1007735)) (lf 116557561364520)) (node (node (lf 56628003282983) (lf 954875276826345536) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 8191246156226359771144) (lf 7449862223) (lf 7449862223)) (lf 3187075) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 112159515033676) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117018059967332416) (lf 1400875) (lf 1400875)) (node (lf 1531274456545656852) (lf 8191020978444014092300) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3244303)) (node (node (lf 5167751181) (lf 837753100688637976) (lf 5167751181) (lf 5167751181)) (node (lf 11215841098488869093392) (lf 1035944469642133588) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827023) (lf 792714905257377812) (lf 1827023) (lf 1827023)) (lf 3162439)) (node (node (lf 696341) (lf 1026930672914726952) (lf 696341) (lf 696341)) (node (lf 17114325167) (lf 1103486372377247766) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 792723701350400036) (lf 66527500509225) (lf 66527500509225)) (lf 3391869)) (node (node (lf 10671579287) (lf 1026915280154820652) (lf 10671579287) (lf 10671579287)) (node (lf 13490512069) (lf 7305604282303086018568) (lf 13490512069) (lf 13490512069)) (node (lf 8523800679) (lf 12348883024) (lf 8523800679) (lf 8523800679)) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8412670170690432434248) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843353) (lf 6272631652368769122316) (lf 1843353) (lf 1843353)) (lf 3440925)) (node (node (lf 385031) (lf 9371846792941266337816) (lf 385031) (lf 385031)) (node (lf 169328146415636) (lf 1117018059967381604) (lf 169328146415636) (lf 169328146415636)) (node (lf 15369789635) (lf 81370840432660) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 10268893331) (lf 1035951066443415592) (lf 10268893331) (lf 10268893331)) (node (lf 55530236715075) (lf 134701181108260) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315693645) (lf 909828290939273254) (lf 7315693645) (lf 7315693645)) (lf 83571943735320)) (node (node (lf 2885984291) (lf 8486403096093294919738) (lf 2885984291) (lf 2885984291)) (node (lf 51132458688525) (lf 7231871349203642138632) (lf 51132458688525) (lf 51132458688525)) (lf 2105581) (lf 1026922978950807610))) (node (node (node (lf 1105927) (lf 125351439925259) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 9371981927318366765128) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966939803) (lf 101164465651724) (lf 14966939803) (lf 14966939803)) (lf 3375405)) (node (node (lf 1695903) (lf 9371954879332323426328) (lf 1695903) (lf 1695903)) (node (lf 104465551376534) (lf 1103503963624030216) (lf 104465551376534) (lf 104465551376534)) (node (lf 1099008066820260036) (lf 882787995705966614) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457381)) (node (node (lf 10268893321) (lf 9150422824656682041388) (lf 10268893321) (lf 10268893321)) (node (lf 125907571875973) (lf 134703462613062) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911023) (lf 7453367404769078444074) (lf 16040911023) (lf 16040911023)) (lf 1026904284635267083)) (node (node (lf 6778331173) (lf 9150611983537613340730) (lf 6778331173) (lf 6778331173)) (node (lf 8707854107422429315212) (lf 891813890416492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304358887647) (lf 125353654517824))) (node (node (node (lf 110510650499205) (lf 1008889885857480728) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468967) (lf 9150611993433217990732) (lf 7449468967) (lf 7449468967)) (node (lf 15101305045) (lf 6272586620770541846548) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 11879456905) (lf 954865381221548072) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 1103475377126588436) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407143297191) (lf 891813891624452122) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 6241345549) (lf 7822338316140471222316) (lf 6241345549) (lf 6241345549)) (node (lf 127007486189767) (lf 6124985639985762959368) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 96764003221552) (lf 1007715) (lf 1007715)) (lf 126452897726504)) (node (node (lf 10847144907794593103878) (lf 112157300195392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 909801898499457032) (lf 14966972615) (lf 14966972615)) (lf 3318163) (lf 1035937872303685643))))))
set_option maxRecDepth 524288 in
private def p27947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e34886d28d7b1a4435e46d18da21c02376c6d10dd91b3e37f86ce8d3b1c6c34e46478e36191a2ddc7290b751c8e39385ba8e3f1c7c2dd47078e4a16ea2fdc7230b75162e383858a802b17ec00a4e3580ca38d272bc10700c6395a771c0fb0092393a704c0991c11381604c8e049c0f02647034e018b2a38026fac0571be9093e04c824e8167025405940af812a02ba270c59709c10ece04d83b2840b01b41024237813208da117c099045d08c604c8230846702641194235813208d21c3c06f070d020e0348082811301a404440ad812a02b2055c095015502c604a80b089bf165c26f44e78b2e139a271c59709c513962cb84e4884f1664213408580d202122d6c5950b5905de04b81769ba701346e94ee18bde174276fc54b0ba13b7633d86658e0a1992719c0f11c653b6e0bd817918353b6635984108d1f183c368868e9bef01346fb408180960202099c105029a04ca76bc03106e13b560ef8dcc9da705a46fb4ed180660dc2733c1c303dd18861c88e66818b031431086ff0d9e1222767c28f0ac93b36034804d01090a76103829c82af1884062408182ae0202765c4ab0911390603080c500c23902764c40108613b1e04885fc9d8b040c2fe4ea99c96181a30dc0c51d52186a717c0591c5d38d613b8e349d871a84355c71b0d553b0604c828301c5122e255848a9d7f0184062861b0e32181c03c800503e53af615380e29d7710ac16d469f8d3e1c6435984129d7301b414280e29d6f0e642064eb3832a023c7594eb5819e03841544eb3820e17f2758c03901413abe305865c9d570f94030832f1d553ab60308eab87260dda30fc61f01893aa638c86b3081d3a9e07e85749d4b01841c9837a8c3f187c30580788c4b18940624ea38baa123a09ac06102a204d2750c0cb01ba0aa274fc4ab1ba13a7630586b69d37186c062464d818a187c384864d03f10c56173831483e707cc0fd4e9980c2082401e80749ca7018403b8e530c0d3a5e0a880ef041a09c43284e9580c200fc1cd80769d270c941514e618956104a71ec5d50ab11946030860f0da219440fc800f000a38f2307c0610c1e18bc730461d80c2054409b45f9802a031430e85f89c9b02647264e9185121592747c1c504cd1aa634886a89d1b014c1288e8b838a07aa6e8c0c50826374430d4e89851215aa743c0fd05513a163058616844f0b9c1134e838342391a740c091044d19de39086769cff0c3c1934e7d8e5e1a0e39086829cf703f412b82a89c7f025407e82571c7d39e6476889f061e22b273bc119023e234a2d2c5a51ceb16ec38687210e3d195e38286569ce7166c2d2470f8e221c3a311c62301891afe39086be9ce30ab415e4e6f855a0aea736c50d1b991cae396872b1c29180607d86008d030ab434046598e321962735c7090c99182e384860a9c6701941068e329ccb018c09a45fd80c617f2340c2bb1c260baa336c72d0d01196e32d866d053d38ce01d80748cef19dc15d46158e361852302ce33053d176e30285da9cbb181470a464b8c96396e38d865a8c9301947324601812a396a2ffc6a9018a180431245f78c9219442fb85ff0c0e1a9c72e4e698c3e031272ece5d00f1399e06283770c3e1a8e38486a29ccb07040fd4e63865e0df2730c075000604ca336c71b0cd9397e72f80c48c571c243154e5f8c561c2430f45fd818a187c2fe862b027119c62ff86709cbb001c1bb46278e32189a72dc049015539160318e449c63018c01e80ef02a201d40628e310c0d396614683229c7338e43244e57832604ca72ac29105b5394e2fb86270269394638c86489c9f01a404046358e3618d2726c1c5046d392e38c869e9c93031430f85fd0d460dd230ec71b0c39391e14383229c8b041c721c0c51c83187c2fe862b026938fe02980aa8c5b18b437f864e9c7b04cc03a8e3b8c4e38e638c86069c6f17fc32846f38e421bca0f9c651018a17fc31141ed83da00740f94e35838207e214ec29d1c6703143358e318e32186a043c069010d38be212812a9c5b01b414881c3040938ae06580cd064538a66e185a29c4f007c01981ea8c0b1cac302871d8e3a16ea6e2c59b1b89389606f83229c4717b42ad85e49c27384c34041cd839a073c2c94e21828a0b6a70fc59d0a26168a70ac59b1c29383e70786809c3b1c3470dc7210ced180e38786030d2a0c9a70cc297064d385e6f080349c2b16bc2ed4e138e5a19d26f1c2bd0cf316ec6f186789c23151c2e846c18e221b02707c72d0e15382e70585929c1b1c4433c4e0b805e00c42634e0983a60a3c1184e07851a08ba702c28b0461380e241854b06c20f5a700c5eb0b5937fe00d803106d537f60e381c5060937ee18083051bf302640e2828d0461093e0e2824f045d37de03480ff010137d608681249be7249c537851b14d137c6092802f03dd37be14f86490e3219aa6f6c309060937ae3528de98dfe18b26f3c099060a1ed206dc0d501b600d226cc4d91bcb16ec36e8de38e221c8a6f0c1c70392164a6efc56b0aea0a246eec40301c5376e24083dc9bb30f9420846c98e321b226ebc48107c137564b683091369374e03480ff0109374638c86b29b9f16ec193871f0e421a4a6e6c5a509a6372e38686db8e421b6a6e4c5bb0cca1c143924dc7890217426e2c5a50bb2370e3858dc18e5a1caa6dfc51f0b5136f62d3857d0575) (q (ReplayFast.packedGroup 6 0xc12311c09104de188a7e5c1c304093f261d98fc788fa118a7e2c2191a893f0e13e819d1cd13f060d082fd02ed3efe2cf85d8845f0a0c12481c5045d3ef6026808289b3143c26c472b8e561c2a6e5cdcb0b453eee25b84d69f730eec1db8c169e733ce41ba4fb78802178a754cea906f53ed621483390bc613e41c3465b8a56196a7d9c05702553ec604c828d01c53ebe082810718113eb60318e429d5f3abc7404fab80b600d27d4c5ef0bc53e9e26185929f4b029c1334fa387ea13ac1bb4f7381c2033c102801d010931e61fc8f7298ef31e42148c769cbf063472f81369f430bf47034f9f8a5e0c347cec21f05fd3e0e219843b06d5096e12d80fd015d21ae15882fe909312d426947e38be216b2097c10b02ed04a6097801b02510f2e1e5886b0fc610f44244f73866e0e1a7b2c643030d21be36e86f490d315142ba43738a8a17421b4c369003e0dca42dc5f10ba120d6199836a90331b1439143cb87961c347c143cb8796216c37988690fff14e47ab47c18d7e1b6c268858508311e7e2398347079d0f2e1e588490bea0f2c42484790a8a165c2e8879f1f061c3434183cb10921ffc40c88351ee621bc2d787c11eca1baa41ac47908ea3e6c41a42ed861e0bb23ffc4771f061c3c7b9886f0b5e17ec29d886887973e0c386879f0d5a0f2c41a863d08da023c0468f6e8797024c0468f9d08f6109c19e835d06c21ffc40c840907953e76235846f10323e6e1b084269f2f14f4298c71d0de214c27c3c14508613d6638386f70a65197e378865e8f3f3e1c3cf847510691e7e7b9886f0b36169c7c384771032166423585b901260234048870d0cc21a0c3798f591f2e17443e0879f048a075c4348f570a66216c2598f9986c213927cbcf8708e217d44244f958d0a3e4e7068e709f23051416c4f8f85560af27c6c4c100693e2e2e685c30ad53e26360841a9f0f0454047808d1f063e16386863d030d3e0e7b9886f1f03166c2d34f7f86b20f827bec70d0b4d3dee387841b0af6169a7b9c5ed1ee53de626084bf00691f06047809106121f0275ec2a51d793dde18485d09eeb158c0714f738fc621247b8c479093212c27b7c11f030d3db6334824485e70bcc2e84f6b8dee1c1a7b4c2ef1ecf19b431d4f658f3e14f443447e3836a1f8a7b1c5bb0aee169a7b0c71d055a19b41774f5f8942179a3e0c7c11ebb0ab41774f5b838a08c27acc54b10d2216c7abc09301223d3a7aac70f0de93d4e73a85a69ea31a1438785a69e9f12dc2994f4d80ca1a9c3518e371cd2002c0fd4f4b81260fc434d4f49803607aa7a3c5cd0b9e0f5a7a2c47d08cd3d0e02a80ac9e830ddc754cea900f11c6e031871b1bd604e279fc59703dd3cf601f80f104320e6c03c4f3b807e0e3c1bb8f399d5201da79bc04901593cd624f84609e67067c08781769e6313ac2ab4f2f8b26378401a84bf03e13cb60cc8e649e5711e424884609e5303b402283c50141196e11d865a9e4f159c2e84f2589f2164a791c3390b253c8624083d69c7338e40fd448d8d9e123278fc33506d53c762b085e29e3706f474c8e3903f13c661d180829e2f0fa434d4f1580d606940714f13850e0aa2788c5ef0932179a787c18118753c3607f8eed80963bb2326c27703820244032864c9e170a241544f0984f639a2783c4830ba13c1615883049bbb06a46ee4f0386560dd2780c33506dd3bfe0fd801306ed3bf613884ed0aad377614a8ddc85d30ab41744efb89b6164a77cce9b00e93bde1d280869deb386c12fc693064d097612f825d0ba13a6e74d86069de70cc41b54ef180660db2777c5cd0b8615d26f7c27109da37bc0fd4eed82c6393a775c67105453ba671c8e349dcf182c03c4ee588023ade19883869d67064c7314eb189de3ab619583769d470a54132c40101c5098613285cd04c118b671a862d1cad3a6e31381349d2f0cc41b7465b84de06fc32d8228866b0cd42c94e9380ea38ec72b4e638c0e39863138e649cbb012c7274e3d8c9e37a409c4e3182a2395a346ce5b0d1937c631581389bcf041c09c4dc587ee38f20f9c06503e5176e2d785da8bef019c2fb472d831a38c2113c091044d1ca60798eb68e4f0fa4730472584e63a4a390c3f71d451c7e13e8eb28e370fbc73147198b5e3972388c0971bcd1c2602b8df0826706340994135831a04d2382c18d1d2d1c0e1f38eac8e03023475846818b661a0237fc5af1b8901e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8a6b16c429a45318b6214c2299c5b10a6514be2d8852e8a5b16c429641f980ca07e2050c08d014108a6048822882df023c0b7437980ce0de21bbc06706ed0dd6033837486fb019c1be437b80ce0dea0fec06503f907fe03281fe83f701940fd413980c604e209bc063026d0eae04983aa875b024c1d645d78b5e175a174c5b305d10bbe2d982ee85db16cc17642eb8b660baa2ecc5af0bb117762d785dc810301ac04046dd8e221b72375c7210e3d1ab639086ac8cc31c84330463d8e4218f200ac70900291b5e38486ea8d371c6474d46998d361a62345c69b0d1519fe34d867e8cd31a6c33446438d36190a319c69b0c651b5636b86d48d8b1b5c36246b18dae1ac2320c6d70c811bde38286f68dcb1c1437246af8e0a1aba36fc7050dbd162e396858a8de31cb437846918d221c0a377c6910ddd) (ReplayFast.packedGroup 6 0xe4c1c88b8c971301bc5c490810e01328e037806b08611d6633f82c08e0301bc0348701084a1d645c1470180d2328c3808be3072a367a380cca300d20e4c3808b82994701bc3808ca2a15f168c70e82bca15b07040f9464984ee192278dc2091e3542ae3958e72a153081c83150a7804e005c2cc859706dd420621281672101049e2128167024d42965f3838d17b941c618790710f6d32de2be82bc971301a45c48cb7073a32e27cdcc8502f630626d5d06b1085368e35286a31bd239a40048e6497df0e345f74d49896e14e42694cdb897a13825eccbd9179131de0b382e297f7059c8504bf7896a13425f9c38f1b552e861ca8cbe8ecf386c160475d831a301a3accca3072a329a3a9c75307360e3c6cb47539b120e546c84749871e3632380c023002e04b2203c06f00d22e842038bdf073a365a205c18102f230e2203c75d07322e841c4874900de01ac203840b214a054466d43738b2e0dca205c4070eba2e84035815302a231da203c75d174210242058407073a01bc036806b002e00946a78ce71972041409a86291bd218543068e991c6634a46be81eb0472095c3808c668e6b120c7cd44ad8b36175a203c75d07320e745d084070812102c3a481670eca1d4c3ac85a90e1a1c2c35f8dc10e6a045406c80c900de01b4035805f095a107c3aa8599090610946d38cdb07c235245f58da31c2a1d9c2f685e10ba215c412c82a897d709f472f475d974201a40378bf717e6101c205875d0296059c5c4806900de01ac5c9818d020a01b45e080d901ae3eb413f827704fa2fec5e78beb0bc20c8c17e8db982f22e7a5f9c06900de024c0478bf308be2e7a3aec3890e9201bc5d0806908b201ac5c9840917f20e5c5f690a5171205343b287530a320d843ae4ba187260e44203840900d22f9c3a4806907220e4c1c58bf10712425c8528b8d029a0e441c980690e920e241c58bf1214a2e3484b8ba11b7142960b3842508b12e860c6810502f239945d0862908be1aac84f8bfea1470c3c70a50a18046005c092509f865e0eaa722c1931c89427633b870ca037406c2d44b6d830205e45b6509ba11a2f7a84cc06f00d22f7c1c88be6a0ff380483f4f41802600147a0509780de01ac0348b9707222e4a84ac3b506e1424e2a284dea1230d2c34e86088eb31d6420485470ea5423e037908f07260e64656508f80de01a45c4838b170d420e0358069210542361c983991b11422e3038e4b06e936e60378069211636e41ce8bf6a1170e4c1c88c02a11315342e85087823a107a79dc32b1e75421680882baa10731d45c1806b00d22e460a68b9098eb05440a98c749c7b38f40ff50818046005c095507f81b2035c036806b05ba0b6c1588322a0fb0c9c399c6990e652f661038bd8a0f71fe43a781b70f9d41e6037806d0ab6142283bc39519d5411e2778b7e8e9311143a481af036a1d623a4c7d703621d225d3c20f174d327e08c90469703327c5c08211192d41d67fc8e70a0e701b4035831b20e30ac416f4d0b80da01a48389073175f342c1088baea0e701b4034820b042e2f12838c06d00d230046a882091a5541be10682091a2d41b61048c00a0d701bc0369069897a141a7f9c5c91fe5419e30686a507260dd40038076a0cb38ec09b506384e207ca2fbc5f703f5418611b823120bf0ac482ec3090601416e0de827f03f53b9e77386b6a0b3012407d80829def013c77b505781b60e1a78ec401070d379e2f68f1c8ae7064c6f3456f8ade16fc2b95055833204e2829c47d075e3cd2828c0fb0109413e1fe904d86760eca825c7070dee14b2824c6f10ce9234608c811f11a1411e08f8754a08b1c3436d84d0a087156c2f150418b3a168a819c53f206540fe0258086a07b0d1481dc4b709a140e60a28443206940de2bd857d1ff940d62308c79086140ce1a1851909a140c625e84de906b138426f805b10690f462a1809f0e0e1abc1e846d98db21bc4296502f869e0d7c01a4ed780363b5a816c54103ba0a64123502b80aa02ca814cd311a7e14ac6a35027897a40961c085069c7338e403c50238b621f1a66fc55b0ad530ae2388f52984f337c61583b7184d337e1dd83bd19bd408613b869aa03f0a5c12350058902401280ec6c508313206640817b1825400623c9000a0371c3470d8e70a00b151c8025019857a19fc38b85a6a02f025400c8099005607bc1345015812a026413382610a9a3fa2809c4d320231b7c33d500f9c1a39ba806c17b1815402e7768c7e9ecb3d942dd50098cf239ba803c70d1c3639ba61bcc7f05ce30da3bec1db03c21df2802c09b012a0f72801c4b709a5400604d80970926119263fcc7f02f631fc04a809902f2303a7bdc46d0e4617ec3628f7a9fff026c04b847b08cd1d5e08c811f0ead3ff620d8ffb857a3fe633f86c69fef006401581ea9feb025404b8c7d030230c27f9cf3f04d13fc638386df09a131fe04a8099012e30cc0c08c7e9fdf10ac2f34fed897a164a7f5c2691fd3006401581ee9fcf3dac2974fe58136025c7f1c4a108d13f6e2d986ea986f025404b8fdb186d3f861568de29fbf026c04b84669d0b00e403b8e850e013f767c485fa986f320c0c08c369fb705e40bd8c149fb30a2c0e582049faf0e6c10b84cd123d3a567318e949fab0a147e54fd39266249c1a1891a9fa316f47e7c1d103a6164a7e6c59303a6))) (q (q (ReplayFast.packedGroup 6 0xecc19984268ef71e640f08844817b02f405a808d012215242a281ed0a1630fa3b4c01d003e1be611880e1076502f62a48c670df21e441da876901c20a3c1d9833701791da66338791076a08c401983b307fa0fe405ec5b10a6e024c04885090f1e0f2a05ac0bd0f261dec07d80cd0a921e441da8545016a00040498091205602cc00e8053046235b468a8d5f17a235ac3b483990f373b9c39347938f220ed43bd80cf0766007c2a480b28ef71e441da85490161142e285876983be076c3cd46f98f2214dc049808d012236e42a2885f03c2091433386b1079e0d1c1a1883b086a20122b3c08f01223d72282c051084d096e06680cf046200cc1d940bd8f22172c29b8093011a024405e8db90a8a217c0f082450cc6199c70686b1079e0cf41a38da9107502f629b808d012216c405e850504b6075c2dd8f6d0df1096e0498091011a31442a287910a920ed468a856704b635bc0248bd1042e142a2b3c091012634540468c510a8a1e442a483b51ab21da407d85668ed30234048809318a202bc024856797a2084c2854505817a15142a48093011a319c28280cd046200740e2856701fa31a45c98c470416142a2b3c545012602342b38b930ef6311a2b3c791076a02ca282c54918ce02f42a287690a0a07b43c94505811e02340498c3b0346319c5c98567050631a4635823109da00940e983cb1d820ffc2824793811a024c6238b930a8a1dee62b82070a151da63c883b50161142e3bd81e10ed102f62a287910a9216c41da8537016a003400080bd011e024c046809107f60ecc019801f06660cec19b845f03e2142c6198cef19ee33e4057825b01f633ec67a8b9d0716084c03c86071c960ddc3c7c4bb1eb1142e047808d18ce08c4066828f015e30f461c8c3109e6142c1e546f98f2214dc049808d0a9215143cd8f570df21ac41e7834706861e4c21a878e9b7315243d14db583c209126d4c4271b4f045416047918a8a1e442a388168f23151c2a48537011a02443c881e1103a3696122865f1ead208615882d6901f203c40a84491041212628881dd0a8221226bfc02f003607ba6bdc00d06e935e67aa85a683fb3d040fe4d778b22141a6bace3b00ed17de7a085f69ad312842314d6780ae04b26abc3471f75353e1c98bac9a9b12f42804d29860a09246fd4d27823e28fa48cc347068a2462685c0fb1e6d34160d1812e9a07164c19a8ce7898a00d2672c59b1c52175a656c32d076e0eaa633c1cb1c092ff67e7823697f7152415446e9803e0492373c28504091b5e1f384ef099606f429086e90dce1b5c3238e4b1ca21adc1bb81fb000e02dc0f28543081d2e5613980f91ba12e2e02a80aa96fb1a8c1ba47058a7e1342322c59d096a41142d141278a7e3732013c0270e0a049c034802700d6425c5ca412780d60e4c83b4027804e2fec1718027086e327c09344078bae370c2d341b9837a42a2013c705024e2e2c0138b7d072201b40348bc9087e1c140938b8b004e2df41c883e70296041402f8445031a03dc2038e650e6e213c3158beb1f5a191413881b91713180c2d44b7d82960414036806917fa2f141f6832f031a399431886a906fa13bc600402797120e24013801716fa10e41b54b7d9712049c1e9818117161c140348b7b07222df2127c2f1049d31360f584e497132e2c5c44b93811a024c6264b8b8e0a0e541c98127029601b46338d51171603bc1c9803b020a342c77c4b8b97160e4c1ca8d7f04ae2e4a633c393072a06046364c638302318a632c5ed0ba12fee0348bfb21322f8a5fdc705072a0e4c6cf4bef820a39925e0c19b1cc92eb65d68399073636da5d6cda5073a36a25c5c1051781101e25484068e0b2e2c093815301de035c064806f00da01ac0118017030205e43828d4d19ca3194681818d015605dc11c82e5175a38fc1268d271ace3a640de82771d5d2eb6035806f19ca01b46a68d7b17de2fea382cb8b00de01ac1ce8ce717160e74037806d1a9e049c5c5839d175a0604037870518cd2f0674d8e32974311f41ee47059716049c0648017015a02ac3828e3f049a0e741cc806f195a34141e98bc11a5235a40498209174134161ce839900de36a2656c06f07d20f945e083d308be369a5e0c06f1b691c160c6839d02a603bc0378bef0e0a32b45e083e51b691c160648017015a0e6403783d30e0a35da656c0931af22fee106865097df01bc011827104fa09dc6ba8fc11aad2f060c6810502a603bc02f8e42975b05e40378d04974309dc3964b9381b203241544b8b80d201bc093818117162de2203c4ab080d2e2e034806f00d62e4c0c68105029a399431786710192005c055823917422e2c5e74ba180d201bc0358b93031a04140a68e650c52396c0368bc101ae008c13b81c11d020b940bb8db89717032400b80ab047201b4037806917822e2c1268bad17ae081c13880f5053d2e2e064801704a202aa380c459071f120c2134127871e049c03780690e0242945ef4701824e0e3c5fd8700971301bc0348b8917da2fd41cb8bf897131d4c5f8838b18011d4e1c88bee8e0301a48478b8a871f1c041cd838f024e01bc3a9806f17f632e211fc23f01411c060378127071e36245fd8cac871f049c0378753024e0e3c1ca870102ce32d2380c127071e0e548508cb4824f1c040118017024e42045c48ba100d22e2a840cb8900d2) (ReplayFast.packedGroup 6 0x20b231dc08f011a18ec3f387b88c77023c0468f6f0c7619b42b381b50f4d1f9e7b78f670acd1cee14e82530e720ea410f808f011a2c0439d8d6b036a1f7239dc08f011a20ec0da8cf68e730a74116830901360ec423e8fc702ea1ce42cb85d10e7602a46af473b8e763f1a39ccfc702ea11f41d783b1045a0c24129821f01360ea439c80351ab202a4677473b8fce33e239cc7391ad61cea4a3c51f0a26251a6f7c1b51bdd3cc681e85a69bdf06bc46c4dd188720492226c48306ae113408584269627120c23190bf075e37447ac8def005e05c408582371d82109c147836107a615c42e18b129bdf120c2cc8463217e026c6f783b11e61432e0da8a1ea193287c863c1b51559431651490c3836a2ada798cfcf1e6143062f585e6a17f0ebc1d884830b32026c18481750ba242e400b844d0bea1f3c85ec027036a1fe2403c027100d1f3e01387cea177009c401444d89060d5c213844d024942e60ba822d0906356401a80a706c60f82840c5b10bf63be470686c10966420285bc1a1064542d608a82bc8be716542f985d09e9f14e47a750b385c62cc2709ce1305d142c62d98fe09c1f0c3c7398e0f05d138767388e1d1ce542a619d833309bd42960e981c509c142861fe856aa0c30c34830509986b240c284bc5a7211f1c3470d86bf1aad42062c382bf083a075c19e84e4a0ef42742d44f8f9f1e41727c4cef90bf616147c44cb78dd617ec3868e0d196e168a833c4450251414640c841ca08b0c6416c4cc38dea38341604cab998a32ac2ea8cc2a08712ec77c503d8ece1c32815c1470861408e0a381129ff317647f9c5510ad53f462f885749dab146c76a4fc394163eee0da8a909eff14e45084f6d8b8215d242dc59510b53da60da8a8c9ecb17d42584f618bda179a7acc02501b208da7abcf5d1c2639ba129c47d04a6118a395c72b0b4d3d5625d85530a693cc611b80d9006936961b281e909c932a61ac83a684a70a741294ca5994232a42ea8ca49adb107c21f8e76853b17d414e4cf59c1a0af2177c0c9014e33d214ec47d0961094e0b683af043e026c129829d1b4a170c67c8f331ba237ec6b685f10bda0bbc4e58a95140a3d7418786830d021a4c0eb8327052e09aa177c11f05de047c4ed89dd1f021c3470d82bd05560b7a67cc47d0762026c67c8f31004e3dfc3fc4f31845a05d423e803506ca0f8267cc22d02ea170c23e83af0762087c04d83a91e6233e27a8c1d705813d062d88d6b0bf63be45468e0d0b0e3d02798c84b1ad6210a6d2cda51e613d0608f82bc9e63026c1d78dd11ada3cc279bc59b1ea13cc66fd8f3317260a0c11b81d105bd397e0318e5e853b094c3f3829c9df316c47ac4ee7861e1a0274dc5af0dd61c3473942ef855a3e541774e298b3637323f3c7e71bde026c23e83e107623a6c7144eaf8e1a168a74dc5c30b7a3f4411b80d9050600d413581111df53a660d888aa9ceb06c44564e299bde170c7e88e289c870e940b54e29846e0a0c7144e33823e3812589cd7f04d51f9e116817508fa0f841d8809b0fce0d641b28035004e06d43e747e788fa0f842e183af0762026c589822d02ea11f41f083b1043e026c1d4835b006a06d43f34e2983de09aa702c41f1ff20b023fbc0270fed2c4e1b7801700b62c4c6ac47e78fb635ac3f3429d9b4a37bc14e4dfb83960a2c11b4def803a006c11b80dd02ed374606680cb046e00bc0bb424b8ba2092c2ba4db9821604b26d4c4bd20690a76129847d1b4a0a741258b92853b174414e8b05850615d214ec237005e04b4582818105393696129847d075e0ec404d830902ea08b46518cf99ab233d601a8cef87c2016c589c2a704d52c1658784ab16190a7657984ab15e9094e0b6847d075e087c04d809d04a209341e982530152029c6b68cf9053a16f46518d591e662c04272859117fa0a2c16f4b01960233d42d88f6f195a18ec29c866d1eba275214ec09b02da087c11c85d10b2e33bc6ac829d1603272c5468b0115210a760b6859719de047c14e4b018a7233ea14ecd6d1b4a0374136828f051604bc5898afd15f22c3c5868b0516020fdc032819d01f20a726d2cd6d046e038c01781cb031204b457e8af9161e2c345828b0100ca09f407b83e9053b0c9414e4cf599ea27626acc22b02e6038a677c843109620ac29c8cee99f309446ac84e7043e0ea46d285b119f206d45034da5836a282a6b6c28d1f82068401180e29ad716c467cc53919f1357e65180349ab302740b6811f1ede18fc70686c11aaf106c68ac589057933ee2d98f6099f312dc7ac4cf7936633d608f82ad1ed2061a677c5b1195b047c7b24c6b8b5e31a62cd8f5298af39d42d44c51846e0a3c2b745318b6214c2322c50d0c89311e2e28ff2987f03cc83342a381f20a8a61ec0651f851c6e0cd871a862b09e418a4c3b87ea3cc261cc20f1bdd08fe29c8d568087010c11f4753872a1d4a619c19702dd30c629c903c97a316642c94b9d8bea15d25c9c5470ae9089e13c82268e4f03dc393472581ea1c92390c19d0e411e4e1f28cac8f2314e47dd413380c604ca127c28d049d1dee2d990228a1717b482145058092414205ec0ad00aa1412059c77b011a02443cc88451b4a2132058c5490a8e02cc06780b0816715242a383b3003e02ca05ac0b5017a023404985490a8a142c0f68c468a1715142a4850a8f1f)) (q (ReplayFast.packedGroup 6 0x17c453f83b300662c16582823099f3269c5628a8719f22afa53fc5f101c21da615490d685ef087c1d481b505ee11e43b442f7823e087c1d48a7f10b60bdc2314a7f9ad63e2453f4cf983c2150c64ec5af013e09166e482448ed341847a046f9805e00c437c42ef8ed20bbc0198c4d86760ccc62642ef8766429406d41ad993a0ebc1d881ad08d64344177846302e63d9423a84710612026c41587e6997733e42b742ef835a11c465d8c9d013606b4235830921a20ec411682ef1eca0ebc04d882b1ab2118a65dc475035932760d68cbb105b11d4414c47108ee299a22ec05301590f2623b8a6c835b0c241e481ad10b6117478241ad9eb206b2125c1b5152506b664e824b035a2a945518a6d141616bc2cd8f530a7e2a640da859721b22a420d6c24b193a0f247d283a9035a2a9c50681b5152643642c68597153618ec2a885530a022a820d6c5b1035a27dc29d86eb0e1a3e0450741ad997606b20d9c2970ad906b61d481ad061216c41588ded05fe05d418690db0a761bac6e781b50e1a0a5c54a89311ce6098c28a81e721c62a3a0d6c2b10b620c2411c82ff061a436c29d871d0dd6373c0da8dc10e1a2a54414882d1e822a3470a8e73035a06cc137863b07ee146c30250db836a299a820c1df122d35b614b8262993b3d6464e4cc18a1a410264ec3c90496330464e90db049628ac4ff8a150b5e43642cb8a1d0a7e0d1c39186c51ad9436e18490db0bea43642c7859705fe0c3408f90bf157e2b14543853f0b5e16ec2ba86991c31436e8668ab6a10314ec29c89fa993b327465dc4791ec932762d88cc104960ea464e811f197629e455d853b0b761c1c33f86f7057a0b042c381d70a5a336c2a98ab29977047c65d811f0b6229ec7e1c53b1aaf16ec391867f0d8a355a660ccc1036a28a4515811f1975330625485b1193a092c0da8cc1140214ec08f85bb0e4619fc362841f08360cf42c482bf03ae139a660c5b1023e330465d8a02993b0f241258c9d21022aac55c8fc314ed425e2c4841ca10341842d883090b76047c33f82c1057a075c15582691bda02740b68caca0c314ec29c8a72993b092c64e81b5143a28ac4ff8fc3823e14fc7a8c5af068e206264ec3c904960ea47a88f8f0b620c240da8a1f193a28027c7c53b0a7229fa64ec7230e0e0d1c35886df079e32743c84f51849616c40da811f198216c44fd85391ef5330629d8f7a993b075c04e8268901b075c131473188620b54284463d867618f41d9801d0392033c05682688daf154c31d463d8676131a1e4cf590792165c86c824b0dae18f44068fc3045a327436b821f1f4a40ac398480d849608b41e486d70c7a165c86c821f0b8243448718fc30e630ea43988a6f20862a82398c5b107521cc429d90431df22a3c2bc8c2a8e630ea45388a6b101a3d5439886f5145e1c3c70f46d78be215d412484e1209e15aa31ec3c90b2e436436b863d218925060a284588c7b092c1e486d70b2e436431e8f7708ba047c1168c9d0aea0a5c4a08a2b1977166c84b4941823e06d455c8ab11282166c28a85a30e1a1c5c70d86991f1e32ae1868326992b047c81b8f308c7b092c1e486d70c791cc604d902f09be139c19d81e9006918f62e0859721b24354231816d023e1cc451585af0b3618f2398c7310b5e166c08f863d9ea6169c386863d0d7e061c1e3841e8e6306d455c46d78792165c86c824b0dae3ddc22e87310752087c64a4c9da1c6336c018824921ae0eca398c22d04560ea486d824919b64394870821f0b3a437c2a98f550dee1cc483085d89917322c0bd8c228daf087c1d486d7192b14ec08f8ef90b0a420236bc22d0b824344871859721b2087c7d283a921ca3d4412485691fb2138427384b30676118c1d982fd01b6016477c90e1023e437c2a98cab1982327464a8cbb0a2a144c36b50e5940206d453c50e3897a138426f81e90666036c1d94f519ea2438653a81b513f93d4608f830921be3d5437a86fb1c1a190c231816d1ede02747a8826aa1bf29ec0da8a02a1bb05b423150dba1ae42a41d950d98bea11e47bb50d787fa15c2868c17508c50f261e48f598bda14c2584c67d0cfe1b142dd85810839288e3228a228a630c6c2f343c9843e092c7d283a9161214c46b58a6d154a14fc2d787230d6231ac5518441087a290c5488343079114c65348a99208614ec54b8ef90a6212cc2a885009613087c12583a916123d6268acd1508392c266b590d1088210f41b48445025239dc86a83470a7e2c2440c50d593fe06d453b50d19ad643441a3853f023e107c36287230b5e42fc56250d1a19a2a1a7acc21f04960ea47ac843d088a23448688f89143a434e0da8aaa9f1316c47c450d193f6433e0da8a729eb3433c7ac90cd157d3d662d8853b1df21c8c2c286c51eb1433e53f90cd823e42fa821c53b20853e2629d8f889033206420f50bfa06e425a7eec11f1fb90f2620483c8a0970ac47d34fa5866e0fe41d94f59823e106a6afc3fd0ac933e604d83fd052a094a67bc5390dd533be01387f896033af439c81e704c5092e651809b04960ebc23e830908c605cc0ba83b10fcf3af4129873904c6071c17f82950add1ee62d884b70a723794269473b852a15c239ccebd006a02a4133463b8b6212dc29c904a84a73af47d280e284971cec23e82530e7218ec2cb85f5049518ee31d87d3036a) (ReplayFast.packedGroup 6 0x80c1d980cf055215ba15fc1d7067a38120d6cf590359096e25a859d1cd9092e2f685e2835b096c23e8f65057e096c23e86d9013606b4868841b0496026c1d887f71e0a17c42cb847d0aea38fc1f083651c2d092e15f81ad049628145068a0f141625942cd85af0a7a30aa125c6d9057e29fc12581ad1d123eec04d81ad04b611f4868841b0fee0ec429e8f0503ae20ac2e187f71e0a075c2d78575052e3cbc38b85bb1ce611c451e851f12613cbe334867f19f13c1627384e106ca3e32415c3b1105616bc37a86f70e1e1c1c7398471147a435c2898a8e90570ea42d7859701361be470c847110562a3c25e8cdb09be016c70b4e198b761a6433f82bb0b0e0aac77c852d043e154417f856f061a386273ac471151d1b6612d847d1eca0afc12d847d035a0ea46e485af1cea17c442d86d91416281c4b28a050a82078423885bb0c7619a433f85510ada0a5c67cc247131b060416046d98db23c1236bc98b0dae263236cc5f10b7211c45488a8d1312078425b8cf90db23e2a782cfbb0be216bc744853d0e0e1b7c7b481e119f13a260da89889ceb06b412d82bf1b923a2473a8e9188e2281273ace75141a11f41d48a0b0b5e14f42dd87070cd21b7c50381e10f72146c29e893303c218ec3c88551067a3c142b74e899d1211c45468a93131207842cd85a70e1a386c0c182c09d1316bc73a8e8915322a8c2a08c689d1339d429e8c6b049539d62d7898b131e264429c8c689b932a54654c1b5141d2bee74485748c033a442ba441b88fa180215fc25b08fa3d9415f42f585620b6a15fc1ad15f611d41d48769023e32a479785af057e259c50a853d0e461c1c36286f70df2284c818833d083d0afe12d8afb0ed2047c6548f2f08ea0ea47c482bf08fa216c2d7811f08ea165c86883b10136118c17a84450b261304651803506ca139c0eb82c10cfe16ec29e8e74857f16bc514853d0b761c8c383867f0d8a1bdc20d86f90b1228946e482be9f1306b44b684450362222a797ca2d143206c422288b0995306b412d847d0ed2026c8688afb0c020ea40da8f2f1952216c23182f5088a3e24826c1af11b532a623e8ca89e5f266c22281af111d32a6158904c8c030d641f084df0c021644654806f1e5d435e158909d8b2e3fb2826c59708b23fb481c4f2f8b2e0d641f084e700a63cba782c3e1052e02741234df3a13a169a67cc4b70a721e4419e83e10ad615d404e8551052e14b432f8246966703f42b74afb84b606b467c8769023e11d45998a1d12d607842a08afb13522b12599c47d1eca047c23a90d31be607842a090c315f707b4160867f0b762ccc57d82e1025137ce0da899899f306b412d847507521da467c85b1023e11d423e8df31e0a14f46ab4f0592d206d4258899499f318ec2a8856b0b6211d429c85fb0dba11f47828cf902da07846568791013a0cf41f04f898b6211d429e85bb0c8617ec706811f05820af42c38ef9043e08f411d8f6f1b9e05b418683069be717d42f890c89ab3146474d4c318a3230c236cc5510db1096e7ac825a952f027c6ac4769823e11d485f425b835a096c23a88290bea1bec12d81ad08ea20a423b8a7112fe0f243b4843d14dd1da653481e1096e16e42d0859b1be6373237dcc4d0ed20eca12dc25b1f4a06b437d898f154a29b42a18f89189a0ecc1fe8d4d05de2a7c551859d152d3e260d6825b0df6263c536809f154a2a640f085430b5e16ec3348247052e31ac7e88aa2952f16bc7a946fb84b63e940d683a90b621bec62683b307fa353454b8f890a7a1c1c37b86f90ed228242fa81b5151d3e262d8897f134a263254bc769141e17d453fc1b515291bee12d81ad0752435c7c483a905ee16c438386f70df2436c2dd8669152e078431d855114fe027c37d4a7f9f4a29ac537850114fe413254bca9b152e165453f904b0765436e1d4898b132218ec2f88ff2a1af0bdc7c4859b208716c47a9501f8b36168c28d88f29f1316c417b85bb0cd229c44c98a9d013e078431d8f51848e3d062a88a83852e15ba4d2c53b1f2d096e0d689a504b631341d983fd05de433454389a7158a150c04f85af1e81096e0d6825b134a2a0a6acc1e1068e2c241e782bf0d5e160c3834a839306047c4c28a83013e35642d78cad02da0ac418285cf08c5356608f8ac103c20d1c58482c09507260c53e8a8903c226a62d787598eb216ea4c2c983023e26144cf8f51135126967d281ad1ab231341d983fd05de35342d883a9219a261c29d87070dee3e244d586f91349261e2d8898715162a0c29e8f978e0e1bdc37c4f89813e3d06656816d0ad63c162e084629b93075c66d4d59835a356253fc0cf14fd356608f85b105ee355a67cc5f50be2266c0da896c993b437465642f78a720bda626c033003e31323b4c0e1019e1da237dd01f0add1be625d85530a590bbe2f8856a84b706b41d4821f0df20bbc12d8c9d0b7211dc41483c912fe29a47a781e10df619a412182971739327623a825b84b606b437c82ef043e3274633821f1f4a0ea467c4c9d931e2a945368a991306078464e4cf98b6235ac534898b20863e5c54b85510a11260e4c185410a7e26124c1c99f0a8629f217bc53d0a76260a12dc1ad04b61be4177821f0752433417b8a011452287c4b6853b096e0d1c7a781e110de135a17bc1ad219a096c37c82ef043e0bdc67c425b84b6)))) (q (q (ReplayFast.packedGroup 6 0x1382059c0b101b602cc23d81d904a611c47b2899b142e07842388183030a0b0433d8665205a250a31ecf651b95094e23d84711eca2ab20ecc0b101b602cc0ec847b1eca094c226ca17036210e4457425388f63d940da899b03c214e423d85b10bf6383436e8252883706bc46e41d9816211ec0598a1f1eca431a059c0b108f6118c06d841b089a0d5c2dc82e5075211c40ec80b3086628420ecc41b08e202c423d846301b611341ab85b905ca0ea435880b388f63d9405981d903c218f438685a90b4e33042cd85191496142c528463d88f618f20ecc4b708f61e544ba85190b521c3436d8e1b0de6134c2688f4f0a5a07640f1833d067e09ec2138e81022a197415e82af00291ac6058847b08c6036c20d844d06ae11ec7b28471132a2924358873983b624f2358c6b10af2161c6f946b188e216e41d486b10a262aa42858aaf0b36169c38687170de63cbc7a0852c8d6311c42dc85a90e2e3cbc14c893c889b11ec7b2844c8c7b1b6c70d82538f22094c160444d93f212dc2dc847708e226040f08435146214646e6857d20ed106e06d80b1089a11ec23183570c7a0f3435883a90c76154412585b10e72106c28c8c6913e91ce64b78d5912c11ac62d889ed0bf61c3c70f8a1b0a1631a451043cd8a720f3231ec5b1075218f42fd8e0d0e1e1ac431d8551049631ac6de85a903c214644be46b188f63d947ac8c6b1c3118f623d85390a7a06d47b28994889b036c1d480b10b6211ec231816d05ee3d94226863d096e18ec2a8824b0bf61b7421a8c69140640cc4fa463d93f625a4391809f0c821ac431e444d85ee02c42d885fb0e46383438786410d6211340da8f5918d636f40f0899c889b11ec231816d075206d4539873913290d5e2a38357089a109c02883e08e73027c31ec3cf030e094e19e8115084d036e058847b08c6434406d82530c7a16e423883af076216642a490d9061205cc23d809b109e2ab485c8ebd0e7212dc1338263003a0f4c0eb844d084e250c52781150a3a404c160463d84a6036c1d78549016211ec2cc90d908c605cc04d83a90fb6287c3f5863c8fb706d404d83a9109e18f4556425381b602c423d846321a2094c23883af076215242cc90d9061205cc04d87db21723af439c82b719760bfa3edc017089a33ba129c0db075e0ec42a480b108f6118c0b990d116261f9c2a485991eee0c243ed85ed01360ea431d855104a6154c2b782a71d7a3ae403785090fc1094e184854901361fc4129882985623b523edc54902da026c3ed8ebd0e72099c00e809d07a61134213890f13da04547c28dbe8fcf152423d8599075e0ec486c846302e643440da85490b323ddc2f68d6b10521524184809b10861f9a76ac31705fd35ae04d83a910aa2abc31ecebd08a618ea06dc549016211ec2cc8f770bda436486883a90c7a3e3c6e58d6b145a287c25b8ef90c76087c2a980db1449372e23b847114f135ae2cc85b11f1e1c7437883a9056235ac10f80db036a35e655d86f91565036e158830908f616648258593076613140678dcb01b535ae77c84b30b2518f631e80b093f311c47bd48298a7231aa31ec5990a924364414863d0e6311c423b89f88c7b11ec2a488290b323ddc2f68ed508f643446bc82b11f4a0c241d4863b1ad6154410f82ff0e6218f26bcd081056211ec2cc83090b62026c1d487db0e3a1bc437c8a1b2096164c1d984b3098a033c77c8035017a087c6bc4ed59406288423b90410f72146c48b48298a9211ec2cc8f770bda4364414859b1ed216e42388f7b096e3b5423b89289ef711dc5394f698b3616c40da90611ea518f631e8bd0905320a47a8c47108ee29ea414c82905620c242d883a90bf61bac70686931c3235ac10f82ff061a0c9c14b826304ce075c05e82c1019e04543c74e19836a2aba6e5c0bd1af309a46afc47b193b016c02b8426989315146264a978532373a177c54505dd2a2629d853914d1180e30185a2950335e437c4a7d8ad62fec2b749a985620c1a4cfc5391b9640ea4c2c5410dd51b8680e86e091e307840ef88f090d7379481d482b823e3dea414c53b0a722a0236bc30d10d5175e2a9859f0bad1abe08e90be883707843dc43cd8a7a25a21e4cafb1abd06b62c88500816306b42df8531105606b42a38545016215242e585370752106c5528a6d079216bc4c7809f1532078438386af079a3d9454884ab03da3122229c5510add106e22985b1035a15242a3882b0a8a173429b83a9130a106c0f089a90a8e29bc4fb84b70b62151c49381e10a8e14dc14c8f2f0dc616ec26988290a3a1144517441b8a8e15142a483a9132625fc23b863b0dae154420d49859316281c2d88a6908ee1c743788e1903b624ca229c82b035a16c42a385450a6e0ea44c2899f03c2114c4d4c477013e1c1c31d86651ea1114e4c28a710b36078425b8dcd0a3228bc821882908a6169c460870d02321d9a4cfc5370a9215142a389850b62264c4bf84770dd61c3480f4985953a29a42cd8477208520ae0d685470b9617142df882b0bce178c827846305f6164a415c1ad075220ac2a385450a92172c29b8475133e047c4c281e114fa26a45444a7d823e11d454b498588ea26124cfc47514fa2b044cf809f0b5e3272744cffb083d39b637686a6905706b429b811f08ea16c46ab46d983be23e220dc5471f4a152428085090676) (q (ReplayFast.packedGroup 6 0x263e2a08539131d33d62f68e1099df0d1c1a28a308c7b0ac431e88208db3078436c4cc38be232ee17085ac98cb04746ab4c4d88da04743ac4b138a8e216a580cfcd095d21ae2d8886a8cd319a43714983a10a400a132c06f04c90bde17b8982847f16c46f2823e958701440954aab89be016c0f545d98b4e370c2ec4a85a05e137a540cc6705920bfa53dc5af0b622b1253bc3fb076529ce2b0856a8cbb06fc00a865d1d01261e0e2898689c712f42714a518a8a336a513c54509c125fe4bf85430a76263a4bfca6d0a7a25fa511c14505bd280e00e803306d52676517846f147926664ce867f0576160c2be8f529303266429d853d1301266653b8543133124d649a85130a2a246a49aca410a3e24d23a7c0270e9d27f6236841e93eb0adc17f49a586020c0c04c82b7856e0ae401a499d8e2e3d8a4c3c283046125be17f8e090b25259e2cb854518c9203619983b28fb7166c80c46fb8976154c7cf8fbe8c7f162431f46d78a8a216a358d07d0bb119de26084bd20ad19161588f9c8c87152c84c463fa16a109a26ccde103d51026158831b06010bce3ed85770b064062129cdcd0e1a161c33b41d98afa4212093c115207a16a205ec30d0c050276058847b1eca259c058809d03b211ec2cc80bd0bda0bcc09381878a923dda093d0c50a16049c4c1850b08f6118c0b68187022a109c19e81b504a5049e53b8aab13322ac40f084b50a1a167409342f38a8a3ddc37d40bd813a02c40ec847b21a202f486282f308e206d450e89ff14560f4629f8c6a85e72ae453b8aab0b5e166c29f84771ea5061e23882f3036a061c4ff809f12d50bce31f86431c1a16ec2c182bc817b11ec04d854505e60ccc1ae8367076642ec01a80cf017a0f4418486d687a30bcc1ae833d08122a1c5628ab7134e29846e583d0881313640da89ff12d627c4515847107a310242d783d089b3285455c8a77133216bc23b85430d610d5e2a284e685e711ec2138dd10a8a357c27341d9816211ec23185990a8e0bcc0ec4253943a25ac2a08a2283b30274058847b08c60d5c85d83af0762434404d89a503b2094c1b183d3006a0adc322833d0b32261c44585af08e2203455f89a714c22b0c2a081e109b120360da899c8c8b151c0b983091d7a42e41334253816211ec868854704a5076623d835721760ebc1d8854701362ae455b8aab149a166c28c85a30e1a386c3228427022a0762322c59b0b461c3436d83af0762166404d833d06c60f4c01a82b70c8a222c5584645896a191426a854103ae25bc4cc41d98a8e05cc0ec82c106123af485c880c934b11ec2a3836104a7094c213499d943a25ac4f885411ab1261e0da8a2a83b32adc55581d9133125be18490b904d1259e21b80b0813b02c421b809c91eb07840ef88f4911f0a142b6488b898a164a3f3c1e103be23da3cacabb036a28b231ecc6705fd12be1828301051a08c2125c5cb0ad507662cd81e11e61061620484ae81671464484409d816211ec86880b3013a07647b2863d0f2a15142cc8f770bda06141d487e7036a280429d824a8fcf16c453c8ab3134a2aea3cacfa50a8a16c41d48c4d0df60ecc2f683fd1a9a261c29d871d0de235e40da824b8f2a28920ecc0b108f6118c1ab83af0762027405990d10136076440387e683b307641d4824b08f615141b0879108c616644b68a250a7a0bcc3cac5b11f2e28b2125c47b06c23d941d481b50495094e1f080511ba1092e3c885b1133614f47b5824a83b311ec2318357075e0ec42a290d10b32026c3ca847108f60d842138f650b7204543c883a913360764661824b956612ec296824b1af107660ed8942813b02cc058847b08c6434404d83a9013a07641d883af111611ec2a28361084e3d9408a85b908c6166417984710f22223c38685a70b36094a447c7911c361bcc160888f0df2265c0ed893e911f26740ed8944911711ec1ab85450b321e5686c87e708e233ba125c55104950766058847b21a23d947d2854507521e5462686fb076617b41fe8f511a9a07623cac54508f616641d48f77030a17b47a881d98b3616e423b8471150229d204ec0b3016207643ca85b10e4619041b0847b084e0454231854502da061c04e83e08fcf15140b9830921722c023edcf530bf615f467a4795816602c40ec83610f2211ec29e87950fb63d944b381b12072222a3edc0b108f6118c1ab83af076215140b990d101360c2458987cf16011e56058847b03b202cc1b087910f2a3d943ed42f38bda0bcc2f347db8a7a06d40d79039111d1e56058847b08c60d5c1d783b10a8a05cc868859901360c2486c8b13217a2c023c8c54520610766058847b21a23d947d280b30a8a16c40ec86b10f2a313437d83b30bda0ff46a687908f2b151423d85991eee06142f687908daf079c36b47918b6217ec3878c69144e16742d346b19f4a15143c88c4d0df60ecc2f683fd1a9a1ac23c8c54508f616647bb81850bda1ac60da86b08daf08b413446b198d63d4c129c59d15690766058847b21a215142cc83a90a7614f4358896306123ddc0c285ed03b2280c2d3825313f91ac629e853b016211ec7b286b1036a2602358c53b0a8a02c423d90d10b320ea41848f77030a17b40ec81b514f629d42d382538aa61c3438586f31b823d547df821f0dad07662cd859d150906162a28cdb03ce438a06dc4c103ce) (ReplayFast.packedGroup 6 0x1e12782c54b1e0944ae2e785c30b9a0d641f084e71c7e2e4a894c54910b5449e2d8853b224b11dc375512388e211d44e5512180623d14639cc7308c144762dc8d378a3634da4fac309134a08b44fa49a5806a05d44d245e384d203f405642af8942178a08bc2af022e0af2334c4710dd5135e570911d16c9091e2a082470cd2135a88bc39b073a0e545ad911716bd447e2e38467012e038a88ec39316c1265629f81d891eb0f4c7a1473991ea1ce44ca511b8b0e0aea88cc18115d9235608f88d49d5f1504757511780b6443a88ac3d306e13ce60798f38a2270274230486b8a7221aa6f3c4a51bcd444608f8a92a21f165c2cc8e96a21b077c7a8510b88ea378a884c5b31b9d406e08a901aa20f341423051059f9e08c2757c1e103b11f063e08eae9de30074778507d8852142269bc1df03b1347e2a684e0894f129c2f34d0f834641f25eccd0f17b22eca687cd0f041a082468f4d0f9a1e084c69b45ab8b560b8a103c215040e2f22881c59908f61742880c5cb0b9e099a87fc54b09cd43f60858462986b060461a4d859b0a13bc69c509189de2f9267ec091011e33f2196c03f065a0ef4848907981ce01e2312c18f01ee1892838c28f046d3da67b48d251ae6081c6a24f699ed208541058d349ed3345c1078d089b5711d43754c7d981a05ec63e4c3582f230d26c0c21900f935f601e807699ab07341024cb9997e0e4c65c4cab865e0fb41bb4ca3807201da62cc01b18b131ce0d1817698b300c41b64c2d829a304a612c04d03de07ac5f7c54d09bd2f967a683771433003400981f291bf237c50c81b11161237e0da81af11bd155e29e855696d711e42498462969311ec6b44253822a38720ecc2530af20762129c2530b4525667378958950f0f94207485589860e0c283484f88c6119c19d8a769097016c81e484789e613b46cb4843957e14fc543461f80c2187a409c19b17dd1fe604c828b01c51f5e1f6832f06e91ede0a9815118e51e5e6168b6b042230923bcc47b08c51cde07880788b1711b485f44f1855a1f6a246ccd502a22f92175c2ad05d50efe2508430853711d420f40d98b220b6a057c5b3055a162a02fc77900be213c01384410ff1017e6d588470b3a3da475788550bda1bcc6d58f69108e0364064806f00da005c3eb805f05521e5c5c98299102602bc6c08d371afa2d242a18c590aa213c437583bf1095017e6d58f69108e16742d187170d321c4c37287d710aa174c70d873700da01ac034805f0a92328c2a8884b097613dc27a81f720e61edc42182df061a1784193829b041a300c0c883f3091a055a421c5911cde075c0ef84e11085328e2a48dab1ed2211c2ce85a30e2e1a643eb85ed0ada0a5c65585e490ab36ac7b4806d00d62154651848521560c3483887d69b5741e428d8daaa0f301bc036850920f2154442a86ff061a43ee037806d00d6141c2c882de9b0301bc0368d811afa13cc69b503b8a92170c2b4826a9f3313fc7cf4c3f87ce30fa151c27505450c560ca83149dab14e476a4da58a9e36926e2c539207503ae2a58f98808703ac0214b9188f22e4206dc54d01b5278e2d789e29b470a046e24beb80ca2faa1edc0631b450f661ed85cb07b13ce61cc803f00ed04d60a88c3f072637a409a801100063ce2722c08f1c8943e60268e169ee317bc7b850f78096020a87ac54519bd43ce08f8e70a1e30ab480cc11920313dd62b08f748c0318042b550ef809e021a1efc09501360f7a876cc7907ad43ae0a382daa1d3157428050e7897e0d5426f50e393de154c4f850e18b220b6286fc30f1b9d43760d48322933b267423684731461436e8688266a1b337ec8688502a14b429411b50d18abe08da628c22f18a143162608a26a17b0ac471050b984d209ac15282368487088c1214c758a2a27ba5c8c49108c52e0e63a8b9117054126824852e8a5b0ab483043bf877e14b24f1c5b30b62278a4ffc5430a7a27fa84cc1db1201421610f82e89b1f025c04c83049b07360c6c785d51b2542067cb856ea07b026c81e507d83520c02837c5c30ad9418618782ea82c7058c1715057818e034c154504b85ae288c171494f8a3e144c4a7504398920eca820c05b09bd3c2e7cb8f0a955716440e38aaa9e9300bc7a4503d866600d2819ce6500121a6a818c28d046d40b60a28e2105b2407e1488204a03b0a542b250139e3a15ba803cfbb0b25297e52f851512492f565ea8ba920de3422801c1db1cdd3fee506830f13a13fe61c8839d17bd3eee1598fba81af01b406c80d69f9b0b1c2c94f97819a033c2b24bd59f2e2f527ddc2b500693e7e14982048bb3166c2ec44078b36101a33cce6f0a7619e27cec57b08313e5e109820717753e365f38d73041a35127c4c2b50b253e160a282dc9ef73e1c22c4bd59a6a41bc5ea4f6b821a164a797cf2f1a6a08445ea4e139cde0c3c7094f698ef214544234f638fd63d663b785150fc13d468038e7281af01ac06b832305b93cc60a484309e5f083c10c8bba9df30b8c16d4ed5896e14b2740c59b0e5e3fe270fc31b1c45384618d8f109be716bc2d88aa494730d1c51c4de58932142a6e8c669048d28e61a28a3883b307642694dcd8b26339e2618ce686a30d442134dc381ee186a395c59b0e5536f62a383e0934f150429c89a69af303e42074cdf8bda337a6b5c5ed0bc93566286851b127d))) (q (q (ReplayFast.packedGroup 6 0x3b418a8211042e088412f901517f617c442d82690b5a07bc170812505ce3ffc3ab8c7c85cf0064014812508d6034c04d8095011600ac04b8205058a0b3416484e90f220cf4210875705ce31fc61b8c09190e320c6448c8518e20fb4197819904f21882173ce050e21097e18a80c701a60aa410b821900c2026c04a808b00320264015809703d6097c68b8d1d19e2346c6208d13040a0b3416483ed065e0e5407384e9198e34641bb819304f217fa110c315042e086406980c70032026401580970b8616b4170822107560aa40f5825f19e2344c16482e71a310eae2e185ad05c20864108845104aa0eac00c8029024a025404b874d023231f416687b688a300640148125042e025404b83ab0e9a0464205d00d18f50eae00c8029024a025404b840b072a06bc22087508443088411287a9035e1d1a110c2170432018406980c7013602540458019013200ac04b82a903d6097c6788d1b1882344c68e82cd05920fb419780e70072331c4d48d190f8e064c083878b04f208842fc43158fc60b843a081af0ee5097e06980c7003200ac15481eb0437084410c82171a0d03b60108785042e086410880d3018e006404c802b012e03b43e489a9044a0aa40f58d070592345a076c7850042085c10c80ed0fde39bc33a8e1b0cda1a4c10d825f05d63b9c1868f1110e9097e17383268437384c800887481db214c0da87ee8043034c0158021043603b4102854507561dec12f886d0f0a1f2428b8809173a0c5422b8f6903ae21cc2a280950032026401581eb04ce44ac6e5867910450c56010821b01da097c43687850a8a0eac3e488730056034c102809b012a026404b868d0d02088c10782070f4a2f0c18a910108a22ef43b585e108c9195e1588d8e8757035404c809713520ac40f8901d20de0c12076c21b01da097e12f85f10b5a0b841d587e5035e1d821d5c0190052049401580d3040a195a112c099012e0892076c0d3018e026404b82a901da1f24112c2b11bd903b6076869705c503b64398785052e086c3f780d30756089443685170e7a00ac102809701da34f467f820b05ce3bd473740ed81aa034c04d80950116025c27584ef189634fc6798d4707da0b9c2b28d851a82178407683bb1a86065c30d46978436034c436802b040a115c0b3821b10da195e04a809716da411c2054457818e025404b8eed081613bc7fa817918f90eae10d886d0056034c10280c701321a348058d3109de356a10dc02114a2075c6a684bd0a0e0eac14b81f50132025c22b87850fde086c32a86571c361a5c73783270f920c344d444579a9a15a425e876d0a0d0eae1d5809501321514528855b03ae3fdc22b82670b861dac3b6c5ad058a42723b5c0d301a20c8c04a87c910ea1fbc1878ee702f62dd21d5c3ab0032025404c802b0a8a294443485c304ce07aa1d5c25f10e6031c00c80850c86208c29d87910ab60d7443a883f08e60eac14b8099012e26a43e488730b62437c3f7468d979e13bc5db440b88163e6a22bc0950132153422b468197ae13bc5dc44578612099a0bfcc0b099a305a010c02102fe097e0638019010a115c727417f8042097c43188730a7205fc1d5c7ef061a1e1443a85af01a603440638099012e0c8c1588d8f1bda17342e182a90f4a2e745c982991b96373a0bfc8730f0a21d443180950132025c4d487c90fde0c3c7f4817f04c21e9414c81dd0446344a0bfc7ef0f0a0a5c3e488730a7202540ef8c4502fe1a0212fc25f225a21b42ad85ed01a6031c53e425f818e0064700823d82d2393a0f8c099012e08f2010c099012e07c4010823d863626a2010c1f100422de412f823d22590c5604c8097176e0b9c5cd423d89d613bc2e980d3012a006404c802b012e380410281ef17462edc5cd8b6f179606fc11e83ab177a0c5434682268757174c16585e1171e0eac5e3425f81a6006404c802b012e21743e187e5040a1e040f781df1cde2e645d28ba31c360b9c107825e83e3008406980d103e21dac43887c306461f9418780d3003200ac102878103de2ef41058baa8ed707c40108b7909de1dac28880d301a200ac19182050f121db48848bbc8ed7034c068802b10ce1efc19187df061e08145de41f180422de40698019013200ac04b82b11bda07c43d084ef0ed61e743be820517451dae5bc84ef003200ac0f880210a22034c01582050ed607845d147a1803200ac04c8097056237b40f880d3018e21743d081e1040a1e0415486cb974e2e8a247c0d301aa15921d5c0971736064c04d8bc3065e0fb40168019091e1b3436586a30d560dd41d58389071a0ed41b68bbe88a32edc2958bca80432e7c22880d501a6034401080c70136025c233911f0b9e034c0688b850b22363c1914b858a0e1f3616785928f7710941b74451973e1144898462180ce03b431047ad8d460dda228c7e3012e02644d482e1170a1f3488487bf0eda1d1c3d4851d0f5a11440db87baa213006401581ef0132025c18787df22121dca3e6c019005607bc04c809710ce1f343c4910983be44ba5c2c09516ea00a400c8181024a2e120bfc17f221144c604b809913521f24431801900561e140f781df175644be5cc82e717492e7e5cf8e2297c3026404b830906052e7e5cf8e0110e6026c04c8bcd17c2156c2958be8973f156c164850896f3025c5cf809502f62de2896c8630a22) (ReplayFast.packedGroup 6 0x24cc3b48948904f2c340c08af290470ff41d947ef8b2a1fba40dcb5b077a2d8a408c59505c62bb23f7c2e3169902c61d98a7701be02c40bb84628f93165485947a180aa165c2cc87ee8f370274202461781de1e1430b810b0b2e166415282390f362cec5ad8e7b0492016c3e48af30f424254742479b8c2e042c2cc879b1022206c57781811ace2c1a40dc59700b607bc012859904921e841b883b5021608e43e48d671d0a2b8c01d80770c221af440d817915d1206e393840f15ea0f8c0d1813a9023166459a8aeb03022be4404c05902591e6e30b85970b32095c59a80550f361fbe19991148f37185c12b8b3500aa1fbc0858599054a2ce43cd8077007604b457c479b87ca181c3088e4b0d7a1c9c2078b3d076a10a43cd8b371d562cfc27484ef040a2cba30bc03f0c2e095c59d83990fde01dc30586110d6e20243f28b389013095c59d810b0d7a1c9c59e845f10122caa3f7c5950fdd20262cc817915f22006028812c8c2f00fc08585990c2e2bcc57583990f9201dc30886bd0e4e2bd43f28af108be2ba40bc8d6715c51f961db8a868c2f042c11c8785007e16543f28b3b1e52185c30580770fdf052c85947e5807e16643e480770c12060430a8d671e522c323e4c5990296054c7d987c28f8f44643e147bf8baa28ea3cdc5970b320074768413d84fe084475f413b8b2e172415385491d7a3b0404a8fea8217165409d8c7702761664085814b0251042e09e813b0212165c6bf8b3102162cb40778b1d02063acc3e3413b804600a42c78595054e0a9409d82e30f7e044c3cd80e303420b623cdc79b027a165409d82e30b2e35fc5988b5301e600c400d85990f920dbc5a68fd716ad1efe2ca813b05c61f0c08787b582f22cb23cdc13d0276054c3e1413b827a165c6bf810302961ed40c4813b0f362be458b803b1cca03bc6f4860d0f0a1efa3cdc13d007a00bc3da858f0276044c0d08595027a0b7c0d181890296040c2e385bd0b32152407784b10fca3dec1c4879b00ee398c59247e59f3215aa3cdc7b50b1e04ec089813d034616f4153854907123fcc3cd47b5827e008c0148ebd0b7a0a9c2a487b51d9215aa3e4c13d007a0f8c03880310036165c2de85990a920e243e480770c221af420783b506e20e9a3e4c4010ad51f1e3c28d7c8f8716541718b02827b0a9c00d87a9027a006c26bc443010904f656e84d7054e04f400d87a902ce2b5209ec2a70a921ed4564801b0f52052c56f87270d6e18ac09e47a99c9e1e9209ec10302f204f4596810f17822c7209ec59505c604f4099816915951e6e2cb8d7f0f3600f43d4479b81e6165c6bf801b04721e6c3df86070c12184432c86470d7a1c9c5b38b3d0302085c57a824d015a2d141da81bf081e10540f280c307ca11c431d82288f7f054c03b479b81e62c4457c8b0f042e1e6a3dac0230052163c2de8ddf034e068c08947a980762be23c2c2a70712135c3d4878516ca2d6c5af83950d022b723cecfd91faa09a23c2c7b500421e143d484d70712171c2cb85c90b7a166415382a50a9215ac56e8b5b222e0da43c482690f3a0f723dbc2e305b11ed626b8b648f53135c3d4839b16c91ea626b878515b91e962ca82e315a91e86019801f188d1e2e07480a08f0b0e2426b869716a5135e1c484d7072e0e64570869716ad135e1c487850a0a135c3c48b5d073a2b623c4c055221d135e26b8391073a2b6a3c2c5bd0a9215ac1c485c70b2e163c2e48599054e0a943c483690f0a0f7413490a706660ff4760836f003a1e2c11b479d8b1a163c2e4806f08020cc488780e31e3a007486c878b9a1e02723c4c38916ba0e7456c869716991e162e385970b320da402d83dd06660dba3c1c599029604a4171815316051e067d683db00220dd23bec77b1a4a35141048be68ef71dec108820b17511dee684821717751dde6f681a105fd1dce7978f8c8edb2aac0f6476b841608445da47618ec206c40d7890c8ec321fc0da88788eaf3f7c071474d8b2a3352173cb8105ce2e341068c9a8d9704440bb42e785ce083c5bf421b97b21d3410d86ca8ea323c4487474d97b2085410b820b17711d0629f89708e7b060465f471187260e2c5f8469781fe05a4044468d81fe1a0602780848c43047c84b8de28bf311d423b8a6a88cb2004228881a804300a400c80211ffe04b2010c62108ca00847ff85ff219a00843bb8515106d11967ff8019005629440eb868103d616c42ff8c7f08ca17e4294811f201208943da468180423ffc2ff8c95107918867ff80210c42047c34646218c42119463f8fff0bfe0084294852b0d021a36419851b0eed1a062d8809b012e36ac391872f0d8a3f7c7f28b9108fa11a424284ad104e219c42c834713f90c0e04d8099012e0c0c2e784668cf3047c88543df8a960f7a310c02110c2146c3c145ff88ea11dc2388811200a20ba232c09b012a025c76d8f0f08c917e62328c7f0a8a03540698095012e16c429585290e46322c6f185fb0d8a16241568e0d0582075c52884e70aca0cf420e81f10f69119604d8095012e3b6c64342bf8f220afc528445782320bca1efc48306c20f7a228c09b012a0d641ec43ab8a8e15aa010c0210852026c04b8468862b09e47d642e78422086464b425f8072149483c86ef0c2108860a88cd081db0e545d640218042034c06380950052006404c802b012e)) (q (ReplayFast.packedGroup 6 0x9e4734485398260b346064335866a3eaa41ecc13059a301a41bc3771f4613a42778c23181a3e7c00e8e4e904f1a5c609481b8716305c02783890e32021a408c3770f8f13bc6104625983a0f9c03381cb0386098401580ff1d72307400e808507120a14607809100da2fec13485c30612377c5398c1f06461c9c60a86bd04f218923e1cae303991ed607980788a4314841bb47a981f2104a3d0c2cd18251e761fa837a8f1313ac60b817f071a3e8c290ce6d0a411e161648c128f07024485647778542308238cc169182507ce07a81f28ddb0084610455787ce3072188c4ed041e19243298691062214ac2ab8c1a83e706440f943119dfa093e1fa83f7183208ce2148c1e83e713b410781f30122023c0058c0f181230e417e828d047208ca0f9c27100ca07cc0dc8605037607046058239181e093c7d08e0705f212ba09ec4ed062204f22abc18b0322307c22f8c088a47301c2178c1e862300040058e388547024c1f28ebe854309d407c83e700ce0e443bb83110546083c6098c0d059230540c782a11f460ca4006832f172a186c60d84ab076a29dc60f42a18eee0c441518c13041e30341648c15031e03e413a82a104720f9c03386a31cd202446338c0e86230c441078c13181a0b241928c1486231ddc275839104ea03e41f3806715ca0a7c38c83770d4e1a8c37686d10d6e14842918c3b0ab2155c6bc841308de261438e872f0de21ffc7348311090e385238cc27501f21ddc14f84eb07220f9c033800d06f61a9c35186ed0da21adc73485230ab2155c6bc84130622121c23787188eef13ac1c883e70cde1a8c1bd415d82ba022237ec6cf0df905760ae8c128c8f30d4640462d940e0c3c4e644d78882129e22182e2882b0c243bb440f80923a82113c11f141906fe08f88d682b33eec16c413b8bda129a085cfb9196104160828cbd077a3072082c3c5076e306a040c62b026501260ac8239081e01b404080490f4a2b74565814b01ee0634085816b15920b240c0810502662b5c5638629049a095c72d8ad3159e06fc18a822707c60fa4566813b03462b7a085c58f0102056402487a502ce0b64207810b0b921524323879d0402105402b8f3e882b103c2a485c90f3a080403685bd0f050126207862d082a020403681590b1e17242de82a7054a152416c84d7003a0124102878384d215ac2ae90d1063204ea26bc4d70f5118b602686168103056415380810c5919661bf90e88c8f166440046178b2e399a207c159081e2b4420a8b40881f103c30b81590c5b05143d24617881e0a9c040c08102be105477187c6882b165430b440f882a05642ca840f05c618b4563818102ce2b22316c595081e185e0b482e2899b007c1c344158b1e105416d858f0b1a095c12681d50b7a152416f856b0a92056412b84cd0b2a0b8c0a5806f049a042c200813b0342185c5658ad315c22b34105862c8c2f01bc04a85c7009214141d08035066e0f5c68544cd959e0e8c28244158f0a095c12681590b2a103c171814b082a13341058169159d13360b48acb15a62b7456d818d04ee03dc1f39090882b2b845a38b2916ca2d84786809104ee063407b83e703ca2c42207c58f05b507960828fac82b303bc207859503ca0b2c16482e302960564126861702161e146be86070c4e394420a8f1b0182082471a8137163510562cc8b190266200457e41e5882a103c2ca82e302c21e0c58f8279031e03bc30b81bf0122163c16f806d0296056401e82390f0a2ca46be82170c0e182430f86590c8e0f8c11381e502762c5426681a316422c9c3d083ef16451e0e07786170b2a103c171814b031a1e148328d7c882b165420782e302c2059c0a58159049a185c01e8b1b15fe04cc0778de90c1a1e1403b431581220c52207c1590216166420788011605103e20a8071022a05ac035840f0b8e10540a58159049a185c03085bd168606fc0778b530962069c09d83e308060ffc5ac8b4f0f060e4c3038d7c882b1664085815915861f0c30b87b5081e12a42e385bd054e2d4c25881a3082a009c24b813a882b054c07785970b3235f430886bd082a0ed440888d0881f056430b810b0b2a1664077840f15861f0c0a9845907122d4c6be87890c22189c35e881b0e4e2d5240dc42b02662c723c4c03d0d66181c07785950b3211641c480770e4e05445aa842b1639103e30b840f042e2d5a3c1c27b012208e432c869b045206240c8852b02762d541fd8b50881f052c077861702b209345a181bf007a0a9c11c80750c12184432386bd03ca20441da8783169a1e845a88b5307ca103c1c483930f122d3a408cf43169a1e0e2668b5682b3185c01e8785103603cc3c180770c0e189c4138aed10220564571816102662b9a0acc81102b2214c5734827903603cc3c28617007a1e0c03b86090c2a042c11c8e851e520ed41dd88370f061e1411c8827103603cc30b803d00ee182430a8f290c0e189c0858599030220f4096815900b22c84429c18d026d20f63c187850472206c0798e8507760ed430b803d00ee182430a8f290216171c2cc8b0701622c2a41bc5c70b322d345a880b1866602c2413c599104d1e0e2ca8782904f04a40c087c29037165440d814b05c62d4a40dc7850c2e042c2cc8239104e04b400f8059106e039c74283b50b8e1664058881a906f165c2ca859915de2bdc10b84cd1067) (ReplayFast.packedGroup 6 0x6340de81fb0c9e1b3c2148c1f07d23b2a0aec3db06e904f605b826d04ea216c60840b7837208f45b4813d0712307406580b70296020c0278c17072e308205bc23d16d204f41c480cb016e057460340b7983a0fa409e838901ee0dec60c80b7181a14840d08c1504fa0c942748c791836024c72f4521847a2da409e8389016e30342908271104e3042290cc09183a0fa407b8e44847b04f460e81f7873a308209ecc1d027a0fa40dccc1f06f606262148c18827b307407b8189027a07dc5b48521182a06940d081a9180e3ebc60f81b91cca18c435e8726837308f460e80f706f6306405b8c0d0312032c0a58c2d07463ef434b8c0b03723042290cc1d01ee04f411e80b7181a01940c4827d064a301c0d38863183d0c9605b8c0d183a03dc13e800e847b307407b80b7181a023c05d8c09033e0684603800f182907de60e80f703ee023c00080091812067c0d08c07182a05446ba8f2c83ef307407b813d016e30340c48c2104220c9475f41438422308209ec4e906f6306409e8b6907460dec60c80b7181a037c065838718f2007c60d80830126052c0a18c0717d630540d081a908d104f6274837b1832307405b8c0d00ca062406f81f7027a0e1c63c83311836024c7dc861a83ef02dc606827d03ee08f209ec4e906f6306405b8c0d0312037c06e839f1842305c108813d007e308c30f808f1812068409d856486f702dc606837b180e069460a827d0312067c604808f183a03dc0d38c1f00ca14845b4839310c514861bd8c070d3e057c290471987163c0a34fcc1d06f6301c0cf8c09011e062405b8c0d00ca03dc0d28c1504fa069c60f838910c5183e1c483a518423ac460b4521819602221bdcc1d01ee0f9c05b8c0d00ca0624065813516d2183c60a81a11812023c38c869f1c8a39a4351837b0712148234fc719183a183c60a81a9183e12ac1f380f7016e30341388c110e5a0e2434f837a8e5b30741f380f7026a209c5b44719816e1f1c606460f983a0f9c07b80b7181a09f43e3800e8a43052c044432584fa08f660a8325047a38ec03e4325834a0c460a88c06827b084413f813c847b06240d281a10c1e301a05bc7a1016e0c94611823d0196308438c8c1909d61484188471981ba1f0c10284fd18262b8c1bcc2c50b250c4661083251846301c1bc86a1182203d4188868f8f0a30521bcc325184608f4065801d0386393c0b4878918390c96603823d019603741bc8205064a3e642748c190a4205445b445219842052c7278089009a013c1c48c1702fe0cac60e83e70a410de6065801d06f202de05b8c068c1f3ebc732423d907a08f405bcb6902a202da11ec60f019608040988c210d42304410a8c131816013411e460f81960374102801d06f31c6472740b79842304c16682c9016d0c9606e820518423e6460c84e90312032c192837916d20e543078c1f07e61e84603883706f5183e0d381a9016f02dc60343799842393c77b804d09c605fc440432581ba05046038c21040a13a40c481370c6237a4354860d0e322da41ca807b000e0de2189c42d18310c460c4828107ea0f6c72f8091001a303c1be84e91fb102de5b480ef016e308c1888313042e302c7ea890d09d230641ca8873183e068c6048e310c6237a4354860d00ee001c3818c1c86272da407781890626302c01e861d00e90c4e05b8c2316d203bc4868c19072a21cc03e8c1f0c0e068c3138e3118110c465b480ef182a06246088273064a0864775860e816f2da40778c15031202dc1888c090346307c2ea868f06263042347cb6901de0c4460481a3183e02dc571868f042e302c60988731faa0b1460c86d189fa164a347cc15183e17541fb855101de062430786d11b4613a42f48fd50f0e1cb4605431381de0c9410c868f0625243606e84ff1f9521ce07783f3026a3072188c0b716d2093c083808f0312390205bcb69016e09ec1408275181e305460881a50342301c60481510622302c01e82171d250c4618c822e81e301bc01080e31f620a441438c0f181a304404881c110e603c4188906290ff09fc10883e307fe0fe42ac8c1f183a306c1ce80f30546121c209431580e2019c1f380f3062a181c3058e4b1ca224340b08c0703fa30341648fd9182a21fc60741fd872a084427781fc862b0e4c079814b1b0201f46be8c110422302c60681c3059a0c54603490d87ce2da42748ea4862b03cc1428391004201b40a583e705920b141028c1509d2066479d8c17062a302c6be86071c96189c38180111cc90c560cc8ae3066a016c0f5810304920c54607487f83322162350cc0710da03fc142820509d21a84727808502960e247698e430746305c60e8c1906560f9c1bb88378d4a37a409b46a190da308400f8037009a013c0bf8c1302d2305c6108c1d072e03fc04483a318320f9c19588370d421a9434e86cf06960ed40828a771d96307a3c4c2a1182203fc3c4804f0d02390c7274789982e0cac3c446fd8dfa156243ccf23070d21d61c4839b070e0cc460b4873804213bc2768c191d46308a311cc2307d603e4274826d085a301c0318199001e30341458c0f0c461b442ac85d50465003e0cc806310e239a42fe8e6b001e07fa438c009001638f2436c18d031e219e60382d51829187671d861c90c70fa474f486189da308242ec6b70d6618ac819485b80d203fc07148598122))))) (q (q (q (ReplayFast.packedGroup 6 0xf9442e41b98272308409e8c23047a304460e80f5080206e41d183868273308409e8c23047a304460e80f5004201a400284e909fe3034138820f027219bc3398e6b0d7a07ec0dd81bd1816013401a81b986620cdc60b8c1b072e1f9209cc139181e04f4611823d1822308427f8c0d041e09c42748c1d01ea1e2414f8c07047207cc0dc8c0a83e701347454139827a308c11e8c11184213fc606820f04e213a407a86491cd619bc3c48c07031a04e43c1417f827a308c2008c21004201a405b817f01c50776735866f0e4905fe09e8c23052a30541478c0f047a30446108293181a083c392866f1cd638d209ecc21027a13b460684e902fe0334166417f984204f427484eb183213b460683a3010a3dcc266413d983a04f460c8c2105423044413813d183230841508c11072203dc1d28c170c6e0f6c3518c1f0d6e0c943f28c1a827b308409e80cf07f2307460d8f41182207741bf8dd30d02305c1ec8fb909c605fc1cb8a3283bb154409e8c1d1e8230440f983ff183e12ac1fc8c1b15ca07fc12585490a8a151c4cb8aa914ea2ac40ee84b7020a091a125c5510ad617042f683dd14262ad453a85d508ee0ee46e741f387fe307c60e84ab03e624fc0ffcf650bea092a0f9c3f9183630740678c2106fe374c340817f07b23ee4271892a827b30840108069000a07cc09e8c11041e08546068c0b009a070c01a83310672309209ecc21004204f403480b701fe3b0442d8eb9181e0a1c606809103823054032818f183a07fc07b8e6b0c3507ce6108021016e07cc6068f41182203fc75c41f39842008409e8429183e06440f98c150ab2304407a866b0e4915662148c1f03e630542ea83f71842008409e8069016e03fc7608c0f0c92194c348855883e70fdc6108021016e07cc608828710b519ae0328c21004201a4002866f0cd639ac7a581fb20b6306c0dd8c0b066e013401a47898e4a1cb23bbc27107ce0e4427787a90d6e1a8c7358efe8e370ff4144885a8cb712ac38d463787ce0e2c756463187ce100c60f881b09561ea2317cc19181a09c403380f707c61ddc61183fd0806306c60f8093065e18dc0c88e488c3b304407a840107f2308c60d82050386072c6058c0f042a196a307c19b033a219a166cae319a90a2e0a8883c82af307400acc13059a0b24603861d1829003e0388810800b001460c81571812003c1f983ed183e117c60d400f983a003c31882f1051630340028c19028e301c03180150206006c0c681351f5a39a45b4814b0d46183a007c28b181a001460c8147180e00541788789184613cc0078c15050e18ba3c4c147180e00540818295051e305460781991d8d0a2e3c48285182203d40a38c07052230540cc828b181e024443f4789828e301c00a810305e218c42fe81990d1d18c60ab8c09005e02443188c0e8c1f183c043437d8f8e0df2318c175046d0df67a68a1906f918be3c48c108c1b051c4394157800a30642ab814705e2301c0c9808f00c600540ab8de90ae504e621480b9983a0fa460f4005828e301c00a8103000a0f8c1ff83f9183e306c60e819b012603dc2fe4005983a08cc07b8031000a0e1c2748147180e00540818ae303360fa42fe808f10e2302460681110da1001609c8de90c1a0e8c5b48005181a02e4608839f0a4320dc60b40b9805e18c4142890c800b0e8c5b481391bd218343178e37071200542908005182202e43184005871200540a1800500f114861068521000b00140fc4139828e301c09c819b046504e60a38c07020604e2318c147180e018c00a81030c620a1c1418c15181e06640488df105e239a2318c147180e00540818023005202dc071885b01ca30745b48151031a39947d68de900021834318490d849e308c27f820490ff00547624873856a044a41bcf3d184120460778b688f131ddc60e4787981a1cde3698c208e5b30541658c128e3710ac60f46d3816e083c1088c1110b62da2178c0f71839005600a82f118460a043474639827237ac3eb46378726206c5b445d38e36301a178c01504da00bc1788237181e09e434742f1805209b401180150062006c0178ae3056e081405fc4fb0b2502ee82e8c67060d00561368023005200bc05b8c0d04e209dc6088c0f002a3af41184015981a09f460a826d016e174c191827f18460ff460d840118320cbc2018c1f0046307413b8c0f04e2304413e8c15018602fc05d81030062006c01482e5056e0bf41788c09186618dc3518d29181606f400a803d16d2206c40845d384fe308c2018c1f183a09dc607827d182a030c060826d020600bc2e9823705ca0bf46048c330c721b4c245470387fa3f22376c19d05963052350c19110c51a7e276827f042207ec32986bd0d2221fa327c1990c16018c07b8859181e181c72581310012004434d827d04e63034608864f16d23f6427484ff0e063062327c1cb0d4118760cc8151000e187407b863183ee01da003c19900c603dc0008007000600f47328c0b0c6218ac7ea86a909d21c0c60c84ff1846186e1f582811cd11486106873687b730641ed84eb18410f6e60c832b07ce0e241bbc37706f71a8c35b8726864b305c60c832b07ce019c04d838901ee02dc1fd832518460e9c03480ff10b63ae47608287181a303c60a84f3031e1eb442c432587f602dc144885b074d08f620080b705121bb442d41b984e2) (q (ReplayFast.packedGroup 6 0x139203ac47508e22a4a00ac59105ad002e0258f18801303dc78b40078a9e001623e83e08007000c0048c10800701e4606868f0006307403c8c0d002a002c603813916d2054400280c3018203941408007184601d4303864f1cc101e66098003000a09dc607827d182a09fc611827118222b8c1538e090586164a00ac003019e03340638787000a04e45b48785182a09cc0ab8c10801300141398c1504e21e146064005800a30742ab8c1907d208ca002c009181a1e1400240098016301c09c8b6902a200240058c070006039409c8b69031a1942004c003019e03340638736800b305405b8c0d01e203d460b8c1d000a024460781cb0126306c00180c91096302c00480010016301c00a8c1100f2181c313905480f304e45b48213000603940fb807881eb03c400480010016301c0cc800301ca04e45b48c1d0732054472940f18016301c0cc800301ca04e45b480610d36181c60e801501e2148460840f18016301c0cc813916d2000c07280c9018e001457180151822304c16280f1181600f410981f70c3d03c60e18334802b04e400a8b68816f000c0058c0703ea30540728005016e1c7c16f8c0901730ac40bb400f88820b8a005c85302722da40a18c1d085a10ac60c8c1f07ce0644005827d0e59002e00180e506f9000e0cb8c190016000c1ff817f183d000e07a8c15001602e40cb8c1900de04e45b4800f0006303410680b70372301c0c9819b1812307c04b8ddd01e2308a07ac00b032e062460c400b983a02e40078003181a09c409c8b69041a03d40de8c17007e0e640dd861f0c0e002c72881f8837b07cc6078099183a02e40cb8c1900de003c0018c0d04e204e45b480f500c202dc19881bd1cd2024c60d83f91f62038c60a828f1846188c0018c0d10c20f2a0dec1f3181e026460e8197183201bc00780b7037a07ec1c38fb101c63054147862283f7003c0018c0d04e203d409c8b6900c202e40cb8c1907f2306c049820d0c0a08e407081f3181e2b8c88241f38172003c0018c0d02722da410680f50c9906f609c8b69001e000c606820d183a182c0dd8c17032e0e7c60c41bb807e0e643da41898332067429140f181e2308205cc0b9032e06220dcc313032f30740078003181a09c409c8b69041a03d41c983e70f8e17da001c00305262a0c0074003800630720bfc17f1825000e036800f052e04e45b480b71842008410c839d01c6065c30e8c190542308c20183fd183e306c307883d0c721f5c00186a90c2204f20cbcc21001e0a5c0cb8c1909fe15ba0cbc4e902722da41ce800f0542308c20183fd183e306c1bd8eaa801f30440078c2082ff1bb40cd8c06827b0e4c3da400f82722da40de800f004202dc27684ef184630641448264801f04e45b4800f00da3034108877f02722da4007806d181a084409e806b180e04e45b481510e7d04f6037806d1aee01ac16d8c1902722da418a8c1c801f008409c8b69000a02dc571813d032e084410b817f181a302c6098eb903860b241f182c5001e0cd460b839b037230641458f3a8373305c60a8c2307fe0fe41bf8c1f0bd20f6408287be832f04f46118021027202dc0dc81bb181a14240cb8ec101c6303c40882870122192460a8e6b0852093c61e8c1e837706e409e8021016e3ae41c28c19035a307409c8b69072a00840028ae301ee06ec60581c3066a305c31b803f0d5218443da41b982722da40dc81bd82ae30320ddc13916d20e5401e83e31d5106e609e8c2302722da405b827f032e3b0460788110c92394430381bb18320fd40dc41bb82722da443a813916d201e401f8c1706620e7c1c3419784fe04e45b483e305e206e460c83ff07f2307460f8c1b073a0a8c34f8197033a07046048c15181e0bf411781bd181506e61ca85f6827b008405b8289027a038a0bfc13916d2084410b8c0d1faa302a09ec021183a04e45b483fd1836100460c8eab0d5218443538e370806307c1f1839d01ee04f4606817f0f420c4403b417f82722da40028ae3000600fc01e8c171816070c19a82d30ba504f609c81fd16d104e605b80691842008409e8c2302fe06ec09c8c11051215740714139983a06ec0bf84e90272306409e8c231842008403480b707ce0e440dc829301c60ff43188c1b0d6e0cbc3d641bb82fe04f46118ae30376303460981dd858a02fa0ddc1391832308460e839107ce03fc60880e5019e03340bf84e900421b4c13881dd0eed05fe09c8c19184200840bf8c0d09de06ec06680cf01ca03fc3698c11183a1ddc13883e70722077632d875d17c906ee09c8c19184205fc60684ef027a308c0108069016e06e460882890e3630740718c1b07ce0e44201832f06ee307a0dccc0d027230840108069016e06e4071862f183906e6610820f02723064277813d18460a3c14a8c0f182a0774324417f8272306409e8c231842008403480b705263f647cf8fcb10da303c00e8c0b02fe038c04283890c4a04f46118c1d0806307c07b809102723064033886304de3ad4608417f812204e460c80671842039407f8c11183a09bc11d821507ce181209cc13d184604e40bf8c0d0f863e7a0bfcc21027a308c11e8c1102fe302c10a81b90d6e39ac13881bd03f105fe09c8c21027a308c11e8c1102fe307406680f5009a3f2c606806504e2083c0dc86bb0ce21e24603818d074631e40438c1b0296) (ReplayFast.packedGroup 6 0x21e184862301ae17242e780b10ce209f47ef869b010e065c38180351f76056416d8113040642da043c69b0c46173c18484350872021c384822104c10a0636882da844340fc08a84e90e0610a42ac8463091a04bc0d082dd044213fc1c185d50e420fdc14086fc84c302c4184862301ae170c2e7867120a63f7c2e687030862128c75e86d304c2029c05487570ae20a540ac46d39cb237ec16e469b8612188c06b85c90b9e02c421a867120a609f42e18fdf0b9a1c0c81a829109463eec0548d5f1d7a1c6a311c43905c515662ac8539117623ac44f88ed0a3238722acc8e511ce13c444e436d8b523e0428c8a628443052c3818221207e32840a68cd084fb0acc0e6870305b502c621a843701620c242e786d3086610e413e8427022a439446f8f810e1a386c73889ad036a271a13ec0870b9e0c2413e8439016210dc38186d3084a0ccc1b6804f05c62e0c46288cd1196225c109887c84fb07f43408c59084d021e21c808684bb09f413c8d30810f02c412e83610b9e0c2421b84350da60d542e48703084a156425180870b261b2c53b8466810f12141b08367097a021c31188c9119a232c4638553080d188e1718b828ab3173c1848703086a36a42e784630c720c24381825d06c20d541b384350b921734218859302221a6a12ec5cf061210dc21384390e0617242e684e709be37d425e818585c60a42058c3090b9e17341da81850162439c21c825d084e1c0c0fe8fa514ee10c212ec18501620ed41b385cd21ce173c18484370da6172438182e304b90f1e2ac904d142909767ef80d7200e3eec25e82908163061429d83090162111421e81291cee09741e3867d1ce2227c0d789b2878f14ec2dc86c5083e2a440d888d284bb173c2e485c30b9a0cf41e3825d09cd02c60c2853b01621c6439285b9219902c631183b50612173c6ff80b10d010a7e156829e8c47061429d83b50e32188c392834f06be173c7ef85c90e3e20e426d90068e4b0c243c88357139e2a7c0eb82ad126e145483b4623830a0ed438f81d70c451c7e2e785c30b9a13845288f8b209e118479a84a10c011c6e192856c8e33061429d83b50612173c4f08aa3055a047c06182bd067a0f1c33e90930c82213c0b6866e8e2b0c3c39546e988620e7c26f4341894235a42f3859303421b2a173c7032069097612e8002830b14fc0c282e7087e23442dc843d087614ec1848341217e2a621a0ca9b13be0d0452b42e7830a14fc29d82e70dd11c4608f8a0685cf061422281290a7e23441da844106d2170c2d682e7196a1d8477782550d2e324410b8b8685cf170c2d683b50b9217341e3822f0006342c12c82e70ada0a4c0ee874c86830d04061470388563ccc23146ed8ed2295a374cabf0dab1da454c41858612173c1da84330872061446f86d389422d2431c86bb9e663e942184185886e10e421a84330a7e1aec2cd86d3030a1214231816d0a7e3e0438686830daa14b40d8889c8dab14fc74c46d393aa43c446c41858a7e16e43958f810e2a1b543698185061e27b2369c53f0b7226f40c289d48d77287c55681b711c91aa65088199121d1a9e4e6876913bd1a7e2c78bfc8d371644037836d207a071c2704691894a3eda347c5911f9e4362340cc7308cd0dde2cf83768cef0cec381467387221c42338c3b12241090e29e82428427146c88642078426081a337c4751edd08361068fc48cd70fb484f45d3873a174a32dc3e70e31002e0b2800a86a3120c1a846518a8e3c82327c0e71945193601c90788c9301b43fc463988f6118231bc06921f118c60e28c508c5f152485c46258a72260a11fc53f047d188e23a8c948c3f11d4656461d8a8236d230dc4bf0ced183e159888a8c0b14644a345f780ae385a2f4c05506660f4c1b645d3807a085c3da428f851e3d6a2d3d09b1b2915fe1878f8113c115660d881b51159155e23783470f81148e25090c1059640d2290c2051faa1304270400784ae001a276c4710bf513ae7ec82fe83ab08040ea44d589023b82266c54f1eed10062cb908887b70d843c8429b823e0a6a1dcc5c30b9a1802110c22117b50e0e66c815117d10df629c854112d50dde25d855309ed0ce608f8a0e866b16542c9432584d609841849070862b01643dd43139c46156c70082c90a050c46212812885230b6416d829119a90bc6664815117750b3638385bb0dbe19fc151d11b09a50a86222844111290a7e0bc90608517283465d88a6851311b47a9426588da3192127c027100e1bfc405424b87ce04d2123c5691e4d09162c882b5056640bc849423d8b2e3694803423b86b243fa119cc2719b908be117892b1fa608bc1a0891e845f24647e9421988ea38ca10acf9d0b4d083e2fd857f09a107fe767901d05fd07f6883846683f7014405641f7924a146c52c415783be055c16041f3809a021a0e5cdd109a506f62a385f51b8d06e60dc8d551a5e082460241b98ed62f2c10b8d10833306640dc81bd09562eba0decd0d04222ec20dcc21704162f1c2558bc48333066469684ab1a5506660cc81b9041212ac6a941b98956300a0ccd06d1aa105060a082b12089065e1b1838e831317041f0417f9d7a15c20abd01109a9050e26183830a0104e621682da81eb04646f140f18aee315a064c0310dd1030e23a811f20ea107a04fc543013e11dc12240b784823b7415d40798a9a))) (q (q (ReplayFast.packedGroup 6 0x2441378e68895b19ac76187d68443153411080db205d12362c8850288af0f745c583d6889b269c4d0853d157d106e2e185cd14a209542ba43f199761ba21b1c1b1088a229a192c44506490cee1988691070d030e06189b0864b06bc44d42eb8b3a14542d142818406157c28142218442137a0dfc119037d08f62c89022816702cc28d851f13d902ce059890e84433de40f484e68307036c542408981a63eec044417f9bfe2022044ce5502b1021e1f885fc80bb0c2411c805d0da6021c044817f08660cec0c1822108ea229c4d78a0d023213c2110c5af0bf63834635823c8307283c2ac88b108ea115a0bfc43f010d0226043843f061210cc5c8816d067602240bf81af037e123406b417f8112021c21f8309067601742198b9102da06bc179847511ae123444c40898da6173c1848087086610fc21d8b911e66124419d805d0ab210c481a82e3011103d608c88d4811304a479982810d96032c0d082dd09fe32940448b8311a9030e0d784391135021e36983090676017404380c30ab20cec07a89dd06c62a5207ac2210b6620ac65440c3810e0c2419d82ea810f030c369817f030611340c185cf0da60c2402e8239010e118c242830f087203d4238841a81eb16bc2ed857d036a03d446e41838b9e060c231423d864a37520c1c30900ba1b4c24282390b5e01d40438183061e176c2bd81b51fba2a4a0c1c5af00ea17ec706832482ff05fc2cd805d0b5e30aa0bfc5cf0186118c242805f0946127c7ef817f080d030e184805d0b9e3f7c0b680c3090a127c2518d0502ee008c0c1823d0b5e15fc375872f095a05fe2a8817e8aff166c184833b0b9e11c423a84770afe26c450282ad08724064454457f8b3615fc89189c7086a109c39a89bb067a1c6c28c899f13b115fe8518e7d0a5908f6184833b047a11c423a82eb152908f60c183090da60cec02e823d044210e422b88a2847b060c184833b047a237c21c829e847b0c2419d805d047a0bae21c88de847b16cc156867914fd060e18486d306761e54184816d0da6017411c85c3010e060c50b8471055a08f20c1c30f0b5e0bac342868b1c1a16ec0c18e70864b089c73840c3861205b4369833b00ba170c061843508860c9403a85590b5e08f415686a913a115664f28aa706c716cc1fc43258612030c221843502da0cec02e88df18d6448c24683b8851711c44e3423d8b5e1c743368de30cf2046411e852d114210e44e8423d915e10e4145421388e2276a061c5cf06123ccc81a8431067617242e185cd01860c2479984310b9e11847d2833b13c6172481a860f066e01bc1d486d300ba3f7c2e6859102223eec11e80a907c23e2c1b1804f1096154427f83250ab20a5c109857f0bb201d46e7863b1451084e390821315751c860cc84710c76254a2bfc69b0dd631ac31d870d0afe28a2140c5c905011c7e6d884ab1b591c6e4ea8a11091a2aba38cca9308722372388c47118d51c262388a9482ff170c2e6817e8da70c2419d86d28dfb242c0ef8a068da701741848437088a10f44f186d307f21bf408c88a7036a233a37ec2ad1bc60ee423886e9835e233a369c6d3113206bc4d746d3a2461aa606b8d568d370ee418791228d2f164414846258d96382c0bb4623855a077c31243f988ea047c7f043b988ea3a4202ec05d0946127c184833b0b9e3f7c2e185cd07f2017424f830906760ee21fccafb0aea0c8c87d8ebc8187030c7928e830ad90fde546853915210db6504855314150a7e3b48a0e84271da454a408793b606d46ea405d8b9e3f7c18485cd08c61184799843100de0cdc02e80870882084c81a408780ba0fdc043427d8ed227da043c5cf08c20c242318f3308620cdc0378fdf0b9a021c109d09d19b607a47dd40878b9e118418484631e6610c41fc83370b9a0e1c81c86e905c6438202ec3f70b9e118418484631e6610c419b806f1fbe01740ac82d905ba007436580dd010e0e04102408780ba170c18485cf08c63ccc230843107ee16b416c82ab02da0cec0438fa5053a188c29c821321860db43868e1b0d060af415d80b1053e077c4a942138a7209f451489b30426244a311c6a70c4609f438887db143d188e8638e19091b3cdc2964171955a24f46df8a488187172436882de80bb3bbc2e485cf091a40e4307830908c63ccc0b38169087e11142188461010e0cec1fc833700de3f7c2e185cd04b2095475e8171006a017419e856b1e4a13fc15585590a72030c0ef819905762ae41308ab713b2386c1878e8081870d0406189368ab3156441945d58ed224ca2acc199155a1da4546448d8612173c2318f3308621184043833b07f20cdc037816d0b723f7c2e485c30b9a04a40079035091a183c46882e3087a15d414b825904aa3af434b8171006a017419e856b1e4a13fc15586a9057a19f470d86c50d26107c193862d1539123618482e30a7210f424689051382273c0ef83450431123673b8e710cea19b41758e7911be0c3c0d8826087ef0c242e784630676170c2e68e830e7642da1a0c9030a72241219dc5cf0b92170c25082af1ad2179c1a0832108c20ff4799833b209e05dc218802f1f6a13e489584c687071244258427d944214e451542619efe2852110c9d30ed2279206bc11f02322262058c11f139d021e21b80b120a6173c18484350b92170c04384a116920d047998fb50861) (ReplayFast.packedGroup 6 0x96c4468549053e14fc459805d0af90a7e69b887a84b722dc2a0829f1cde096c33a88b90cda388c18682e9044622ea38cc51514a51c1e08d8705835e06c44f545038a6e14fc2be89e689ef11dc2388a3085cf128417343bd877a13dc1dd83b718b513de6c583c518b90ef662f8d9b077a3632132ceaf12e906862c582da823710cc013c02713d213dc21e802713d213dc0d08027147e291408d870d04ca04ac51784d32249046e6608e1f1481009e08d802713d611b44f6850313ce151c66f89ef1212077c28887b913e1140e4f5846d025614fc1a3811f1031009e01381a10942107e23e9112804f046c4ce841f034204ac2fb87050a0617ec36e84a10a1606d401347059bce17b42a484a11fca430418e86ed89c615d22fbc1b51491009e48e8cef004e292a007c00f0bed088600782208113003c0444183801e060a122c00f04891b9e0078ce68dc3003c6e646df801e212a0acc00f02b11b0e00789f48d0b003c4d24677801e3de2339c00f0ead18960078f748bb7003c81e45b7801e401a2c5c00f1f750ade00782b68b0f003c782457b801e340a2abc00f205d143e0078ec089eb003c7d844e3801e3af224cc00f1bbd038e00780e2806b003c01a441f82361da419ac1b5149d06ae70f8a4a823710f40d589ed13e6046c132c4990539046e08d843f1149046e4f3834709a611d408d841f0d861b7c6f289ef0a1a2fda0d5c43f08ea06bc86688bc834306ac2ca85ed04ca11f425082af2182142c0d084690cee3e9419a82d185a210c20d0c1a10c4906ae0d5847d04cb128427a41ab84ca06ac51f8a2f0a7e29144f484771fb61c3427184f7836a28f2271c49309c506ae23a84f70dda128428581aa85533e9423441ab8256134c2fd870f0a1e0aa453081ab10d5143e6608a351496248428d80228a0715043a044f7892611e427ac50b05cd134e29f8539146d0a860db88b684cb13d44de8265136e151c66f89bf09ee26f427a8265136e151c66f89bf096a11f458989b9087a26ec23682a10a8201744ab42a182561c1c36f84d303be23f2132c9b9025614fc21e89bb04ca0a8227bc51111f913d64e184f38ed226e2011c473068e008c2bc857b0dc21c12271ccc10a1629021e8c23720e20a342f2432b8a8214e44bd424f8a36143449042158bf61c3c3608214814b02945d0413f857204fc2bf412b8b6227c409581b5149904ae21e85b1049e290c08f812a8553291451c8a56849f10e4219824e853f078445b424f8b6227c445d81b71499081e0da88b4825716dc2d885b505e6298205ec4931f5101be25090c080db151c6eb406b86560d22034cd2309563482013c51117ed009623d8426802f10dc171400f801e06bc012400f802e009c007874e80bf0f9c1ba40278886005c1708027100e1dd402f802703be1fec0ed878d0a9a075c012806d00d601a41038d1f19b616443fe82df0a2a167405e405f802e0b8440380270eea017c3fe851505d6167438687131c361b9415d8e6f0b0e0aac3d59073101604ac27a806f09ed04ae2a9880280df009c83987fd00da13cc127830d1445017e013906b0ff642ec28d911d0f71008e29f8556802f005c011805f053e1d5202fc44300dd008e03780230886105c64f4023a0fe01bc00b844308761d942c5805e802f052c0118017053e04ac841429f886a01be037811520fe201c011801705521fdc14f812a8553009c219843920f50a7e85f846d087e017a037c06b00d205ac5c1874e804b01bc3f0829f002e009483581ee853f0a7c03680690efa1dba037c4e9055216847b1829f07a201bc036850287a301ac14f806d07a20c3416e43d18aa20a7c037806d00d60b741e884e30bc210c2271c2a90dfe1fc21e8c4e91eb20aa63f585f10b5a0a7e26b87ce835706ac14f8abd0a3a297214fc5170a22295a0d5c9231292143c4a6417182e230045f98db682e3353c3398bf882db2c2415e85830b1241420a0c4c103861382027c3210275012e0b4842909fe15bc03480ff070a0a14042801901c6050402581450a0a057438d8445029613f402784e30a1610e421f87cd035605b41548f8b0a9209a42b5821f0b820f840b8882d0bb61a140da827d07a20a7a342c1b50ed2281a2edd0cb0d0a27442ed8a6e8d0b047c51c8cb1095632ca0b8c17113b6185e3b489ca82e33d743428e0d0e1e43cc73881710e3224c428d861688171b9c205471b8b8a16f42b546e7830205e461746a98e7a31b230bc18118c113761b7836b0a96336a027c04f0742021419883a1009e443c03480c7019e3eec368838682bb01a402681c30c2e1b9c04280c7019a3f2c0ae84fd0e360cc4803415d80d201340e186170dce021406380cd1f96057427d8dd303de1c6c39284dd03d614143968f1f05621aa2396c069009a070c30b86e7010a031c0668fcb02ba13ec0f7871b06a6401a392c355200d1aa620d90da82bb01343738085019a1aa47e5400d8f0200340ae472186120bfa373c3a503861c6c0e186e68e3701340f784bd184908ce613823318520f1467446e78dce1b4e7cf856e8d53070c6a681ee87d70fac209467998c20604653466b9ace2024272463b87aa3d0a307c05303dd17f62d785b313c9176e29f8cfa8453059c18841c1838209dc114457f82ea044a17dc1a105f61b2a2bec5991e0d156604e86388a0736844238d4489e3)) (q (ReplayFast.packedGroup 6 0xdac0f5833100ba3dec242872b061a07f424284070aa215ac2e0868086f3168402585450b2e13842c884bf03923dec242872b080e0c342a8837914450f662d083d908b1140e63a890887b3012c0bf8545028a0f6427582b50562138433585011f0a38ac766816a8a0305740b544ff8b162f42275c59106b511b62c8846c89a707cc87784e68997132c28a851f1171132e43d8513110512761a990928937008427383530b0d11b655584e0800f001c0bf85a1009615142cb802108b20d8439a90ff09be015c6fa83fb8cee051c0c2435b85b60d6c16c40078872001a1fac4db0b6d0f6681681411c41001e0bf83690042012c003835306ca162c2d081450b2e07247bd84850e56101c186855105be0de62b782cf850a33520e4cf810e2e1a64025859720260e1c14b80e119aa288c18685d903920c9c87141c98a3e144c1678378800f012c2a284df00420fd433b84bf0b2243fc0e4817f028a1684816836903d6059c08980071ef6121422f840707b20f5c2a882570e0d001e003901287eb012c2a284df0b2243fc0e4817f028a014c1b4837f14460c343958485086231e41ec437f9faa1b4a1bcc51f0a2624fa1b4c94f14bd0d6e0a0901e82ff1684025879114a2016c25e85450b2e00840bf845921ce16da0bfc439028a012c1ad84bd0f22294402d859706d621540ae837902fe05aa1adc02106471e44528805b06a6162c84e42f7864212742f342d398f23dea150c5511ad507f615881fc84f311e42e84203804209e20fec4eb1445012e0258203087607f213cc5490dd9080e02582a105ee09e410181b705a50bde286851b1ab2220c0db891085a7286c28a890e859f06d448842a18096110c0fe428988ee29a2101c203127909e6440851511c1093e3bc83fb0359080e28a8aa883fb181412786050e32247a0d6c47b03f902ee2518f3080ff3ccc234404b80fe10d4025407f8096110c101807f0176012c1c08279059e06b4711828884f3012c1c0807f017609e4280855b05131544242840711bd09e603f820309f610ac24280bb0b420b8c16c830d0e5602cc46f4203840601fa117c31f01c5080e02585a1070235dc0fbc42b1df106762e6906e826b0c5c18c80e280ff02ec02581f700fe038406786590aba0dfc2b784fd17f615ac2e0870280ff012c1c0813500fe0b4c218407f826a012c05d81f700fe1684171838107120672100c05d04d1067610090d10406142c0108f310646038c07280bf16962d545a78b5316860674033809104f2218a0a1c5c50b7a15d203fc1350402080c02580bb070240ac2858021028600d479880e300fe15bc1d384e306b60bdc4168c6b11bd04d602580bb070240ac2858d77026907de1c081f70aba1e6a0fbc2b1070240ac28585a105c604d40fb8551045e0c342ec88de845f0ac405f85c50b7a17242ba80490c7907de1c080210a0213f479882d51f1615bc271863c826b168417180210a12141c16b82db0aa2157c373830d1e2a176403f83a700b61dec4a2893b08da221a05dc43b00950296131860f04cd012e0258439009610cc117404b8096121405285510ab6101c0fb40a5814a07dc059c5ed055d029602580a5085206b2052c0b300961214395830d0e2a166c2d782a1028a0a24101813500420b6421481670a02163405d80a50afe1b82052c49f014902ee2d086a70a360da2052c021034e02ec071845f07ea151c05243f5804220b47a982f70683138c2b742a1826a168422c4289a0fa012a117c0b30ec2146c28f82a11491012e28581f70b5e04d4025822f0aa20aac158828883ef0fd40fb42898166166c7c085d90e1a0c3c2fb8e1b05760d0414489010a3627521a0c3410996126a117c04b026a168411784ff1ef50fd628f83f48937147c4de422f8096154428581350b42250416f830d0bb208ba025c50b026a168422c8145093613f4280804b0e361b4415582c5045e3e043868e1b216a05aa24dc1350b4211640a2850b0166123416f830d0ade0a5c19386950e1e3e0411743f58a32252a1b4d123068231aa117c7690a0504d6248843f0b420b8c09a83f509fe10c409a843f0b420b8c1fa82d3053a0da439b822f0fde02fa1fac43f0aa20fd42ec830d05ba0b5c2168d7687eb37942be84d2826b0eac1b4843f1bca168401082e30e76080c39b822f0fde364c3168497093610a421580e31b12334c2b78d8d01ca0fd442d813517b918b639d862d05aa0b3c2c984fd89fa10c21d5c5f5075518b61b48737045e360c26985030c5a24ba39dc509091a04e239bc51b0a3e22dc519862d147d1cb60a381248e0f172c2e0856c8c5b11cc35745f78c5a14644dc457d8866140c23a86ae86ff15741bf85088a07291c28c8a9c89a7239c28c88be88db11b4357429f8b5e16c4560426588ea11dc517425b88ea11c451e41ab84ce378430741a78562069c0d180bb05bd009e01384370237046c4f9802708660cd208dc5ed004e096c08d89ed0356140c2a0830912c106ae08d829f13d9046e12d811b03560c24195825b023606ac18489770a7a29520d5c5370bda009c2be84d30bda009c29b857d146614ec52a411b84b6046c2fb80270e0e06ac095850d0b3a0994392c4710b491c1e2f685990256061c23586eb0e1a33040d5c1b5035517de08d85f6853f34dc484425b84b610e4013425b8e0e17b401388b7112a) (ReplayFast.packedGroup 6 0x18143178f4300f104fe02e854d001e0514003813f0c5e0c642c882df061a40c46b68b888633017414dc59700f2164c3028f42827f01742a680070b2e0ac411290bd03fa164c1868319097e2e241bc8167052e04fc13582630cee028c17e84f5093e11a213ec27d0a761b9c505421589220854003882d05361c6474d88de892315142cb827909223cac04e830a842b001c21f8709105a085438cc5ed18ae16cc2d884a10a6202c41794709905a0a6e373897e81e303c42d286e71be508561ab843f067a001c2d4870d0d7e085414d897e842b20b474d82151b910d560708e2485ef0d9c1aa82f68193032401241d585660752275c4eb09c11c0e3b4891a8df7047c49d46e7823e40dc84785a2849f03fc13540c98192093a1e7c477079d1b2e4798543124d0d060ff834084f317d413c428b88ee0a2a076c0ed074e009a361c30d1ad51abe0e7867701a60812353c5c1109d1a7e62b81b5130108be190822e8c973fbc16f41c19c6a192c0e046999f1e210a2b8cfcf07a10a9615285708a2719dc2894463803a02aa14ac29508c51a560638082827b16cc2d889e0807b00f409e468f8136031c22b4463a16e43742314685800e315a340c4750e110b9e23d843505cd19c665c8b8c8cd72a8c5508553154d178e2f18262855310a4154466988c611a42e590a11f9119760d881af142d0ef646e81b5115d081e10388a48727026c04a83bd0fe9042e1c98b96820b04140858cae8b4f0e14202436f80620dba272c545098213921c9cceb0732338a124cbbb1a7a0e4c6a041718492261a076c0ed02e114ae5ff8bd30a5630121adc35b0cb914b62d3852d0e922f8a32ecbe71b3e0e4c6cb452da11a0e2c5ee44ff9b32351c2778da08927407c16d42f78cee13fa05ec2f708f2384424980bd08c20ff41d98b6b006205da1efc2b10b1a162a091c52d02f239c2090c3df0e6a03ac09081230ced152e23a854a841f168c386870f0db6083a2c2c585083909a604c809504d119662828bba8c7b152480b46378ffe3b547a7827b0cb918b63b48a888bdf16c42f746218b6233da307c47108ea233a302c549019a0a9c34f82628bf3138c13145f78b62315a0c3c5ed030d17be29e866887d737bc74c8a10834f0c640d340f981f20faa2e2c58f0d1d122e1f4848a849703bc1254587893a161a2c6c47d0ce115fe0138a5885ef17bc17b449d897e12722bec4750c4114862d88fe6839715040e544d1850a1482004c1910011122e0c8848a86070c0c34244b98b66402211fc473047d0f1e5f086c2867f0cfc25c84d084c30f1c29c8def1d3209822b1c5f5030d157e054805907c1093e0d683b301be04bc127455d9fbe1b822a5c4711521146e2df85c304c5119e23a8e7486bb0d741ab417382e6119a20ac4e3049210521cfc39f08610a2623a8288863b0c7409d449b8ed2126a289c5572125141e15c857e82ff014c0bf450388ea11dc53843cd88ee11c4494437d86fa0f3450e44d580ae00d2265c53d1581126e4c7898b0a7a2a62203c475080d117623b89fa883311c423a8a8c87f711d4238893087b30f644b8853b12f50f6629e8543146d0da60da891c84af095c2b740ed81da1d4c5f6839717e90d6e7fc8be3072a3652132c47b08c2119c5e884a30d95085610a85810831080e22e8262809717d45c9400f9fb20f62003c503001e001c02585a1004215142f6804f1bce0c7c12280e310d203fc101835f06d20d6c13282e286d3165c01081470cee164a132c443001d080e1d38443085a0da20c2c4df209e0aba007c5030096165c2d080210a8a080c21c90e7001e0d9c2c583fb17a1003e0258503040610e42cb85a1212616440c281470096165c10183570a8a439c010800f0049080e0038503009624d41018f11063610fc26a82648407140c00385ed09960cec02585450b42126c5018f7b0406289c2c885128407001c6f3804f0bda016c10181ea8937140c00385ed09960cec010831f009615142cb85a106ca0d4c2c585750a420fd42f685450ad6126c81584590bc2288a265c04b000e140c2a285ed06ae141c49a851b087e099626582650d5d146e02585030a8a001c6f39093097e0e1c26085910b423dec289c4590bda0724511850d8bc215aa283c5751c7e001218fc31f0ac635aa26ac5970a96135402e830a8a07001c87a804a89bf1284230441b85621bea203c477124d0dfe019837e830715340c1437f8062007c713854d06fd0f66102828504c50f2652d853d12f1001e02580070bea15141ec85750792095423c84008793001c2fa804b0a8a15ac1ec83c909c2413c79543c98bea15142cb83ab1726101c1e48ddb04b206f2203c597083606f2132c2650a2617e21ecc0070bea012c2a2856b07b23c2c2ba43d994a2389c528879100b612f42cb80210b6d0dfe01085570cee137a1b4c021048a165c0c241c9840a3e7c447400786d207242d0804b000e0084122854505c60d6c0a3842d04420dfc71385970042378431b8557074d0dfe2a2802109ce43142ab43698096001c010824521390726221800682ff02ac71f9080800f05fc00384cb039206bc28141c98a3e1d82003c4390b420f64171817f000e07241b4437994ee02720e4c04b0b420de42038591097e13040e48f7b090a1cac186837f1445117622e8266880f16840258545212620d45018dff00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d04139827504de34e46a38d31096a312c1dd80431a1207143c98d3b00b608345dd8319019e031c19883a1006a0e1c27c8f6a841b083432644b59a62350407d8bbb1a8a174c68482511bf10e5e1c88d4101ca10341dd8c4b01fa1ea469a40019a82350c1f48397189603ec2338bbb1a820e4407283fb00c21adc359860b0012000403b4467872235040728412872f35046a183e901ca02342168cc900c6066c0624391871235040678b41072235141ce8397177634ec07f80fb066210a469a8c4b070e10b46a184ab0322332403184b504e609d41378d391a8e34c479282f908cd12d66a083e9011a0394062446784de171469843919a8234f41c88d44873734ec1cd8d44883310ac17843fb885a0bc21dcc17b19e50c660c08c9884b7128428542438532076c2dc86610e190876121900f0cc5072e18f80e280eb20b410e841908d6072c589825b00e9087641685ff0b2e152c18c8467043a1e4218cc82d08d6072c5898075000e259c3408e730e1a1bcc2dc84bb0aa61764297830d0c8a1a6a12dd11d07f5087625e83530b25072e18c83b90d42119c1fd829903b6087420c84b50a2221240e586e30cfe263210ec6a108ce0ee41fd81db053220b4895825b0a2e1a9c32a870d043a0bac03980750fc60b8430746a787f60ee40ed82990b7219863308e1b19f11a861dc86a10633017418c46a187f6170c350823906160ac42e48fec8d4316e420c8d3700ea32ec0d7860e8d3f324c5c6820919351a5e51281af11d206d421f8ab28b0316042c18ffc8b0b1b142c241138b22044a291c47d0a451a560488f088963100c25846858fce25240ed89a08997132c4d1466d9ece19ba334c6bf1c3636ac107c475041d18de29e8223209239c22f1c2990bc518b60038e288bc7076c1218edd20050f1e00c8694824719fc3458122821f1514854810f104615ba0f3c1e903ce00d2087c10f0c5a117c2a290a90bc607a41e386ba8bc7043c31685e31d423d240bb45e38c5a0ece22f809c86cf05ac1ad85e2821f18b42a2809b0b2e289c2738a5107660d9c33b810f04410ece2a28a27209e42a41d980df1f161304273862d08be18dc6ff809d02ed18de06784e706be0c0c7a190b91d6908862c882208c5b151431b84e10c5a18de2a290a914ee1a9c334462d8a8a42a4849805b0b2e026c2db430786161db418345bf94ba29942a98a60874f3e941d342938a8a17c430041dd8526077466a41898b7e0622312c8f10ea2076c4b4460580b6015485c429b8cae0a6a2becf1d0ad50d1e1a3857c8bf30f941db87288bef0244810436f80360dba2f1c9f3035e22f22bcc06100ce2f7a2bbc01b056a3c021f9cd3d07e6350a267c35f069e133c2ab4571815236f2296c54d21710bfe7ec901f05fd140e2cb84bf0145136606d803503d2161a051c58b014600d2267c14705a2022410244c58e461b14626908703ae01e2248c121002912362cc8d5f09b10686026815f03410d4e1a983650b150ba633685510d860ba222ec11f1545101e238894287a3047c49c43cd823e26421c9c1df0f710c66238847513110b9e0f081df10ed0b4615a90ea859f16cc2d8889e855f0bd416d82dd052a123214dc2b10dc10a262a7804f1bce17b437642158636208205ec015017a08544fd90cf002a02f414d843305110a6e10a8015017a001c21986e714d109f63868e1b0d06048a10ac0bd002a0854003829b086627e413e8119055e16c421c88e2855f085414d8433002a001c05e89f918ad0a6e14d8215017a005429d843321a5085600380bd002a0a2410a85f70da9085605e801504290a6e1578015017a11740038a1d0a7610e414d88aa855f005405e845d219a281a0d2c3a90c6d046e23c8562817b02f40d2811b1a6e0f3400382ce8237069408d853921a9069621980bd8236001c05e882d055d02f60d282d1017a140a168c11b000e0abe1578d3704fa047c49342af800e14e43738a6c834b046c00382af0b720692157ce730e1a1afc70d8e9b0a7229b4107c11f0582133c68a411b88ee0abc00a85a10a7e001c1078343023610d423b80070a7e34dc1078347126e16c434242af88ee0abc003853f059f09f41078115067a0092157c0070a7e3a6c69b820f068e24ea107c20f0af215dc7f8429b823209f20dfce9b037e09f2145c11f04fb32dc2bb8583215d075626281d4847b03dc3504221859e0b7a10ac62d0da9069669b84071d3504fe296839281e30b442c9401594a20052051c1470521005600a80a305ce12842ac40a3802a10cc21c88df002a10e451385970b4203c405185a10349028e02e85450b2e0d9c2f1809905ee10e40a380a281e3001c513801506ba10cc2cb85a101e23ffc09f8439034b028c064842b0ab104fe1b38677028e1084212823d0b5e05d481a84850d3e1c5414540f19ce61c343988e9b13fe25ac893896281470b8c34b4079867a0d5a00ac21500ba15342cb80150bda013c6f384a11fca14c42b885f8802b01e405190c5042a01742a6800f0b420b8c00a82b1044a0b6c0a3822108b1028e10a805d0a9a165c13c401580ba15342cb862f053601740078697002a06948188e4704c501e610a805d0a9a431403c80f106420c6c2f683d10c5e178c04a82af01461892078c43f105a001c0788007042a10fc416827d218a04fa03cc05d0a9a003c51181fd0b22) (ReplayFast.packedGroup 6 0xb02006c0d10346044c01a400b8806178480e400985fa40c2000c00100d6312c0088d3b00120ed47a140098012332401e842d001601ac6258d3d001a09240af9058801b003469f832f0d46017c6a0403d807a350425580f7001a34fc35b8dd88013002464c803d1a8212ac07b800d1a7e0fbc20880810d6d0046005806b189600f46a084ab001a34fc02180270cb1002e01e8d410956003469f8043001634f40088d3b004e0e8c5dd4011801634f40358c4b007a3504255800100223d0a005c38900d6312c01e8d41095603dc0068d3f00020cbc01f8d3b00be1a8c005403f801a34fc197803d1a8212ac07b83ef076e103435b86a300bd002e35b800b1e8500f66a18429007e00f403582490a0a312a01ecd43085234f40068d3f001200f464c403f885234f40068d3f001232641c4803d88561f5c05c8cc8801b01c403e8d41001a350c25583e901ee0ed401f8ed8801b03e403e8d41076a01dc69d800d19e6023c0c58067007a030404d800104da038c0d48d3904ba09cc69a824d08c608c2033c38b07ce019c6e1400d807a03046a080771a760e2c1f380f70136010c00081a301c609b42158cc9031a003201ec07d1a8201dc69d838b07ce03dc1da8d43095600f2060c3af00f902e66f5813280fb350403b8d3b0086342c5dd8f390c0e00fe03b8d3b1c96189c32d803f1a7901de03b8070807f10a46a180091932010c216803e80ef000447a4071989601ae0048318807f204c66440279e723a742fc401180860e241d08bbb1a8a03cc00586b70c1601f40088f2e8013002421f807080170ed41e980c10819002600484430015004671f877c8017002c09440098012002c8334009802234ec005845902ca2eec004800b08b205945dd80110735002601f80ef008601dc30886bd1a8200243938d4280230044005880880230424664800b06de004469e802708b205945dd824b1a81009e02180011682111487b8f6b1776136c6a2877d072a21ea008c05900162d0474b833106d60ed40088cf3101200bc081810d021233247f681930662010c63c83871dca34fc07083e31cae18a431a86ab02de0eb417282372051004600580591b71002e21a8d41001610dc21c80b8801710e46a084251a76002c20b8043000222d487b8bbb007e3ce430386090c4e1a740358349069a34f400884c9004e10a445f842d1a86121c7328cc8801700041c583991a7a002c5dd40b9884a34ec08a804307820f141e18c4b20b22eec1cc82f3117901c6219812880c304247174043829600040218bbb00c233240a68e5d193101866a2814b00862eec6a0842d1dee10ac69e8d3b1a860e341bd865a808701c4178842d00e2054c64c82f10212052c0308cf3024a0144021406180e210641f980b91a8606440a98c9905e2042407780610002025c0cf82d701ca312c04681b102ee3f0409a8d31018a122413d86cf1a8e1ae41fe8d41049234fc1dd840c81cb025c097813520a607ea05cc07105e202e462582b102f63ccc67940b980e2054c64c805105e204240a58124800302e46798001008705ec62540018086000405c877919e605e464c810d100102e600080cb022202e2021cd4101ca34ec07d804317763ce43038e4b0cb603e207dc419008703e40728d3b01f6010c62540e59a8203941f380f9885234f2072c0011a8203e4214842b1a7a33240dd80e5177630fc6f4818e81cb06ec69e80010722039406580ff1a6a0634006827504de351c69885e105f239620ddc14b1dee052c0008bbb029e32640868e2e831f395c17d8cf281f334e41c880e5031e03e45dd80ff1a6a09cc214842b1a7a3324006814b1ded03e66a080098852002469e40c187ca34fa01ec03d0819010e6a083c5072205ec679845f095a34fa000cebb000100f635b86a30cb50026215824b199100066a08d430956350c0008d3d0012312c04680671a820e4411e803d1a820fa41c880c1177603fc69a827304de34e469884670d6e1ad4351861500861f5c69f40439a8203e40218d09038a41c417e83b881f30ed41e28823066634ea060c1911a820fa406086cd0911030603883911a821a8c305864f02960bc40a98c990212196c7178d3a807b351c03383911a8200f439386b70d6603043648555091503061c886a30f3900f60468d41072208f2004c0011a7a350c0048d431a7e0cbc0c880fd1a6a019c6a083e90722039401e8d3116fa13c201ecd3f01fa03ec6a080cd018200f41288f5a807b2eec5ea803d1a1103061978d4107d20e44845400981fa34d46a083e90722039400486070c22392c35e80c1081a03e419483b51046351a004cd4107d20e440728009082503061c88d4107d20dd2004c0671a820fa41c886b70d661a8c0608d7b0011030607e8d35168209d46a380c1209e164a060c0fd1a6a09bc69882751a8e03ec5dd81bb1a8100066a08d4307d200041068d3f066e030462580fb01fa2eec69a827504de119c6a38d310d6e208c30581bb814e0f4c1478d3b17aa06ea060cd431a820fa406086190d7a119a060cd430002083469f8337018e03045dd80ff1a6a09d41378d471a62208c1da8043030211f46848c9921fa071426a40c1818235041f483970c0e1b24244439780e20e441fd420d9a820fa41c883970d6e1ad430586ab0c2a083469a80fd01fe312c5dd83fb87f6193a106c3911a82)) (q (ReplayFast.packedGroup 6 0x168c38689d90e6a449c4e340b9886e276c4dd89010a3e16a43868e1b086e276c05584bd0132075c15d82ab17a102ae4ea80b913b626ec28c85a901561c3205cc325136102ae4ea89bb120214740ef86db1a922762053c0750072075c22084451376226c0f9811d1c0a0cf43c88901113601cc4eb8517113600e408e81291719011e1718492808301040238b76813303ac00a40958612106a030c5f500c1021e818820281034104270407d8a7612e2030c4790705017e0eb80bc80a7014c02f85c300c2007415884af076611f403e854707ad01f620f806100aa0ac4029805f0b8616f42a38b0100ef117c5d04061856211f402f85ed1fbe151c02985c3083e16f40308f4502ea157482981ff00ee02ac1ee40778a8e2ccc5d040618762117c15b8b0080bf11f4889805f00a611f40f6837300c23d1c02d81eb03da165c6f0406188fa017c029854703da0dcc1d7845f03da1db403083070a1a019e84e860080c30714582405f80be0184033401380262452033c47d00be35a48298a510a8e1802030c175012e161a02fc54700ce017c04e845f00ee018415889a9062e335405f856a80c301842a3806700be027422f80530c4a12144d4830d063601f42ba856b052e154419387330bb901f636c894b03b6268a030c54708fa019c02f809d08be0ebc03e89a9063636f43008087055e02040ad8060810f08a4205408198860604647407d80a6151c02f8081013a01f404380fd0931021e2a3806700be11f404e845f00ee3bbc2e8408180be128c04e407d8a8e11f4347402b85ce00aa03dc739036a189203bc5c90b1e0c12033c05f0766019a035c4750dcd019e2a3805300be2c140e981d1013a019c2a3856b0bc20c042e4859280cf014c02f85470762027458281d318ce0ebc2ba8601204a074c0e8801d08fa128c28780fd17a213746de405f8a8e2e84029847d0a8e3a9c22b405388fa0c24033805300be029c0b9806b105219ca035c47d00a63cd2033c05308fa3f7c02f8173014e08ac79a80e280a7107c184854708fa117c1d7806700a601ac2e840538612163c0248d0f20ba0c1427a80a700a501ae1d7841f013601ac038c4a309c501ae03383b1083e117c04d847d0612151c0358dfd006a1b7c2b8406b861209ac28d80a9045a00d2033c41f07620ebc22f809b08fa0c245898547005e006c15c83031a1e0c1427a84e3014e09ac0a3860d0202058c0ae82f480bf151c5d040538612151c133826b1b7a08b436f403f81be033c07080d517f6126201ec4db084d00e601c8a050be20fc201cca9300ea001c54885b1007a272c01f8a9518ae00e44c48a9107ee14ec2cb8a6708fa061a01fc03d13960ac401c898906122a44549800700ea39cc74d871307ee1b9486b8a8f0aa60ddc2ec81f5061a07f417182d6807b28145488a93000e01d401e8a951d36383c293803e807b014c5028a93000e00f429b83f721ea17b46b58a8f061a16740d98602807b2a442d88a93000e01d42d2859d151e43d401e4053940a2a442d88a93000e01d42a8803f152a014c2d2859d0ab62a3a029c03f152a2a4401c8989105e14ec1448a66807f0c3c2ec403d951a34dc4984039940a2a4401c89cb0dd216c429e844500ea2a4c6348007152a169418d8e230b3a2a3a01cc5e3126100de2718868805722440ed88808043250c50b8ab71336178c4ed4013836a250a000c05f008600f4220859707120b4400080210072004c003837f007e014c0158c4f16e638d46f08e51006a181c01b805700f610d4001811d1271014e009805f0002110481380070d2e13bc010803d04222f7c1228138807f017c16880430042004c1bf81e7038a08d46fc88208057017c01e8013000e0004264838900562f3471a86530dde1492015c013000e13241c4825e802700e402f8001007a0e245f3802b002631840338d5c8073017c021802105a2165c02986770306389c2db4013805600f45f3805f204e010c010800109920e240e28e8d099e31846c880390c9a05c419686070c1235cc6ce8e510d3a09c40fc801306960ed41d3402b8056051402f803d0ee6010c16884351f6638fc33c402b80be008412282da8043017c000803d0712025c04c808b012a026c0108c6117ce35746ce8d0101ce09dc0338773007e00ac66b8da10326041c04340679dd2193201fc389007a017c813806700021dcc015842d007d00ae04d80211b3a02646ae809518c2035406980190056017c813804303ae15942b4845103e2367c0f583bb00ba100440f87af08d614a425c4067813600846ce809518c211941dd8d9e80bf00f41c4805f09d20e042bc8067012e026404a809b004231845f38d5d1b3a365c68080e719560fb435286a31bd215cc66b82d51b0e065442c40678b2e017c25e804303863e242ab879080bf010c7e580d30386133c84980431f96034c0e18e2d1faa16448708503028e014c02b80dd1f3e067417f81770c8d010e01e8357144e29442a2835f0086135c3be84eb028e1aba026c11f02d9010e1ab835f088208ec00a835d127225441a78f83128624b4239853b0b6213142218884807b00f41d28356807b00f40ae9027008603fc43485ed1f2d010e0268042807b00f40ae804d00be19dc0c18513038e15bc07f8df71e26288a02fc04d018e010e2218e4e807f211c27f403d82ba135c168401181ae) (ReplayFast.packedGroup 6 0x152421b8019086600341c78028801b108402e8269006200ec2cc800d04d60154017857a801b01741348599008a1744018824d03aa005c2f4805501fa416401d8019086610dc2cc8bd11f4e15ec0a38051003600f400684291d72142201ec03b17a213f401e401b8036169a028c4fb00a1011600c805d006200ec21b859904020a0c5e88fa70ba22ff4032903b007a1b441718ef7054e0d6c086804505b2052421584050c91011616a8b82807b142421680448013051c306800905bd00c600c8433002e10dc01d805d007a153c0cb835100622f4426381cf00a30b8c3be8760807b10cc21b80288033152400c805100b210cc21b842307c200a200cc01900ba09a401e807f007616645e88017039a131c27e8485086610dc66f82e300ee056203fc03b17a2006421b82e301b1016e5e98bc90a56070202bcdaf1b760e64601403d80762f4400c805d0b32108c2e8803d008b16ac06c403d80ba00ec5e884c30066003a00cc433086e1cb401484830abd005e21c8017000200ec5e884bf0982427421b805d0b320a448168147007a11fc241801903ce00a200cc54d00320f1c134861b09b604fa01ec59900764274148814717a2153402e8045084e00f413482f6808b166401d909d0522051c5e884c1205a049402b80c68077016c02282b505660ac401d405b8872011415880c8807700ec21c8125071d011602282b3056a176c158859104c9011615982b100ba016c068403b80ba153c054819700ae42e2018d059049e020a001c0450076000a017c43708720ad42cc804705c60b4405f856e805302f40ae401b81aa125c25283ff0806033c070848500620ad400d8029011210e42228dff06de01fc84e808508720ad4017820514460c340ad816504360a5c0af41658026001c85586fb0ce1057e0dc815f0d2e1e5428b855308ba19c20afc007215619c45c4833882b703e40dc85bf000e42ac0754089806202242ca843705de15da044c0d5003600c4041814705c60d9c003815a8063051c1cf8031094a110421d8443090a0ad417182d900ef0c340af40318062051c00d802901aa18341cf81a300ee038c26b808880ef059421a8ed7028e0354306839f02da151c03b416d886a059476b814701aa18341cf82b507aa03f40a1856f1726177c0ba829505be077416c41658086058e018801b0052165c1fa4047828e0ad401780470f6d057e46f872b02bb19741de415b9b3e2f9c66b824b1b2d03561888229056a00bc01480310036110c18a8597213a028a03fc59706a63bea027c0d51bce17b40ad804f101a12841df853100fd013e1ab831f1fca43d40ae815b0a8a013c6f3815f02c6055c271876d2095058e2f6886906363f9406a8357009e379c27190431e9205dc7f1415fa1ea165c177815f02ae424c110800b0861057e2f687e305960b1c325415d840a3f2c272415ba1ea379c2f680dd06760e1c25f909281ab3f9409990f50a8a379c06e849d02ae0e1c07e800506c2128406a8f7a82af17b443441539ce201ca0a7c69110f105360a6820b04122f4a0a6cd33042e2eda09cce6f00e504d6037904a825311cc3754037806e228c450889f002204460308072806f228401b889d022204a2099cde7009e072a094c00703b214e444f4037914200dc3878107800e16a201bc8a11ee201cc0838897002a11bc0eb80371112150c4cc40378e8e17b46f3804f006d041e3a3810705122222083c89f059e3dc4039853d09d9004600381290a7604d400880bd0266225a008c1290a7200440da88aa802304d42548011020e06d44494011826a001c0938e1b0b4212a400881d7027100467a88010826b014c09a41398476116209ac1290a7614e40938e1b000e02f446281d71ce61da415d870b11820aac6e0909d118e175c24285588267075c7a84129800e16c40944107800e168412981068253166c39241278b363df2090c475023e077c16081570b0a19f2089cdcf097216ec14b81d70d164214131411183be0422086c061040d04260308760820f0d8421a870080cb014c1bc404180ca17da01dc03b008104060868d6681f724241b4843d01f303e4030891c81f312a407c891d121206dc21c887a81f31c0c49140af84fa27a204cce6f015e075c259809881d729943b48a4681cf27b40758a5714aa039c4de857f0b36001c2d1870d224e014c51940e781ce27b4075c1af088a22da073c57f14ae001c70e8d27023210e445b40e580ea1b9c01c40df80ea17ea06ec441094e000206bc70f0b5103562918e0081a70c6c158896e818f01641ab40c583c2088c7378f570cf619940be861c8187088c738863705d219d2060c127004902e6085814f197e0e6465a40ab998a060463740a7893a1362039c073014e11044ed40a78186185a039c0730182276a039c0b9015601cc4eb80a714a101ce4dd80c7088a0314480889b0156151405c89bb00e6134c0538bb281a3015431740c581a6075c06880c481a7151405540d1815626ec66d89d7018f145c48040c5817200e408f80c113b602ac4dd80c5018e111444d890109a601cc5c640c78156153484c895c818b02e409480c1088a276a060c0b900ea433401c40b9815610dc4ed80b903ae0054090889b035e26c205cc43713b626ec480851f0172275c2ce85a30e1a386c1608115015610dc4ed89bb1202147c05c89d70b3a))) (q (q (ReplayFast.packedGroup 6 0x404c2be8f1d070e002473d83e30312027c00180fb0046001c009402380b61aa402b810a8007000c020802700460862013cd651ae235bc0138bd28083001c0488a4e8007015401180410006333c2558ccc8007000c0c681370c52185402c8181020a1e2a02ccc551d2a2dc2020c0f701d2314a011c0030082008c07b80e901de2dea011c18d026e18ac03180230d2a09dc0558e95179501063cb823301d2439405080070c26332c67681910081015638f805504f601646318cb080b303dc255802319c101566b084ab1ac5011e02385ab088215f2021c0db0612165c2a682b1044a164c25e82ff097e01840068075013a010c273833d00aa023c063836500b2027c0678f87086204c4084819901a2236c05b88c281a30474843869f0d8e18cc0aa8211042e3232067c0430afa170423040c7844a165c1588593013a031c33b40558a9a139c25e84bf04d6404c02a902b0ced03261538f9704ae099a063c17508d103168408202818705a40d040bf8b623f0a03ec073156e01f453c40b9940214ec51440ad951614ec56240879c56021a00bc20320e200740568016816f14ec026403f8be200fc14940b5836a024a04fc0610107020c049405f83c2017a049c09300c2242c04f804f140d024e05a8a0d141e024c50480b703ae242c28a82eb1ea21c344d7805313ee449c50540b7816e121405a8a0d012602e450380150476014c23e8fc71e6640d205cc093141e282c05a8a0d0b5e018403a8a09198233dc38640b7816a283450780931412242c28a836d19c9027e0ef809e816b01841b18038813f024c504809f0a22242a04fca0b1a921b7429c85b100c2037a049c061012643d47118a07063626bc04f8a0d020e1c3470d80b51cdd027e711831b135e43d45038cdf0626282c2a484b312ca031406140939416027c50780b721ae281c25b8093016a02e2049c093121502e63168a0c816f14e486b8a06813f01d43ea89af013e259405b84b90a7614e44fb8a07014e1e440b18a50816f075c52886fc816b077c485409f8a7a12e40eb81e114a2281a049c44113d2435c503851d00ea0e4a048c0070a2e1a5a047cdd30d1a139a01ec0530079023603589c48117241c481802911dd020e0da80388047008c72f407f801a116203bc7050219015e011839d073203cc02b8d4b1b6602e465a819b04fe079202fc541059901462f58595029d011606d8545214a41c4152403d83da02f201dc47d1dbd00c6030815c805f058417140238062014401d881d008a1c343568023010620ea011c6ad004600c4028803b103a14fc049808d088e20141a183ce804700c4028803b103a00bc0038029109a1e8c011803c80770144018802f000e017c01d4051806200bc003805100fe1ffa028c02f000e16a4386868300a6014201ec00d107500c60188077005e001c01e807f81ae1bd201ec02f006201fc01e83cb0b62023c04980910116027c43288171f0214ec38685330d0612cc17687bd05622f440948830813f12f4528828121ae00bc0038093012239346b78cfd216e043a045c02f00fe00f41e5808b10ca049c018808f01221a0c17680530f79022e0458322807b00c404980911eaa018401e407f80fe0226030804e80ff02241e580450e1a1bcc34180930122217c03f84bb06360a8429a40899c3e0114386868321ea01fa042c2c51501020e049808d0a7e1e7a03fc5670f7901be624806480a3159c3e2403b9a9221bc3ff40318076024404780311eae014c3d34031806201843ec403183ae00c43ee81df0ee100c601787690fa61244018403b80761c34022c107005d00ee3e891270fd100c60d8874a805f00bc028874b008a10f40d887d8805f00c4017803b036a1e6201dc031005e01140d784550e8500c601881d7008a00bc04885f100761f8c2a28a51144e0d5c17084c11dee2c140e4814d021100c6018803b80a206bc01d405199860112018c031008a0a643f1806105c21d82018c08f011a024412080b70cc6199c2c18e0d0c82027c16081b50cde045440780610e6a00e2017c0450be2014401887f3005e00f60da8856805f00bc02887cb061201142ca847900fe133405a8477104900c601780451ee200c4039831b00dd00c602285eb005e00c43d381b7007900c623880b5008a17ac2ca83091eee102422d8530805f0144022802f010600c42248856806300c47b88119089e1d6a041c02f011e02340428f71010600e2042c051011e02340418840805f01440da8045011e023401785670d12190433781b10fa6113c3a540838cda159a03fc4790be5014602887e900ef06d4030884c80a3014403b85670f4e01840da807280ef0144022808f0126023404886870d121bdc32087ff1eaa0f2c3378077086e1eca03bc045011e023433780770fba20c40da8449108901de04780910a9a336c0eb8f5680a301dc0288309008a01fc8948479036a213203fc3090b5e01142ca81b5010614ec03f40838236205203fc045011e0234894847908f6187c01c407780a20c242d78045011e02343f487d10a7617c42a491030c3e1f4a028c309008a11f458940458fda01840da8850807b32ec3a2403b8ec61d7c04680910ffe197c30e40319f2a159a017c7f31ee21f62014c0071d5d006e19a89f2803306ac13140179d1e09aa006c47b0b3200346f08017193a07ba006c439086a) (ReplayFast.packedGroup 6 0xacc0038e9b00ba0034013847d07be015c30280a90311004602082b100a602f4008830d0e4205c42b740118082004402980bd056208940038e730e16370470a848500c601647c3809d003e0e1423084150e0d01061588309000e154437f830d00c60104008c1b10021010615881fd09f6288a01ec041001a010423d848d017a022401e807c807701b4044806f008e00ec4a988f90bde1c34083403b80da00ec001804e80df013c001806c807701bc03d876900761b2a03dc053009d01be388804680db009448781b5008d013e012804f0baa013c0128903020e1c3470d8e71023210e4440404f809e041c3868e1b008e00a40da88fa805339bc0eb8028809f013c0368f810e2e1da4037406d80821da449d404f8ed223fa023c00700c2039401dc439021100a60238014804b01b404a8007020e1c3436d802903ae35240128a6d000e2652014c0bd004b014c014800d004a00ec083870d0de601ec2dc8029000e076436d8dc5067a013c00d8c3103c60cfc70d823900ea1ec408b8098804b00ec083870d00f6001c36d8dc5067a013c00d8c31223a386c7388115004a0104049827d127501ee04b803b820e1c3470d871700520034020803b0cd201ec5524097820e1884386407b939e01be091809280db0034014404f888610d4083870d0db6001c014806d090201ec04b8dc5067a013c03740979c3639dc3b38e7103be2412036c435008201d400381bf09920982027c06d04b2012a014c1070e1a386c0148e6f009e06d44784029809e00a404b81b512a902660d28650809f013c04c8097061601ba04cc1070e1a386c36d8007017a075c04c853f0545026600380bd03ae041c3868e1b0db6025c151854112b1013e2648097009e041a04bc4c900790256083870d0d7e386c003820f08ea0a2a03ec30b00f90246018843f2191016602c81ee80570074054852c803300ac00c408f8056034a046c02b0535021e0158cd4810300ac078407f805609e203ec02b19e901ee015856280ef00ac5fe406f805606f2033c02b048d018e015859280b700ac0e640598056378202bc02b0ba1013e3868e1b0045007e00e801f098d01361a2801a8093000c0378e02808f001c80d8734800b151411d864306b205fc00240458a720252015c143081e163c2ca802b050e0a14825402b8092415c75a885b005610fc022859703da3a1c0238aeb02ce060457c4047887e165c03d40458b2e07b403d8b308057165c0f685c70b2a0b8c3d287c90c4a00ac0a881b7163a1ce42158f648037006c21e801b008a0b8403b40458fc6006e030804f00ea003402680e7009e01d400d81070e1a386c27b80470e6a045402282c0809f006c027804d01ce04ac08380890e1a1c2c70d86eb1b820f6402b859b00b214f43b4897307b60d8424183c90c7e175c04c84850ab2255a02cc0e712f61da407d8a4303b6369c39a405794c614f44be404f809a039c001804f00ab10e403f404f80360104083870d1c3603ac27990f3015d013600d812b020e1c34387804d0bf60cac29c8669001a290a026c01b223a03e2023c47112e901160ed80f8808711d4026401b80c2006a020c7691ee2020a01fc1070e1a01d437585b5133100ee2d985830b6202c415e4035912214f44714027817a075c083870d1c36001c013402d8bce100c2f240238e7204e2005c5f10a8a002c04480231d6a11b403340238a8a3f42005c0030be221a4153854d008a002c273805d040218ec1b9400b8882008c2f8800110d209542a682ef097a00b4247800a805b17c42a68023097e12f42be80010b5a43041658430804701742f88597086e00ec2a68bef0be202042cb84411de616b40008fcd0861002e00584bd097e17c4220857d2055002e25f80db0a9a079c01a860509cd0026005800d0011002e0308003001a008c03981b5136900260308075000602e4044800b005a002452881d7036a01f2016c9e10a762722004c6970b3e0c3c00482971cfe1ac4349866b002f386c879400980ba153400480170add008e001813d00c201d42a68023009e002a013ce6f058202c429d808c804742c41138013861e0174089400b93c6279405683f9154d002606d854d019a0a9c11b81571dde0312000c4a30002427404480030002153406d80090be2072421582df1c8e002c2b6400981b6153400484d10da5002604480010006412c723800b0add000602e80890a9a16440408bef0002025c016809b001a3d1406e836a800315342c884e101022fbc0018001048a00341a982c51de618c483480c90406127c05d84e2800300042a6859101022fbc270800301b60ad405382f7025a051428082dd0352391c043400180120b8c000806100fd00262a68591010217c436b85ad0b160b1442a803f1ed9000e15883090112000c32b90d71a1e004c20182ef0006036c18490d705fe00240fb401386120d02004c0090612036c86b8fd910520812004c00902d242f2004c003001210ac21c801302ce08940d380230436127c27140238b2e0ac41128593097e141c0f3401386121df43b9816b03d204046dc8d288013000c2149069011211140018485061201840fe830d00261cac4a281b5122d000e18480db00c215342cb8239013a0894158800d0b2612fc25e82ff0086075c0f484db03ce028c081902b028e0b7c18b80470296111422181670186)) (q (ReplayFast.packedGroup 6 0x52c1f5400d8056024c08e837d00c201d4004400b80562874049811d13f611cc05f40098b02355a000c5f10001001e2228000800b002c000400388820006015800300220004002803b001a013c0318028800b000c11c8011006a16bc0498001003216ec33f90f3002a013a001c00300c206d400c8001000e42c400a8072800706d4008800d00da152400c8001022200a4009802c8003000c000854300c200f2000c0010039000e00480018002024429c803080030184010800501b6127402e80110006007c29b8001002e1cbc70d802303ae09a4528858721fe003c2c5902b1d6e0d548254017800a01840088003093a017400f8025002e01cc0da804e804b0154013805b0b16427404d80711f7d005e08f82ad000a000403085b90a6e3a2423e833d1ef61e44876400580c216e40028015005e11f4018853d007e009404a80170e5e00cc15f809a806713a42eb848505a61182017c011005e00da011ce6f00460b02006c003012200c429c8059003201fc2fd86c10e3a1bc46e0802b0066003418480410072417c0228347008605d404d8049067a023423e8570808302440188539036a006404980631aad00ce03f809c802b00cc02080610032004402c8015006214f401ec03b036a00f200ac02b0e46378c3ac86c50b12075c00a80790839010600c8099008201bc3ac404180220162019c0190056025403580a5002200b42d780330122017c221801a80670ac4015809500c60294008802d00660c34825806b1f22151404285c3028242740e440338b5e006454b802f8a7a00c2016c11f004d00ae21b84330081008e08f8022805300648584015807e076c00a40218886028200dc51d0035007e0f4802a800b00440024009801201f200ec06101450066030801d00ae01d40188735022a00642dc805307b601ec0d6809b07521be47c986f4803b015c029809100ea01ec04b843500361474311803080330044238802880230074008847b1ffe04cc0598019054e0c2c03340198bda2e4c7af801d002202cc7ff8133019611ec6f385e10ef218e4097878e8023128400885470b9617b47b084df030a3e940404011894217b400e8de70aea3f940168089052e3dc403a831f04b63d84190885b003e0b24161801100321104028401f83da16b4010809900d100662f68575003a0c7c6f38fe51ec20c8442d802d01120a5c00f82cb077d004600e808903da3d841868f7100ee004401081990031007e0f685ad0efa022c0188099043a007a016c5ed0aea3f941538de7045e04ec271401d803a011c2f685490ad615842ba831d09c5007612d85ed063e022418d85e5011e17342e78eef0106021c0f8831f0bda0c6c0168531034e038c07e803300ca0f7400e80ff0562085416f842f01da3bc41b8844b005d020e18d831f0562096c1028134808f0224184863c801b00341848549008e020c131829700a601fc1868031000601f4053408380a601fc0eb803100060244051823f0105011e029800300fa011c14b803100fe0c34053c5b100ae028c04885fb1b9e1b041a3800d0125011e02980310006024425b8539043e01fc02b8047006100666e7801880ff1524184807e808f114c290404188720282018c041087e00c2020c041036a011a003c0072221024600380908013001c00440a5800e0f42018c0070061028e00390e48143001c0ae4021800e008204ec0070f29026e00386968133001c3424097800e101a04ac007079901f6003869880f7001c1094077800e04f2038c0070cd501be003844c80db001c2fe406b800e03d2031c007044d016e0038ffa80b3001c53d4057800e372a02ac007107d013e00389b48093001c53c4047800e28a2020c007156d00fe0038990807b001c4cd403b800e25b201bc007135500d60038a2c8053001c55d4027800e2a9a012c00712bd008e00389d0803f001c47b4019800e245200ac0071271004600380890899001e01e801100c2007c00a803b0b42008c00c8015000e018403987690169001e03081070e1a386c00390f3016a0392011c1070e1a386c011802520061c3470d90f3012609f44c94025800e01ac4ad853d139d008e083870d1c3616840148073036210e401b40158ed2004403080150092020a00ac0110006007c00a848d12fd007e01e80610022001c00f8023002a075c7fb8f49007e0bdc0604023807a041c38680230dd6014c4f1402380220184083870d1c3601d439a8049022a11c40a9401f820e1c342d0800313c61bac03a8019886a0152008c019003e004401e80228033007c00c8011000e009474d80270082046421c80348083004400c80071ce61c3470d82c108661ce2013c1b506f9007e00c803d004a11c4013801f086627e200fc0071ce61c3470d8019002210cc00f402788662aba011c1070e1e009414f84cb0bf5007e02980228033001c01e801f007600440358007004a2a7473980191d35007e008849a803300944c5824301250046003803d00220094006806b1539004601280110032003454c40198022009420b86d4802301840088007001a0392008c0071ce61c2c6e0801f061a3854242803d0022152402e802700320a3403b40279c8e3a0c05d8fc70551007e008800708e2009474d800d004e414c2c6801f07d6018c02e863d0a9205145118dfb00b6131c052807109f9007e2a4805d0c7a) (ReplayFast.packedGroup 2 0x180050012000403080071bdd0026030802b013e0134021800704c10006015809300020024001804d00360482004c0010056024c489853908ea047c00440018002001c455400180021f7c005800d001e120402583ab053a12c424a84e2801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27947 : (runProg 6 (evenMask 217) (s27947,get4 s27947 0) p27947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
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
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z5606 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2022 71),(R (R Z6876 u104 104) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨(R Z188 u84 84),(R Z4762 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),Z5742,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2388 126),(R Z7058 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5108 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1496 u125 125),Z6126,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7360 u28 28) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3824⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5261,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u107 Z1799 107),Z6737,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2943 57),(R Z7732 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R Z5642 u96 96),Z1030,Z1030⟩,⟨(R u108 Z2173 108),(R Z6899 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3386⟩,⟨⟨Z270,Z4824,Z270,Z270⟩,⟨(R Z1206 u56 56),Z5781,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u109 (R u107 Z2439 107) 109),(R Z7128 u28 28),(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3644⟩,⟨⟨Z470,(R Z5133 u84 84),Z470,Z470⟩,⟨(R u91 Z1598 91),Z6202,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2689 u56 56),(R (R Z7526 u28 28) u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3875⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,(R Z6777 u116 116),Z1848,Z1848⟩,⟨Z3071,(R (R Z7768 u28 28) u116 116),Z3071,Z3071⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),Z5667,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6948,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3456⟩,⟨⟨(R u7 Z314 7),Z4849,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5859 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R Z7166 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨(R u91 Z525 91),(R (R Z5174 u84 84) u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1723,(R Z6410 u28 28),Z1723,Z1723⟩,⟨(R u62 Z2790 62),(R (R Z7592 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3980 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5528 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1935,Z6811,Z1935,Z1935⟩,(R u126 Z3202 126),Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5703 u117 117),Z1123,Z1123⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z6999 u28 28) u116 116),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3528⟩,⟨⟨(R u71 Z332 71),Z4889,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1430 91),(R Z6022 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2608 u116 116),Z7269,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3782⟩,⟨⟨(R u108 Z582 108),(R Z5235 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1755,(R Z6646 u116 116),Z1755,Z1755⟩,⟨(R u120 Z2859 120),(R Z7662 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4032⟩,⟨⟨(R u26 Z882 26),(R Z5582 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1976 u104 104),(R Z6842 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3257,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z5612 u96 96),Z973,Z973⟩,⟨Z2041,Z6885,Z2041,Z2041⟩,Z3352⟩,⟨⟨(R Z192 u84 84),Z4770,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1165 71),(R Z5749 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7063 u104 104),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R (R Z5115 u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z6139,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7491 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3854⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨Z1818,Z6741,Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4561,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5648 u96 96) u117 117),Z1046,Z1046⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6911,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3424⟩,⟨⟨Z292,(R Z4831 u96 96),Z292,Z292⟩,⟨(R (R Z1229 u84 84) u96 96),Z5838,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2454,(R Z7136 u28 28),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5141 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1659,(R Z6226 u116 116),Z1659,Z1659⟩,⟨Z2729,(R Z7550 u116 116),Z2729,Z2729⟩,Z3879⟩,⟨⟨(R u71 Z751 71),(R Z5309 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z6796 u28 28),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7801 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4655,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5687,Z1103,Z1103⟩,⟨(R u108 Z2280 108),Z6956,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3498⟩,⟨⟨(R u71 Z319 71),(R Z4855 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1372 91),Z5958,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩,Z3750⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5181 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1734,(R Z6527 u116 116),Z1734,Z1734⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7605,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3998 u96 96)⟩,⟨⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,(R Z6816 u116 116),Z1945,Z1945⟩,(R u126 Z3206 126),Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,Z5711,Z1127,Z1127⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7025 u116 116),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3534⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4896,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1469 u30 30),Z6038,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,(R Z7278 u104 104),Z2613,Z2613⟩,Z3794⟩,⟨⟨(R u108 Z592 108),(R Z5241 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1759,Z6713,Z1759,Z1759⟩,⟨(R u120 Z2913 120),(R Z7671 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4123 u84 84)⟩,⟨⟨Z909,(R Z5588 u96 96),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z6847 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4455 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4516,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,(R Z5632 u96 96),Z980,Z980⟩,⟨(R Z2054 u56 56),Z6890,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5770 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7087,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5122 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1563,(R Z6162 u116 116),Z1563,Z1563⟩,⟨Z2670,Z7500,Z2670,Z2670⟩,Z3861⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5275,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1824,(R Z6754 u28 28),Z1824,Z1824⟩,⟨(R u121 Z2962 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z5656,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),Z6919,(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3430⟩,⟨⟨(R Z297 u78 78),(R Z4837 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5843 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7147 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3677⟩,⟨⟨Z493,(R Z5150 u84 84),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z6362 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2743,(R Z7568 u28 28),Z2743,Z2743⟩,Z3884⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5514 u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u109 Z1902 109),Z6803,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7816,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4381⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4667,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5692,Z1108,Z1108⟩,⟨(R u108 Z2285 108),Z6976,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3505⟩,⟨⟨(R u71 Z324 71),Z4862,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1379 91),Z5978,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2581 u58 58),(R Z7248 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3756⟩,⟨⟨(R u16 Z551 16),(R (R Z5188 u84 84) u117 117),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1743,(R Z6546 u28 28),Z1743,Z1743⟩,⟨Z2825,(R (R Z7625 u104 104) u116 116),Z2825,Z2825⟩,Z4004⟩,⟨⟨(R u65 Z854 65),Z5549,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,Z6823,Z1950,Z1950⟩,(R u126 (R Z3210 u125 125) 126),(R Z4427 u96 96)⟩⟩,⟨⟨⟨Z141,Z4708,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7037,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3550⟩,⟨⟨(R u7 Z340 7),(R (R Z5060 u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1475,Z6078,Z1475,Z1475⟩,⟨Z2629,Z7309,Z2629,Z2629⟩,Z3801⟩,⟨⟨(R u109 Z638 109),Z5247,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1763,Z6719,Z1763,Z1763⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z7680 u104 104) u116 116),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R Z915 u90 90),(R (R Z5594 u96 96) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R Z6861 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4466 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4535,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5637 u96 96),Z989,Z989⟩,⟨(R (R Z2157 u44 44) u58 58),Z6894,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3380⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4816,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R Z5775 u117 117),Z1193,Z1193⟩,⟨(R u107 Z2433 107),(R Z7097 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3619⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z5127 u84 84),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u91 Z1591 91),Z6182,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2680,Z7513,Z2680,Z2680⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5294 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z6765,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4574 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5661,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6925,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3449⟩,⟨⟨(R u7 Z306 7),Z4844,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R Z5849 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2515 57),(R Z7156 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3692⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5155 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u65 Z1701 65),Z6378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2777 62),(R Z7588 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3951⟩,⟨⟨(R u16 Z783 16),Z5522,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1927,Z6807,Z1927,Z1927⟩,⟨(R u62 Z3191 62),(R Z7830 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z5697,Z1116,Z1116⟩,⟨(R u108 Z2294 108),(R Z6990 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3517⟩,⟨⟨(R u71 Z328 71),Z4883,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5998,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2586 u58 58),(R Z7256 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3775⟩,⟨⟨Z575,Z5224,Z575,Z575⟩,⟨Z1750,(R Z6566 u28 28),Z1750,Z1750⟩,⟨(R Z2850 u56 56),Z7637,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4022⟩,⟨⟨(R u26 Z873 26),(R Z5568 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1972 u104 104),(R Z6837 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3233 u64 64),(R Z4443 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4755 u84 84) u96 96),Z164,Z164⟩,⟨(R u7 Z1143 7),Z5736,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7050,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3566⟩,⟨⟨(R u7 Z344 7),(R Z5072 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨Z2651,Z7336,Z2651,Z2651⟩,Z3808⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5253,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1789 u43 43),Z6724,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2939 57),Z7712,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z938 u27 27),(R Z5601 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2016 71),(R Z6867 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4498 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z5607 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2023 71),(R Z6881 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333⟩,⟨⟨Z189,(R Z4763 u84 84),Z189,Z189⟩,⟨(R u71 Z1158 71),Z5745,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2391 126),Z7059,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z387,(R Z5109 u84 84),Z387,Z387⟩,⟨(R Z1497 u125 125),(R Z6130 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7378 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3825⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5262,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u107 Z1805 107),(R Z6738 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2944 57),(R Z7733 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5643 u96 96) u117 117),Z1032,Z1032⟩,⟨(R u108 Z2175 108),Z6900,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3388⟩,⟨⟨Z285,Z4825,Z285,Z285⟩,⟨(R Z1207 u56 56),(R Z5784 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7130 u28 28),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3645⟩,⟨⟨Z481,(R Z5136 u84 84),Z481,Z481⟩,⟨(R Z1603 u96 96),Z6210,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2691 u56 56),(R Z7528 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3876⟩,⟨⟨(R u71 Z746 71),Z5302,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1853 108),Z6793,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7769,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4650,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R Z5668 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6949 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3458⟩,⟨⟨(R u7 Z316 7),Z4852,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1368 91),(R Z5864 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2547 121),(R Z7170 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u107 Z526 107),(R Z5176 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1724,(R Z6454 u28 28),Z1724,Z1724⟩,⟨(R u62 Z2792 62),(R Z7594 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3983⟩,⟨⟨(R u65 Z840 65),Z5530,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,(R u126 Z3203 126),Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R Z5704 u117 117),Z1124,Z1124⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z7011 u104 104),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3530⟩,⟨⟨(R u71 Z333 71),(R Z4890 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6030,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2610 u116 116),(R Z7270 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3783⟩,⟨⟨Z586,(R Z5236 u96 96),Z586,Z586⟩,⟨Z1756,(R Z6654 u104 104),Z1756,Z1756⟩,⟨(R u120 Z2860 120),Z7664,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4035 u117 117)⟩,⟨⟨(R u26 Z884 26),(R Z5583 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1977,(R (R Z6843 u28 28) u104 104),Z1977,Z1977⟩,(R (R Z3258 u123 123) u125 125),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4510,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R (R Z5613 u96 96) u117 117),Z974,Z974⟩,⟨Z2048,Z6887,Z2048,Z2048⟩,Z3353⟩,⟨⟨Z194,(R Z4771 u96 96),Z194,Z194⟩,⟨(R u71 Z1167 71),Z5752,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2425 u45 45),Z7067,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5117 u84 84) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6146,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2665 u123 123),(R Z7496 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3858⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5271,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1819,(R Z6743 u104 104),Z1819,Z1819⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7742 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5649 u96 96) u117 117),Z1051,Z1051⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6912 u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3425⟩,⟨⟨(R Z294 u78 78),(R Z4832 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1235,(R Z5839 u117 117),Z1235,Z1235⟩,⟨(R u16 Z2463 16),(R Z7143 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3663⟩,⟨⟨(R Z490 u90 90),(R Z5142 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1663 1),Z6238,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R (R Z7559 u104 104) u116 116),Z2735,Z2735⟩,Z3880⟩,⟨⟨(R Z754 u80 80),Z5312,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1893 u45 45),Z6797,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u108 Z3116 108),(R (R Z7810 u104 104) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4658 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,Z5688,Z1104,Z1104⟩,⟨(R u108 Z2282 108),(R Z6961 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3500⟩,⟨⟨(R u71 Z320 71),Z4857,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1373 91),Z5962,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2573,(R Z7225 u116 116),Z2573,Z2573⟩,Z3752⟩,⟨⟨Z546,(R Z5182 u84 84),Z546,Z546⟩,⟨Z1735,(R Z6534 u28 28),Z1735,Z1735⟩,⟨(R u126 Z2815 126),(R Z7610 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3999 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5544,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1946,Z6817,Z1946,Z1946⟩,(R u126 Z3207 126),Z4419⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,Z5712,Z1128,Z1128⟩,⟨Z2348,Z7026,Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u7 Z337 7),(R Z4899 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z6046,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2619,(R (R Z7285 u104 104) u116 116),Z2619,Z2619⟩,Z3795⟩,⟨⟨(R Z593 u80 80),(R (R Z5243 u96 96) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1760,Z6714,Z1760,Z1760⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z7673 u104 104),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5591 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6849,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3291 126),(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4526,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5633 u96 96),Z982,Z982⟩,⟨(R Z2055 u56 56),(R Z6891 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3372⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4813 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2430 109),(R Z7093 u116 116),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3615⟩,⟨⟨(R Z436 u105 105),(R (R (R Z5123 u84 84) u96 96) u117 117),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1578 u27 27),Z6166,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2674,Z7501,Z2674,Z2674⟩,Z3862⟩,⟨⟨(R u7 Z716 7),Z5276,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z6757,Z1825,Z1825⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R Z7747 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z5657,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6920,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3439⟩,⟨⟨(R Z298 u78 78),Z4838,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5845,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2507,Z7149,Z2507,Z2507⟩,Z3689⟩,⟨⟨(R Z514 u27 27),(R Z5151 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1692 65),(R Z6363 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2744,(R Z7576 u116 116),Z2744,Z2744⟩,Z3886⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z5517 u96 96) u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1920 u117 117),(R Z6804 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7817 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,Z5693,Z1110,Z1110⟩,⟨(R u108 Z2286 108),(R Z6977 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3506⟩,⟨⟨(R u71 Z325 71),(R Z4864 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1381 91),Z5982,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2582 u58 58),(R Z7249 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3757⟩,⟨⟨(R u16 Z557 16),(R (R Z5189 u84 84) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1744,(R (R Z6550 u28 28) u104 104),Z1744,Z1744⟩,⟨Z2836,(R Z7630 u116 116),Z2836,Z2836⟩,Z4006⟩,⟨⟨(R u65 Z856 65),Z5550,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6827 u116 116),Z1957,Z1957⟩,Z3211,(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4716 u117 117),Z161,Z161⟩,⟨(R u7 Z1137 7),Z5732,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2365 62),Z7042,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3551⟩,⟨⟨(R u7 Z341 7),(R Z5063 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,(R Z6082 u104 104),Z1476,Z1476⟩,⟨Z2632,(R Z7322 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u109 Z641 109),Z5248,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1764,(R Z6721 u28 28),Z1764,Z1764⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R (R Z7695 u28 28) u116 116),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5596 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6863,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R Z4467 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z991 u28 28),(R Z5638 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6895,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4819,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,Z5777,Z1199,Z1199⟩,⟨(R u107 Z2434 107),(R Z7105 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3620⟩,⟨⟨(R u14 Z453 14),(R Z5128 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1592 91),Z6186,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,Z7515,Z2681,Z2681⟩,Z3868⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,Z6766,Z1834,Z1834⟩,⟨(R u57 Z3019 57),(R (R Z7754 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4575 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z5662,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6926,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3451⟩,⟨⟨(R u7 Z309 7),(R Z4845 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5852,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7157,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨Z520,(R Z5156 u84 84),Z520,Z520⟩,⟨(R u65 Z1704 65),(R Z6382 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),(R Z7589 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3959 u117 117)⟩,⟨⟨Z811,Z5525,Z811,Z811⟩,⟨Z1928,(R Z6808 u28 28),Z1928,Z1928⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7846 u104 104) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5698 u117 117),Z1118,Z1118⟩,⟨(R u109 Z2325 109),(R Z6993 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R Z4885 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6002,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2596,Z7265,Z2596,Z2596⟩,Z3776⟩,⟨⟨(R u108 Z576 108),Z5225,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1751,(R Z6610 u104 104),Z1751,Z1751⟩,⟨(R u120 Z2856 120),(R Z7645 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4023⟩,⟨⟨(R u26 Z875 26),Z5570,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1973 u104 104),(R Z6839 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3234 u64 64),(R Z4446 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z4756 u84 84),Z165,Z165⟩,⟨(R u7 Z1145 7),Z5737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7054,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3568⟩,⟨⟨(R u71 Z361 71),(R (R Z5102 u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z6115,Z1485,Z1485⟩,⟨Z2652,(R Z7338 u104 104),Z2652,Z2652⟩,Z3809⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5254 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1790 u43 43),(R Z6726 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),(R Z7713 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4167 u84 84)⟩,⟨⟨Z940,(R Z5602 u96 96),Z940,Z940⟩,⟨(R u71 Z2018 71),Z6868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4499 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5610 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6883 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3341⟩,⟨⟨(R Z190 u84 84),(R Z4766 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z5746,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3593⟩,⟨⟨(R u1 Z389 1),(R (R Z5111 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z6134,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2662 u116 116),(R Z7381 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z5264 u117 117),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u107 Z1808 107),Z6739,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2945 57),(R Z7734 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5645 u96 96),Z1038,Z1038⟩,⟨(R u108 Z2177 108),Z6904,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3390⟩,⟨⟨Z286,(R Z4826 u96 96),Z286,Z286⟩,⟨(R u120 Z1212 120),(R Z5785 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2444 107),(R Z7134 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3647⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5137 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u16 Z1614 16),(R Z6214 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2692 u56 56),(R (R Z7529 u28 28) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3877⟩,⟨⟨(R u71 Z748 71),Z5305,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z1859 108),Z6794,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7798 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),Z5670,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6950,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),Z4853,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1369 91),(R Z5871 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2548 121),(R Z7172 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5177 u84 84),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1726,Z6482,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3995⟩,⟨⟨(R u65 Z843 65),Z5532,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z6813 u104 104),Z1937,Z1937⟩,(R u126 Z3204 126),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,Z5707,Z1125,Z1125⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7017 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3531⟩,⟨⟨Z334,Z4892,Z334,Z334⟩,⟨Z1447,Z6031,Z1447,Z1447⟩,⟨Z2611,(R Z7273 u104 104),Z2611,Z2611⟩,Z3789⟩,⟨⟨(R u108 Z587 108),(R Z5237 u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1757,(R (R Z6682 u104 104) u116 116),Z1757,Z1757⟩,⟨(R Z2877 u117 117),(R Z7665 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4042⟩,⟨⟨Z887,Z5586,Z887,Z887⟩,⟨(R u7 Z1981 7),(R Z6845 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3259 u123 123) u125 125),(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4514,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5615 u96 96),Z976,Z976⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,Z3355⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4772,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2426 u43 43),Z7082,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3608⟩,⟨⟨(R u65 Z421 65),(R (R Z5120 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z6150 u104 104),Z1553,Z1553⟩,⟨Z2668,Z7498,Z2668,Z2668⟩,Z3859⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5272,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1821,(R Z6746 u116 116),Z1821,Z1821⟩,⟨(R u121 Z2951 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5652 u96 96),Z1054,Z1054⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6915 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3427⟩,⟨⟨(R Z295 u78 78),(R (R Z4834 u96 96) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5841,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u16 Z2469 16),Z7145,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3672⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5146 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),(R Z6254 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,(R Z7564 u116 116),Z2740,Z2740⟩,Z3881⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5510 u96 96),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1895 u45 45),Z6799,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7811 u104 104),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4659 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5689 u117 117),Z1105,Z1105⟩,⟨(R u108 Z2283 108),Z6965,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3501⟩,⟨⟨(R u71 Z321 71),Z4858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1375 91),Z5966,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2576,(R Z7233 u104 104),Z2576,Z2576⟩,Z3753⟩,⟨⟨(R u16 Z547 16),(R Z5185 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1738,(R Z6538 u28 28),Z1738,Z1738⟩,⟨(R u126 Z2816 126),(R Z7613 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4000 u96 96)⟩,⟨⟨(R u65 Z851 65),Z5545,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,(R Z6819 u28 28),Z1948,Z1948⟩,(R u126 Z3208 126),Z4420⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4704,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5713 u117 117),Z1129,Z1129⟩,⟨(R u62 Z2360 62),(R (R Z7029 u104 104) u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3546⟩,⟨⟨(R u7 Z338 7),(R Z4900 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),(R Z6062 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2620,(R Z7290 u116 116),Z2620,Z2620⟩,Z3799⟩,⟨⟨Z599,(R Z5245 u96 96),Z599,Z599⟩,⟨Z1761,Z6715,Z1761,Z1761⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7675,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R Z4136 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5592 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R Z5634 u96 96) u117 117),Z983,Z983⟩,⟨(R Z2056 u56 56),Z6892,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4814,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5773,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2431 109),Z7094,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3616⟩,⟨⟨Z440,(R (R Z5125 u84 84) u96 96),Z440,Z440⟩,⟨(R Z1579 u27 27),Z6170,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2675,Z7506,Z2675,Z2675⟩,Z3863⟩,⟨⟨(R u7 Z719 7),Z5292,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6759 u104 104),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7749 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4225⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z5658,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6922 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3443⟩,⟨⟨(R u7 Z302 7),Z4842,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5846,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2509 57),(R Z7150 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨(R Z515 u43 43),(R Z5152 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1695 65),Z6370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2745,(R Z7578 u28 28),Z2745,Z2745⟩,Z3895⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5519 u96 96),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1924,Z6805,Z1924,Z1924⟩,⟨(R u62 Z3181 62),(R Z7821 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R Z5694 u117 117),Z1113,Z1113⟩,⟨(R u108 Z2287 108),(R Z6980 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3509⟩,⟨⟨(R u71 Z326 71),Z4866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),(R Z5990 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2584 u58 58),(R Z7254 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3762⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5222 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1746,(R Z6558 u28 28),Z1746,Z1746⟩,⟨Z2843,(R Z7632 u116 116),Z2843,Z2843⟩,Z4010⟩,⟨⟨Z859,Z5566,Z859,Z859⟩,⟨Z1968,(R Z6829 u28 28),Z1968,Z1968⟩,Z3231,(R Z4432 u96 96)⟩⟩,⟨⟨⟨Z162,Z4732,Z162,Z162⟩,⟨(R u7 Z1139 7),Z5733,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7043 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3563⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1479,Z6090,Z1479,Z1479⟩,⟨Z2634,Z7332,Z2634,Z2634⟩,Z3805⟩,⟨⟨(R u109 Z644 109),Z5251,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1787 u43 43),Z6722,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z7698,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,(R Z4142 u84 84)⟩,⟨⟨Z917,(R Z5597 u96 96),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z6864 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u120 Z3304 120) 126),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4539 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z996 u28 28),(R (R Z5639 u96 96) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2161 u58 58),(R Z6896 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3384⟩,⟨⟨Z247,Z4820,Z247,Z247⟩,⟨Z1203,Z5778,Z1203,Z1203⟩,⟨Z2437,Z7106,Z2437,Z2437⟩,Z3633⟩,⟨⟨(R u26 Z456 26),(R Z5131 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1595,(R Z6194 u28 28),Z1595,Z1595⟩,⟨Z2682,Z7516,Z2682,Z2682⟩,Z3873⟩,⟨⟨(R u7 Z725 7),Z5297,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,Z6767,Z1837,Z1837⟩,⟨(R u57 Z3020 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4576 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5665,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6931,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3452⟩,⟨⟨(R u7 Z310 7),Z4847,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5855,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),(R Z7158 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R u91 Z522 91),(R Z5172 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R u62 Z2781 62),(R Z7590 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3966⟩,⟨⟨(R u1 Z814 1),Z5526,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,(R u126 Z3200 126),Z4399⟩⟩,⟨⟨⟨Z87,Z4676,Z87,Z87⟩,⟨Z1119,Z5700,Z1119,Z1119⟩,⟨(R u109 Z2330 109),(R Z6995 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3521⟩,⟨⟨(R u71 Z330 71),Z4887,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6010 u104 104),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2605,Z7266,Z2605,Z2605⟩,Z3778⟩,⟨⟨Z580,Z5228,Z580,Z580⟩,⟨Z1752,(R Z6622 u116 116),Z1752,Z1752⟩,⟨(R u120 Z2857 120),(R (R Z7650 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4026⟩,⟨⟨Z877,Z5571,Z877,Z877⟩,⟨(R Z1974 u104 104),(R Z6840 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3235 u64 64),(R Z4447 u96 96)⟩⟩,⟨⟨⟨Z166,(R Z4757 u84 84),Z166,Z166⟩,⟨(R u7 Z1146 7),(R Z5739 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7055,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3569⟩,⟨⟨(R u71 Z363 71),(R Z5103 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z6118,Z1487,Z1487⟩,⟨Z2655,(R Z7341 u116 116),Z2655,Z2655⟩,Z3822⟩,⟨⟨(R u14 Z657 14),Z5257,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1791 u43 43),(R Z6729 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),(R Z7716 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z941 u27 27),(R Z5603 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2019 71),(R Z6869 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5611 u96 96),Z971,Z971⟩,⟨Z2035,Z6884,Z2035,Z2035⟩,Z3351⟩,⟨⟨(R Z191 u84 84),(R Z4767 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1163 71),(R Z5748 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2411,Z7062,Z2411,Z2411⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R Z5113 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),Z6138,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7490,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3833⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5266,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1814,Z6740,Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4552,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5646 u96 96),Z1044,Z1044⟩,⟨(R Z2187 u105 105),Z6909,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3422⟩,⟨⟨Z289,(R Z4828 u96 96),Z289,Z289⟩,⟨(R u120 Z1224 120),Z5788,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2446 107),(R (R Z7135 u28 28) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3649⟩,⟨⟨(R Z488 u78 78),(R Z5138 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6222,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2723,(R Z7547 u104 104),Z2723,Z2723⟩,Z3878⟩,⟨⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6795,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7800,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z5671,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2279 108),Z6953,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3489⟩,⟨⟨(R u71 Z318 71),Z4854,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1370 91),Z5954,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2556 u117 117),Z7204,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5178 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1729,(R Z6486 u116 116),Z1729,Z1729⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7596 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3996⟩,⟨⟨(R u65 Z845 65),Z5535,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,Z6815,Z1943,Z1943⟩,(R u126 Z3205 126),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4692,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,Z5710,Z1126,Z1126⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7020 u116 116),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3533⟩,⟨⟨(R u7 Z335 7),Z4893,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6034,Z1461,Z1461⟩,⟨(R Z2612 u116 116),(R Z7276 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3793⟩,⟨⟨(R u108 Z588 108),(R Z5240 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1758,(R Z6702 u116 116),Z1758,Z1758⟩,⟨(R u120 Z2908 120),(R Z7668 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4046⟩,⟨⟨Z897,(R Z5587 u96 96),Z897,Z897⟩,⟨(R u7 Z1984 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3260 u123 123) u125 125),(R (R Z4454 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R Z5616 u96 96),Z977,Z977⟩,⟨(R Z2053 u56 56),Z6889,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3357⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4777,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z5769,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7085 u28 28),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3611⟩,⟨⟨(R u65 Z424 65),(R (R Z5121 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,Z6158,Z1557,Z1557⟩,⟨Z2669,(R Z7499 u116 116),Z2669,Z2669⟩,Z3860⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5273 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1822,Z6751,Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z7745 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z5653,Z1070,Z1070⟩,⟨(R u107 Z2233 107),Z6918,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3428⟩,⟨⟨Z296,(R Z4836 u96 96),Z296,Z296⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5842,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7146,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3675⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5147 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6350,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2741,(R Z7566 u116 116),Z2741,Z2741⟩,Z3882⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5511 u96 96),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u109 Z1899 109),(R Z6801 u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7815 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5691,Z1107,Z1107⟩,⟨(R u108 Z2284 108),(R Z6972 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3503⟩,⟨⟨(R u71 Z322 71),Z4861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),Z5974,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2579,Z7235,Z2579,Z2579⟩,Z3754⟩,⟨⟨Z548,(R Z5186 u84 84),Z548,Z548⟩,⟨Z1741,(R Z6542 u28 28),Z1741,Z1741⟩,⟨(R u126 Z2818 126),(R Z7616 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4002⟩,⟨⟨(R u65 Z853 65),(R Z5547 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,Z6822,Z1949,Z1949⟩,(R u126 Z3209 126),(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2362 62),(R Z7036 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3547⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5059 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1472 u30 30),Z6070,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2623,Z7308,Z2623,Z2623⟩,Z3800⟩,⟨⟨(R Z625 u45 45),(R Z5246 u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1762,Z6718,Z1762,Z1762⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z7676 u116 116),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5593 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6858 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3293 126),(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5636 u96 96),Z986,Z986⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4815,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5774,Z1182,Z1182⟩,⟨(R u107 Z2432 107),Z7096,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3617⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5126 u84 84) u96 96),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u91 Z1590 91),Z6178,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2676,(R Z7512 u28 28),Z2676,Z2676⟩,Z3864⟩,⟨⟨(R u7 Z720 7),Z5293,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R Z6762 u116 116),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4226⟩⟩,⟨⟨⟨Z35,Z4572,Z35,Z35⟩,⟨(R Z1075 u117 117),(R Z5659 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6923,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3445⟩,⟨⟨(R u7 Z305 7),Z4843,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R Z5848 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),(R Z7153 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5153 u84 84) u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,(R Z7586 u116 116),Z2772,Z2772⟩,Z3947⟩,⟨⟨(R u16 Z777 16),Z5521,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1925,Z6806,Z1925,Z1925⟩,⟨(R u62 Z3182 62),(R (R Z7825 u104 104) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5696,Z1114,Z1114⟩,⟨(R u108 Z2288 108),Z6986,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3512⟩,⟨⟨(R u71 Z327 71),Z4867,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5994,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2585 u58 58),(R (R Z7255 u28 28) u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3763⟩,⟨⟨Z574,Z5223,Z574,Z574⟩,⟨Z1749,(R (R Z6562 u28 28) u116 116),Z1749,Z1749⟩,⟨(R Z2848 u56 56),Z7636,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4012⟩,⟨⟨Z864,Z5567,Z864,Z864⟩,⟨(R Z1971 u104 104),Z6832,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3232 u64 64),(R Z4442 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4751 u84 84),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5734 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7046,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3564⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5071 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1481,(R Z6094 u116 116),Z1481,Z1481⟩,⟨Z2635,Z7335,Z2635,Z2635⟩,Z3806⟩,⟨⟨(R Z646 u78 78),Z5252,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,⟨(R u57 Z2938 57),Z7705,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4152 u84 84)⟩,⟨⟨Z924,(R Z5598 u96 96),Z924,Z924⟩,⟨(R u7 Z1997 7),Z6866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4540 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5641 u96 96),Z1023,Z1023⟩,⟨(R (R Z2162 u44 44) u58 58),Z6898,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3385⟩,⟨⟨(R u14 Z267 14),(R Z4822 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1205 u56 56),(R Z5779 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7126 u116 116),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3642⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z5132 u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u91 Z1597 91),Z6198,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2686,(R Z7520 u116 116),Z2686,Z2686⟩,Z3874⟩,⟨⟨(R u71 Z742 71),(R Z5299 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1846 108),Z6772,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3029 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5666,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6947,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3454⟩,⟨⟨(R u7 Z312 7),Z4848,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5858 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2541 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R u107 Z523 107),(R Z5173 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1715,(R Z6394 u116 116),Z1715,Z1715⟩,⟨(R u62 Z2789 62),(R Z7591 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5527,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1933,Z6810,Z1933,Z1933⟩,(R u126 Z3201 126),Z4400⟩⟩,⟨⟨⟨Z88,(R Z4679 u117 117),Z88,Z88⟩,⟨Z1121,Z5701,Z1121,Z1121⟩,⟨(R u109 Z2336 109),(R (R Z6996 u28 28) u104 104),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3527⟩,⟨⟨(R u71 Z331 71),Z4888,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6018,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2607 u116 116),(R Z7267 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3780⟩,⟨⟨(R u108 Z581 108),Z5233,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1754,(R Z6634 u104 104),Z1754,Z1754⟩,⟨(R u120 Z2858 120),Z7661,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4027⟩,⟨⟨(R u26 Z879 26),Z5575,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1975,(R Z6841 u28 28),Z1975,Z1975⟩,Z3245,(R Z4448 u96 96)⟩⟩,⟨⟨⟨Z180,(R Z4761 u84 84),Z180,Z180⟩,⟨(R u7 Z1148 7),Z5741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2386 126),Z7056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨(R u71 Z366 71),(R Z5105 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),Z6122,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2658,(R Z7355 u28 28),Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u14 Z661 14),Z5258,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1797,Z6735,Z1797,Z1797⟩,⟨(R u57 Z2942 57),(R (R Z7725 u104 104) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z943 u27 27),(R (R Z5604 u96 96) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2021 71),(R Z6872 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326,Z4495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27947 ok27947)
