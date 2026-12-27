import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s28655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329000500) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 918844282260521032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1103512763877933126) (lf 6376005711) (lf 6376005711)) (lf 2056371)) (node (node (lf 221195) (lf 9060565088) (lf 221195) (lf 221195)) (node (lf 1515703) (lf 1130485978969063432) (lf 1515703) (lf 1515703)) (node (lf 14966907031) (lf 1044909887320686600) (lf 14966907031) (lf 14966907031)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 8043618180232095678508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8338874188302428700867) (lf 1130514567211335702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304034852) (lf 936849887629803542) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522875)) (node (node (lf 3557138469) (lf 1117018059967332404) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877828) (lf 1130514568553513002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 59930565173323) (lf 8781587019075087368230) (lf 59930565173323) (lf 59930565173323)) (lf 3441009))) (node (node (node (lf 1138823) (lf 1035927979182309430) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 1117002666804592712) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130534363252768862) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 112159649513604) (lf 981879282806915100) (lf 112159649513604) (lf 112159649513604)) (node (lf 9224227824150620029082) (lf 1130512367248523272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449987481672) (lf 7010555458514021908492) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244301)) (node (node (lf 1515669) (lf 954857686116761644) (lf 1515669) (lf 1515669)) (node (lf 117111747322053) (lf 1130517866014703642) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 936849887898239002) (lf 61029808136231) (lf 61029808136231)) (lf 3490121)) (node (node (lf 127005875364007) (lf 918834385984782390) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 1103496269726875696) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893005) (lf 1044939579503476798) (lf 893005) (lf 893005)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1116994971229945914) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 1117009263874277460) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8560027915313891016712) (lf 6107603027) (lf 6107603027)) (lf 1153058410315284664)) (node (node (lf 1140957193) (lf 1117002666804314140) (lf 1140957193) (lf 1140957193)) (node (lf 12819292335) (lf 1130494775330652172) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 8559982885914686996500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231)) (node (node (lf 119859250946186) (lf 100062001020980) (lf 119859250946186) (lf 119859250946186)) (node (lf 12027628456416746422278) (lf 1103496268921569316) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8781695141208057757862) (lf 8560054952304818077732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227993)) (node (node (lf 1333122667527847972) (lf 100062672453686) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 981897982156300426) (lf 138002669437008) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 127555697705048) (lf 16040902862) (lf 16040902862)) (lf 100064886702108))) (node (node (node (lf 1105927) (lf 1117004867103031372) (lf 1105927) (lf 1105927)) (node (lf 34638307680279) (lf 1117018059967381604) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972254741) (lf 936849886690279432) (lf 48933972254741) (lf 48933972254741)) (lf 2007229)) (node (node (lf 10403111059) (lf 136347495776284) (lf 10403111059) (lf 10403111059)) (node (lf 1153025970829459632) (lf 1103478675661520916) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 7181475939) (lf 8560145015501272629268) (lf 7181475939) (lf 7181475939)) (lf 3391789)) (node (node (lf 2886000675) (lf 1117004865827602484) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1103490771497566246) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7305703377987562766374) (lf 66527500738633) (lf 66527500738633)) (lf 3375461)) (node (node (lf 26941055131685) (lf 954865382027067450) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1130531062570352702) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 8781695123058330501190) (lf 974899) (lf 974899)) (lf 981879286095626284)))) (node (node (node (node (lf 155655) (lf 837769590141796359) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 954873079279550536) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130525565817438282) (lf 7449731147) (lf 7449731147)) (lf 9224480056518695862450)) (node (node (lf 1269899) (lf 1035953267681312868) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 1103473177297993736) (lf 1531963) (lf 1531963)) (node (lf 122059885166742) (lf 6051225687487578062860) (lf 122059885166742) (lf 122059885166742)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 7822320301741961707564) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 1130531059885998102) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 936831191771381782) (lf 128108474179749) (lf 128108474179749)) (lf 3178821)) (node (node (lf 55528894341157) (lf 8043618185729653817398) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 1130531061228175402) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 101166478983210) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 1204363) (lf 1116992772206690358) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 112157300359244) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 8559919828922833928200) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791)) (node (node (lf 139275) (lf 7113965596) (lf 139275) (lf 139275)) (node (lf 1548475) (lf 1130517864806744072) (lf 1548475) (lf 1548475)) (node (lf 1558297154224275530) (lf 909828289194442764) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 1269787) (lf 8486484153190006341676) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1103473179177041956) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 8560181047596826542106) (lf 128108608643271) (lf 128108608643271)) (lf 3293515)) (node (node (lf 1035927981531652230) (lf 9150503894947532996662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1130525564072607792) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 107764488273988) (lf 7315497005) (lf 7315497005)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1026930675263766600) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 9150621005030519259220) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 828753600028393480) (lf 6107586579) (lf 6107586579)) (lf 2056379)) (node (node (lf 5435957257) (lf 116555346771996) (lf 5435957257) (lf 5435957257)) (node (lf 12819308721) (lf 138001058463756) (lf 12819308721) (lf 12819308721)) (node (lf 1826911) (lf 7674593213570546450452) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 1279038238836817932) (lf 102261024309300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106338197510) (lf 1103509463061299236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 7674638258362913259556) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 90067113590792198824411146) (lf 1035927976967716918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 134705745166440) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 8560226103384309628990) (lf 131407076245678) (lf 131407076245678)) (lf 119856096296988))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 137999716098084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308436063486509076) (lf 8560145008904202862600) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 9445858999802391134396)) (node (node (lf 1220629) (lf 954857684640104492) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1130517865612050452) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 8560181044298291658772) (lf 15504023779) (lf 15504023779)) (lf 3391797)) (node (node (lf 11476967587) (lf 116555346772020) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1103496269055787046) (lf 48933166964745) (lf 48933166964745)) (node (lf 860233) (lf 891813892429758502) (lf 860233) (lf 860233)) (lf 3539301)) (node (node (lf 59926403915789) (lf 8486484160886587736122) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 134703328460868) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103079349665842) (lf 8560289163674697580624) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 918834388602028086) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 1026930672914923592) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1044949470611832912) (lf 14027448523) (lf 14027448523)) (lf 958549)) (node (node (lf 24740152582149) (lf 126450951569419) (lf 24740152582149) (lf 24740152582149)) (node (lf 1414164371814629418) (lf 1130500272620437512) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568218308758) (lf 828752500785184780) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3383707)) (node (node (lf 12282159251) (lf 7822338316140471222316) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 765696606900404250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 6272631660065350516762) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661)) (node (node (lf 125355869642914) (lf 9150422830154240180278) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035269) (lf 1103486374122078256) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535279146) (lf 1044936280431722544) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375481))) (node (node (node (lf 1597587) (lf 954865384644313146) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1035940071595622476) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7231799291609604079624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943)) (node (node (lf 647199) (lf 1035927976698888220) (lf 647199) (lf 647199)) (node (lf 34638576148527) (lf 1103509461182251016) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 855760900920426508) (lf 122610379350171) (lf 122610379350171)) (lf 3178773)) (node (node (lf 50031738740763) (lf 1116987273641721900) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 1130500274499485732) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608413863) (lf 1071941381092212762) (lf 128108608413863) (lf 128108608413863)) (lf 3490125)) (node (node (lf 7046750245) (lf 954863183674900534) (lf 7046750245) (lf 7046750245)) (node (lf 99740291179273090748661770) (lf 1103512762401538096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1044943977549987910) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 1117002668079775816) (lf 11074084997) (lf 11074084997)) (node (lf 12550824099) (lf 1035947768177016922) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 8560036922513145774088) (lf 14295916691) (lf 14295916691)) (lf 2056413)) (node (node (lf 1812111379) (lf 1117012562409111580) (lf 1812111379) (lf 1812111379)) (node (lf 2105535) (lf 936825696159399948) (lf 2105535) (lf 2105535)) (node (lf 14967062734) (lf 855785094202769428) (lf 14967062734) (lf 14967062734)) (lf 3260711)) (node (node (lf 2080595991) (lf 954873077803057204) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 1103478676869480486) (lf 15503794375) (lf 15503794375)) (node (lf 8121032807) (lf 7674737337554715590692) (lf 8121032807) (lf 8121032807)) (lf 3162463)) (node (node (lf 102816082665643) (lf 8043681238323460374586) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 138004682702958) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047094321) (lf 8560226106682844512324) (lf 7047094321) (lf 7047094321)) (lf 136348502523932))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 101717107859607) (lf 138001997799494) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 8560172030501967134728) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7449862207)) (node (node (lf 46732801187861) (lf 1116987273641361452) (lf 46732801187861) (lf 46732801187861)) (node (lf 6644392003) (lf 1130488178931875862) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 6051225692985136201750) (lf 15504007331) (lf 15504007331)) (lf 3359031)) (node (node (lf 12013854883) (lf 1035947767908483124) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1103509463195516966) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 999900283486847014) (lf 136904835915977) (lf 136904835915977)) (lf 3457383)) (node (node (lf 11068532859376786243596) (lf 1035930175722487866) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 1103512763743715396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007251) (lf 109960223064116)))) (node (node (node (node (lf 1138821) (lf 100064618610742) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 1026930673317609544) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1130534362313244752) (lf 13893198023) (lf 13893198023)) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 1117019160754192486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911276715) (lf 1130507969201946632) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 828753600296828940) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 1237129) (lf 9150503889449974857772) (lf 1237129) (lf 1237129)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 828755800259641370) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)) (node (node (lf 125355869642884) (lf 900819988146356278) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476249747652) (lf 1103490772168654896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742821) (lf 8560199074089963962416) (lf 7315742821) (lf 7315742821)) (lf 3473785))) (node (node (node (lf 872488965) (lf 102263910301754) (lf 872488965) (lf 872488965)) (node (lf 401425) (lf 981901274113589332) (lf 401425) (lf 401425)) (node (lf 14027440332) (lf 7305604282303086018568) (lf 14027440332) (lf 14027440332)) (lf 1693419988264583272)) (node (node (lf 1433735) (lf 102261695397916) (lf 1433735) (lf 1433735)) (node (lf 4228309023) (lf 1130485979237498892) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 8781695091172493295628) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 85232590957989897410068490) (lf 1116987273641803820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 1103489671851704356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 7674593222366639472676) (lf 131407143297191) (lf 131407143297191)) (lf 3391829)) (node (node (lf 3288637449) (lf 8486484158687564480566) (lf 3288637449) (lf 3288637449)) (node (lf 120410282221763) (lf 134703463465030) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927759) (lf 114361558040656) (lf 7449927759) (lf 7449927759)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 1035940073541779532) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703188) (lf 1117019159478976608) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 792708307113869320) (lf 14698569923) (lf 14698569923)) (lf 2105565)) (node (node (lf 10134659219) (lf 125351439925276) (lf 10134659219) (lf 10134659219)) (node (lf 1515697) (lf 1130534357749841932) (lf 1515697) (lf 1515697)) (node (lf 193520556818512) (lf 101165002588180) (lf 193520556818512) (lf 193520556818512)) (lf 3195179)) (node (node (lf 6375596055) (lf 981896874993221684) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 138001058676774) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 8781695104366632828964) (lf 8121032807) (lf 8121032807)) (lf 3408225)) (node (node (lf 837765199746654346) (lf 918836585008037946) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124497688531337228) (lf 936853183950094398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657384043480219696) (lf 936857580050448454) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 837764098019508268))) (node (node (node (lf 13490004101) (lf 119856096428122) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 138004682154094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 8560199052099731406856) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 210014103650366)) (node (node (lf 14295408787) (lf 819749696624312364) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 828755799991205910) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 126450683084852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 138001058709546) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 891803991590617126) (lf 136355080093896) (lf 136355080093896)) (lf 3457387)) (node (node (lf 95119232770189) (lf 1035930175990972474) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130517868967493702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023635) (lf 125353386082356))))) (node (node (node (node (node (lf 90117) (lf 136348502523956) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 9150503904843137646664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130534361642156102) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 352267) (lf 9329000544) (lf 352267) (lf 352267)) (node (lf 16711622839) (lf 1130488177992351752) (lf 16711622839) (lf 16711622839)) (node (lf 16577716375) (lf 8781695088973470040072) (lf 16577716375) (lf 16577716375)) (lf 3252619)) (node (node (lf 1252017190627065862) (lf 837764095804915756) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1613893) (lf 1130517865746268182) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 1071957876451164182) (lf 128108474425541) (lf 128108474425541)) (lf 3277119)) (node (node (lf 6778363941) (lf 126450951569460) (lf 6778363941) (lf 6778363941)) (node (lf 99135754527527676485861384) (lf 1130517867088445482) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 59930565173291) (lf 8781695105466144456742) (lf 59930565173291) (lf 59930565173291)) (lf 3457393))) (node (node (node (lf 1204359) (lf 100064618692662) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 954875278302806092) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103512766159634536) (lf 16040845519) (lf 16040845519)) (lf 974951)) (node (node (lf 918828891447050372) (lf 94565113888796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150619963546) (lf 1103492968507588616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 12416360585) (lf 9150539918246993887276) (lf 12416360585) (lf 12416360585)) (node (lf 125907840344261) (lf 137999044771866) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 101165405241370) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443)) (node (node (lf 819750800901554310) (lf 8412634131997808754742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249731208) (lf 1130517867491098672) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 892973) (lf 1071961177267748926) (lf 892973) (lf 892973)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 1116994971498381370) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 1026937270387376212) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 8781388844198808289288) (lf 5704933443) (lf 5704933443)) (lf 1121531563521933496)) (node (node (lf 3288473613) (lf 112157300195356) (lf 3288473613) (lf 3288473613)) (node (lf 105015844192430) (lf 1130496974353940492) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832853205) (lf 7674584206371291693076) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 981886983751221386) (lf 1035927976698888244) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 1130517866685792292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 828759099465662500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145)) (node (node (lf 1333122667527831560) (lf 1116992771199860790) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 981896882577490058) (lf 16443179096) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902830) (lf 1071984267011932264) (lf 16040902830) (lf 16040902830)) (lf 102263909990428))) (node (node (node (lf 73735) (lf 981901276059746388) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 1117019159479009382) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623812) (lf 101164197281800) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1941725)) (node (node (lf 14161207443) (lf 819749693805723692) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 134702523645972) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7674728321559367811092) (lf 7181492323) (lf 7181492323)) (lf 3457325)) (node (node (lf 3422904355) (lf 981901273039798324) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 1130512369261789222) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 8560081975002093977638) (lf 8121032805) (lf 8121032805)) (lf 3391845)) (node (node (lf 26941055131661) (lf 954865382698156090) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1130534361105285182) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 8560226109981379395658) (lf 811091) (lf 811091)) (lf 94567328907308)))) (node (node (node (node (lf 155659) (lf 837769595577647158) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 9150539933640156676168) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130531063375659082) (lf 6375989319) (lf 6375989319)) (lf 2007157)) (node (node (lf 1400971) (lf 125351439925259) (lf 1400971) (lf 1400971)) (node (lf 34638576115739) (lf 1130494775062216712) (lf 34638576115739) (lf 34638576115739)) (node (lf 135254830104726) (lf 6493947545257412608012) (lf 135254830104726) (lf 135254830104726)) (lf 3449251)) (node (node (lf 12282159251) (lf 900814489917128748) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 1130534358420930582) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 8560226081394077073430) (lf 130307497435301) (lf 130307497435301)) (lf 3195205)) (node (node (lf 125905692565667) (lf 837769592691966006) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 1130534359763107882) (lf 128107132035271) (lf 128107132035271)) (node (lf 58830516477995) (lf 1044936280029069354) (lf 58830516477995) (lf 58830516477995)) (lf 3391859))) (node (node (node (lf 1335435) (lf 1116992772475125814) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1117004865827766348) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 7305577260705321746440) (lf 5436448841) (lf 5436448841)) (lf 2040055)) (node (node (lf 139271) (lf 136347495333916) (lf 139271) (lf 139271)) (node (lf 12685107373) (lf 134699301928968) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275482) (lf 936849886958714892) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 32437673631771) (lf 9150566939844758159404) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 909811793030365210) (lf 131407277777095) (lf 131407277777095)) (lf 3391821)) (node (node (lf 8486322024707295297670) (lf 8043735279319965663286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1103509463866605616) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1044942878038360132) (lf 15906676941) (lf 15906676941)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1035937874518523976) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 1117009263874359380) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 7305658325498614562824) (lf 1745107) (lf 1745107)) (lf 25502318700)) (node (node (lf 5436219409) (lf 119853210615836) (lf 5436219409) (lf 5436219409)) (node (lf 1564857) (lf 1130507969470382092) (lf 1564857) (lf 1564857)) (node (lf 6510338139) (lf 765693306419363860) (lf 6510338139) (lf 6510338139)) (lf 3440925)) (node (node (lf 156132597514260) (lf 102261695397940) (lf 156132597514260) (lf 156132597514260)) (node (lf 13490512067) (lf 1103512761596231716) (lf 13490512067) (lf 13490512067)) (node (lf 7047274597) (lf 8560081973902582349860) (lf 7047274597) (lf 7047274597)) (lf 3473755)) (node (node (lf 90068884478223274941366282) (lf 9150620988537844842550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 138004280049768) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 7674737355146901635140) (lf 131407076245678) (lf 131407076245678)) (lf 9328918556))) (node (node (node (lf 1122439) (lf 116557293109332) (lf 1122439) (lf 1122439)) (node (lf 11437512780695877238806) (lf 138000118751274) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330785989) (lf 7305793433487435923464) (lf 121510330785989) (lf 121510330785989)) (lf 7986864223)) (node (node (lf 29139004465171) (lf 981879282806980652) (lf 29139004465171) (lf 29139004465171)) (node (lf 5570617411) (lf 1103509461987557396) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 936830092259754004) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 12013838499) (lf 1117009263874179124) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 1130517866820010022) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 909828290939273254) (lf 8121032777) (lf 8121032777)) (lf 3359079)) (node (node (lf 11068532859376786292772) (lf 981886980462428218) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 138001863344196) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 8781695128555888640080) (lf 2023669) (lf 2023669)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 918834388870463542) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 109958277103688) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1103509466014089296) (lf 14027448519) (lf 14027448519)) (lf 958517)) (node (node (lf 24740957921293) (lf 126453166194790) (lf 24740957921293) (lf 24740957921293)) (node (lf 1414164371814629402) (lf 134702523547656) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 7010501415318493364236) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 1237141) (lf 8043699245025388494892) (lf 1237141) (lf 1237141)) (node (lf 97926681115943859833552900) (lf 1130496975293464602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074083391570215076) (lf 6493992588950267789338) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 1026915284114751620) (lf 7527172402059630149686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1130507971886301232) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355929156955920744490) (lf 891809489148756016) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408249))) (node (node (node (lf 1597603) (lf 954865384912748602) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 9150621000632472748108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 7305586267904576503816) (lf 114912858317001) (lf 114912858317001)) (lf 2023607)) (node (node (lf 81605370723245044590002182) (lf 100062672109596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576148511) (lf 1130531058946473992) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733439131) (lf 8560181039900245147660) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 85231410240267290920763402) (lf 1026915280154820652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167502018) (lf 134702523777060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 6494001601647080685604) (lf 131407143526567) (lf 131407143526567)) (lf 3178833)) (node (node (lf 3288653833) (lf 9150539923744552026166) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385855918090) (lf 1130534360165761072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 1071965575314260038) (lf 7449960551) (lf 7449960551)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 981896878281670732) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 1117012562409242714) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 8781397851398063046664) (lf 1794259) (lf 1794259)) (lf 2056381)) (node (node (lf 1812127763) (lf 126450683084828) (lf 1812127763) (lf 1812127763)) (node (lf 12685090993) (lf 1130517865075179532) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 882806691967041556) (lf 53332690018385) (lf 53332690018385)) (lf 3309863)) (node (node (lf 4228112411) (lf 109957605818420) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 1130500274633703462) (lf 15503777987) (lf 15503777987)) (node (lf 7047274569) (lf 891802892078989348) (lf 7047274569) (lf 7047274569)) (lf 3244383)) (node (node (lf 102815948431523) (lf 900822186498523194) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1130511271360757822) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385143260479568) (lf 1044942872669519940) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 136348770959388))) (node (node (node (lf 1122313) (lf 1117009265149542484) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 138002266234954) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 7674737322161552801800) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 210014640652382)) (node (node (lf 46732801122309) (lf 7379517379178834346028) (lf 46732801122309) (lf 46732801122309)) (node (lf 13356277955) (lf 1130494776001740822) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 828747003898052630) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408183)) (node (node (lf 15235080355) (lf 119853881704500) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 1130534359494672422) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 1044936279760633894) (lf 136904835899593) (lf 136904835899593)) (lf 3359083)) (node (node (lf 97318390292645) (lf 102261695709242) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1130534361507938372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007219) (lf 112159246352436)))) (node (node (node (node (lf 1204357) (lf 100064887046198) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 9150611991234194735176) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 138003608223832) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 81000834017446539126980612) (lf 136347495776263) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911211163) (lf 1103489669972656136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549291054346960968) (lf 828755799320117260) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3326217)) (node (node (lf 1515671) (lf 8043735273822407524396) (lf 1515671) (lf 1515671)) (node (lf 117111747289283) (lf 1130511268944838682) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 7453250302382673575962) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)) (node (node (lf 6912663591) (lf 9150485880549023481910) (lf 6912663591) (lf 6912663591)) (node (lf 936859236700815496) (lf 1130512369932877872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742797) (lf 8560226095687728234544) (lf 7315742797) (lf 7315742797)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 1026922978950807610) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 9150566961834990714964) (lf 11879702701) (lf 11879702701)) (node (lf 14027440328) (lf 6125057697579801018376) (lf 14027440328) (lf 14027440328)) (lf 1693419988264583256)) (node (node (lf 1695879) (lf 1116994970222805020) (lf 1695879) (lf 1695879)) (node (lf 11732412989545260630046) (lf 1130488178260787212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675210) (lf 828744804740546580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 120409073868947) (lf 900819985864507444) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 1103490771363348516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 8560036937906308562980) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 7046832165) (lf 9150566945342316298294) (lf 7046832165) (lf 7046832165)) (node (lf 120410416439491) (lf 138001998348358) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960551) (lf 999913478834339920) (lf 7449960551) (lf 7449960551)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 112157300195339) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461588500) (lf 136347495776352) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569875) (lf 8560081958509419560968) (lf 14698569875) (lf 14698569875)) (lf 2105533)) (node (node (lf 10403094675) (lf 1117018059967332380) (lf 10403094675) (lf 10403094675)) (node (lf 17248493745) (lf 1130488178797658132) (lf 17248493745) (lf 17248493745)) (node (lf 193520556769360) (lf 1044936278552674324) (lf 193520556769360) (lf 193520556769360)) (lf 3244331)) (node (node (lf 6375858207) (lf 112156629106740) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 1130507971215212582) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032805) (lf 6494019617145101828134) (lf 8121032805) (lf 8121032805)) (lf 3440993)) (node (node (lf 837764100167843978) (lf 8486421110491804434490) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1130517868430622782) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 8560226107782356140102) (lf 958563) (lf 958563)) (lf 900814492802809900))) (node (node (node (lf 109960357789828) (lf 1117012563684425818) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 1103458883646619656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005383) (lf 936823495189987336) (lf 14967005383) (lf 14967005383)) (lf 2105593)) (node (node (lf 14295408773) (lf 819749697295401004) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 138001058545686) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 8560054944608236683286) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 1351717) (lf 7114326068) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1130507971483648042) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 8560181054193896308774) (lf 136355080077512) (lf 136355080077512)) (lf 3285391)) (node (node (lf 97318390243469) (lf 9150620990736868098106) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130525565549002822) (lf 1695823) (lf 1695823)) (lf 2023603) (lf 126452897726516))))) (node (node (node (node (node (lf 155653) (lf 136347495333899) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 954873078608461896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1130517869235929162) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 614411) (lf 136348502524000) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (node (lf 16577519767) (lf 828743704692031500) (lf 16577519767) (lf 16577519767)) (lf 3260675)) (node (node (lf 1252030384766599174) (lf 9150422824656682041388) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 46734412161093) (lf 1130525562327777302) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 8560181045397803286550) (lf 130307497681093) (lf 130307497681093)) (lf 3350935)) (node (node (lf 3557072901) (lf 1117019159478976564) (lf 3557072901) (lf 3557072901)) (node (lf 114912455614661) (lf 138000118513706) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930564976683) (lf 8560081977201117233194) (lf 59930564976683) (lf 59930564976683)) (lf 3482023))) (node (node (node (lf 1335431) (lf 100062672109579) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 9150539935839179931724) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1130534363923857512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974903)) (node (node (lf 112161729912970) (lf 1116987273641295900) (lf 112161729912970) (lf 112161729912970)) (node (lf 9224218816401005428890) (lf 1130514566271811592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 855785093665898508) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 1515657) (lf 981879283209945132) (lf 1515657) (lf 1515657)) (node (lf 125908377215173) (lf 1130525562596212762) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1071957876719599642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211)) (node (node (lf 1035923583015338118) (lf 8486421108292781178934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 134701986283568) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 909834889216999492) (lf 7315693645) (lf 7315693645)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 918844284206678088) (lf 4630618117) (lf 4630618117)) (node (lf 3557187619) (lf 9150611997831264501844) (lf 3557187619) (lf 3557187619)) (node (lf 5704933395) (lf 6272640657369000624136) (lf 5704933395) (lf 5704933395)) (lf 1153058410180968632)) (node (node (lf 5435957261) (lf 1117004865827602460) (lf 5435957261) (lf 5435957261)) (node (lf 12819341489) (lf 1103478675124649996) (lf 12819341489) (lf 12819341489)) (node (lf 14832853197) (lf 828753600833699860) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 981886983751221386) (lf 100062672109620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736542807803314182) (lf 134701180977188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 7010555471708161441828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342681)) (node (node (lf 1400875) (lf 1026920777712959542) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 134705074077790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 8560181067388035842110) (lf 131407076245678) (lf 131407076245678)) (lf 116557292929052))) (node (node (node (lf 188423) (lf 981901276328181844) (lf 188423) (lf 188423)) (node (lf 65425170161703) (lf 137998105485324) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308436063486623764) (lf 1044936277747367944) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1941693)) (node (node (lf 14161240211) (lf 900814488306352172) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1130507970007253012) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7674737328758622568468) (lf 6913024067) (lf 6913024067)) (lf 3522861)) (node (node (lf 6644129827) (lf 116554675683380) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453641) (lf 1103492970520854566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 855785095410728998) (lf 8121032777) (lf 8121032777)) (lf 3424613)) (node (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1130512371275055172) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 8781695125257353756746) (lf 811059) (lf 811059)) (lf 1026915282369413164)))) (node (node (node (node (lf 548875) (lf 900819990092513334) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 981894677043822664) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130534361910591562) (lf 7449731143) (lf 7449731143)) (lf 991349)) (node (node (lf 1663115) (lf 1117018060974129252) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 1130496974085505032) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254024700054) (lf 828747003226963980) (lf 135254024700054) (lf 135254024700054)) (lf 3482023)) (node (node (lf 1237139) (lf 900814490588217388) (lf 1237139) (lf 1237139)) (node (lf 97926090784102505085681668) (lf 1130493676758532122) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 8560289131788860375062) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 125905692565637) (lf 8486340043499488362550) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 134702523875376) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355938164705535475786) (lf 8560181056392919564330) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3473779))) (node (node (node (lf 1597579) (lf 900822189384204346) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1026932872340865100) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 7674512142180183867400) (lf 6510223437) (lf 6510223437)) (lf 16712130743)) (node (node (lf 253969) (lf 918834384642424860) (lf 253969) (lf 253969)) (node (lf 1548461) (lf 1103503963624030216) (lf 1548461) (lf 1548461)) (node (lf 1558297154224209946) (lf 101164465717260) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 50029725442067) (lf 1026915279752134700) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747289221) (lf 1130496975964553252) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 936833390794637338) (lf 131407277777063) (lf 131407277777063)) (lf 3440973)) (node (node (lf 3288653861) (lf 954863183003811894) (lf 3288653861) (lf 3288653861)) (node (lf 58829979607107) (lf 1130531061630828592) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 936857586492899398) (lf 15906676909) (lf 15906676909)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 109960491778120) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 119853881753690) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 7674593206973476683784) (lf 14698586323) (lf 14698586323)) (lf 2105595)) (node (node (lf 1204243) (lf 1026940568519524380) (lf 1204243) (lf 1204243)) (node (lf 1564849) (lf 1130512367516958732) (lf 1564849) (lf 1564849)) (node (lf 12913153249393756454942) (lf 8560054943508725055508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522845)) (node (node (lf 156132597514252) (lf 1116994970222805044) (lf 156132597514252) (lf 156132597514252)) (node (lf 13893181639) (lf 1130534359360454692) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755045) (lf 8781442902787499622436) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)) (node (node (lf 90068884532267570048622602) (lf 1116992771199942710) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 130854232694894) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 891820484265033796) (lf 7449944145) (lf 7449944145)) (lf 7113768971))) (node (node (node (lf 1237127) (lf 116555346771979) (lf 1237127) (lf 1237127)) (node (lf 105015777091751) (lf 138000521404464) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 7674728314962298044424) (lf 117112149942421) (lf 117112149942421)) (lf 7986864191)) (node (node (lf 46732801122323) (lf 94564442865708) (lf 46732801122323) (lf 46732801122323)) (node (lf 6644359235) (lf 1130531059751780372) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 8560226080294565445652) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 15235063971) (lf 119853210615860) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 137999850078246) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 936849888703545382) (lf 136904835916005) (lf 136904835916005)) (lf 3408231)) (node (node (lf 11068532859376786292748) (lf 9150566947541339553850) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 1130525565414785092) (lf 121509793800333) (lf 121509793800333)) (lf 2056437) (lf 100064886702132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863185889493046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 1117002666804510792) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1130531063778312272) (lf 14966989007) (lf 14966989007)) (lf 2040053)) (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414162721943142426) (lf 138001058430984) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 7674584201973245181964) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 10134659209) (lf 918828888426643500) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115943860034904068) (lf 1130500273828397082) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041038983332) (lf 828752501724708890) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591)) (node (node (lf 125355399856260) (lf 7822320307239519846454) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 1103489672657010736) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8560181059691454447664) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 981886982408585274) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1117004865827848268) (lf 1450033) (lf 1450033)) (node (lf 114912791199944) (lf 675614716802023432) (lf 114912791199944) (lf 114912791199944)) (lf 2039929)) (node (node (lf 1433739) (lf 1116992771199516700) (lf 1433739) (lf 1433739)) (node (lf 4228341815) (lf 1103512759717183496) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 8560226075896518934540) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 85232590831888008332066826) (lf 9150611975841031946284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 138001058660388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 828753601907441700) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 7046832167) (lf 981884780768084022) (lf 7046832167) (lf 7046832167)) (node (lf 99740291233317385788735498) (lf 138001461477438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909419) (lf 936859785516154954) (lf 909419) (lf 909419)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 112159514951756) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 125351439925344) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 6494019600652427411464) (lf 1728707) (lf 1728707)) (lf 2105589)) (node (node (lf 3422773267) (lf 7114326044) (lf 3422773267) (lf 3422773267)) (node (lf 1548473) (lf 1130525561656688652) (lf 1548473) (lf 1548473)) (node (lf 1585320401457315920) (lf 891813891221798932) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457321)) (node (node (lf 6375596059) (lf 109958276907060) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 101166210785318) (lf 15503843527) (lf 15503843527)) (node (lf 860263) (lf 936838888352776228) (lf 860263) (lf 860263)) (lf 3318163)) (node (node (lf 102816082649251) (lf 8486403096093294919738) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551661581) (lf 1130512370872401982) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385143260479536) (lf 8781695121958818873412) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 94567328546860))) (node (node (node (lf 4899086345) (lf 119856096346202) (lf 4899086345) (lf 4899086345)) (node (lf 7010591510958326464662) (lf 138002668888144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 891787498916200456) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 210014640652350)) (node (node (lf 10182981046450943836164) (lf 7527091331768779194412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 1130496975025029142) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 8559982887014198624278) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 12013887651) (lf 1117012562409111604) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1103478677137915946) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 1071957877524906022) (lf 136355080093924) (lf 136355080093924)) (lf 3391851)) (node (node (lf 97318390292621) (lf 1116994970223116346) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1130514570432561222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056439) (lf 116557292929076)))) (node (node (node (node (lf 1335429) (lf 1026920779659116598) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 1035937872572366920) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 134705744511064) (lf 16040714443) (lf 16040714443)) (lf 991351)) (node (node (lf 112711552835717) (lf 136347495776267) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816351084699) (lf 1130511267736879112) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549304248486494280) (lf 765688908372852748) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3178765)) (node (node (lf 12416376969) (lf 954857685445673004) (lf 12416376969) (lf 12416376969)) (node (lf 125907840311491) (lf 1130512368456482842) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 765696604954247194) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1103492971191943216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742765) (lf 8781695110963702595632) (lf 7315742765) (lf 7315742765)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 102261695397899) (lf 2483101701) (lf 2483101701)) (node (lf 11879694508) (lf 1026937269984690260) (lf 11879694508) (lf 11879694508)) (node (lf 14027423944) (lf 6493992579054663139336) (lf 14027423944) (lf 14027423944)) (lf 1693419988130267224)) (node (node (lf 1695919) (lf 109957605818396) (lf 1695919) (lf 1695919)) (node (lf 12819325111) (lf 1130493675819008012) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 8559964871516177481748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927)) (node (node (lf 102264984453258) (lf 918834384642424884) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412670172896167501956) (lf 1130512369127571492) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 8781397866791225835556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285)) (node (node (lf 7046733833) (lf 1026920777310273590) (lf 7046733833) (lf 7046733833)) (node (lf 8043708269824413548682) (lf 138002266783818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 1044949475108126800) (lf 7449960527) (lf 7449960527)) (lf 100064618266635))) (node (node (node (lf 13221666949) (lf 112159515033676) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 1035953265735155812) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 12013707411) (lf 126450951569436) (lf 12013707411) (lf 12013707411)) (node (lf 2105529) (lf 1103472078591655956) (lf 2105529) (lf 2105529)) (node (lf 1859683) (lf 7305766418486741418004) (lf 1859683) (lf 1859683)) (lf 3260715)) (node (node (lf 1335331) (lf 1026932871938015284) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 828755801064947750) (lf 7047258185) (lf 7047258185)) (lf 3490145)) (node (node (lf 837765199679471754) (lf 918836585679126586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 1130525565012131902) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 1044943972181147718) (lf 974947) (lf 974947)) (lf 918828891312324652))) (node (node (node (lf 1138699) (lf 125353386082400) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 1130480481410842632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005335) (lf 8560226073697495678984) (lf 14967005335) (lf 14967005335)) (lf 3162371)) (node (node (lf 116558232961156) (lf 9150404810258172526636) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 1130507970141470742) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 828759098526138390) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 3557072931) (lf 136347495694388) (lf 3557072931) (lf 3557072931)) (node (lf 57729796874249) (lf 1130511270018580522) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084363) (lf 936839987864404006) (lf 61030211084363) (lf 61030211084363)) (lf 3375473)) (node (node (lf 6936768500368374268044) (lf 1116994970223198266) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1103509465343000646) (lf 5436465227) (lf 5436465227)) (lf 2056419) (lf 126453166161972))))) (node (node (node (node (node (lf 548869) (lf 136348770959412) (lf 548869) (lf 548869)) (node (lf 8707709976289488437388) (lf 8412670170690432434248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 138002265997386) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 1155211) (lf 136348770959456) (lf 1155211) (lf 1155211)) (node (lf 2039993) (lf 1130493675550572552) (lf 2039993) (lf 2039993)) (node (lf 135254830104774) (lf 8559964867118130970636) (lf 135254830104774) (lf 135254830104774)) (lf 3285391)) (node (node (lf 1252030385236402182) (lf 7527172396562072010796) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 55530505183301) (lf 1103509462121775126) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 8560199059796312801302) (lf 125909316706469) (lf 125909316706469)) (lf 3547567)) (node (node (lf 6778429477) (lf 136347495776308) (lf 6778429477) (lf 6778429477)) (node (lf 128106595147973) (lf 1130525563669954602) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076801099) (lf 909828291207708714) (lf 61030076801099) (lf 61030076801099)) (lf 3506545))) (node (node (node (lf 1597575) (lf 100064887128118) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 9150566957436944203852) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 918828891447050372) (lf 119852807651356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227823600260169882) (lf 1103496267042521096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 882806691430170636) (lf 50033349713947) (lf 50033349713947)) (lf 3211535)) (node (node (lf 101165137297544) (lf 8412697176895033917484) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111478853765) (lf 1130534358689366042) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 855768597501820954) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244363)) (node (node (lf 1035927981061849222) (lf 918834386655871030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 138000521166896) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 936856486981271620) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 109960223260744) (lf 2483200005) (lf 2483200005)) (node (lf 3557187603) (lf 1035944469642133588) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 6494001586253917896712) (lf 6107586627) (lf 6107586627)) (lf 2056411)) (node (node (lf 3288473609) (lf 116554675683356) (lf 3288473609) (lf 3288473609)) (node (lf 1564861) (lf 1130500272888872972) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 7010510426915794632724) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 15944730714125) (lf 1116992771199516724) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106405347334) (lf 1130525563267301412) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870067985174806694) (lf 7305703376888051138596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 58827831877675) (lf 9150611981338590085174) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 138003608961118) (lf 1679437) (lf 1679437)) (node (lf 16040706222) (lf 8560199081786545356862) (lf 16040706222) (lf 16040706222)) (lf 116557561364508))) (node (node (node (lf 319495) (lf 116557293027412) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 137999045009434) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308434414017740820) (lf 855758701897170952) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 918828887084269612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 1130514567077117972) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 891794095985967124) (lf 6913024035) (lf 6913024035)) (lf 3375413)) (node (node (lf 11208532131) (lf 1026937269984591924) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 1130514568285077542) (lf 57730333745223) (lf 57730333745223)) (node (lf 991337) (lf 882806693175001126) (lf 991337) (lf 991337)) (lf 3457381)) (node (node (lf 26941055082509) (lf 8412697184591615311930) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1103496271069052996) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 1044949469739286608) (lf 679987) (lf 679987)) (lf 94565113888779)))) (node (node (node (node (lf 286739) (lf 900819990360948790) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 9150566955237920948296) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130525566220091472) (lf 7449862223) (lf 7449862223)) (lf 958565)) (node (node (lf 1155085) (lf 1117018061242564708) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 1103478674856214536) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830006422) (lf 693631314334793740) (lf 135254830006422) (lf 135254830006422)) (lf 3547567)) (node (node (lf 1499287) (lf 9150485875051465343020) (lf 1499287) (lf 1499287)) (node (lf 97926681079912863791333380) (lf 1130494776270176282) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 6125057707475405668378) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260741)) (node (node (lf 94569074278532) (lf 837769593363054646) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 138001058758704) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355938164705535475754) (lf 8560199070791429079082) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619))) (node (node (node (lf 1335443) (lf 918836587893719098) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 666607517547266056) (lf 6510223433) (lf 6510223433)) (lf 2023655)) (node (node (lf 647185) (lf 100062001020956) (lf 647185) (lf 647185)) (node (lf 1564735) (lf 1130525561388253192) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 1044936278015803404) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 50031738724379) (lf 94565114314796) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 1103478676735262756) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288199) (lf 8560226083593100328986) (lf 135805324288199) (lf 135805324288199)) (lf 3457357)) (node (node (lf 2617548809) (lf 8486457137089800208438) (lf 2617548809) (lf 2617548809)) (node (lf 99739700883462732043010058) (lf 1071953476190060592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 108863999901766) (lf 15906480301) (lf 15906480301)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9150612001129799385178) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 747672310840082440) (lf 14295916739) (lf 14295916739)) (lf 2056429)) (node (node (lf 1543675923) (lf 119853881704476) (lf 1543675923) (lf 1543675923)) (node (lf 17248542897) (lf 1130514566540247052) (lf 17248542897) (lf 17248542897)) (node (lf 14967070927) (lf 8560081965106489327636) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 1279038238836817932) (lf 918844280247222324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127007486189767) (lf 1130496976098770982) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 1044936279626416164) (lf 7047274597) (lf 7047274597)) (lf 3539291)) (node (node (lf 90068884532267569981440010) (lf 7822320309438543102010) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 134706147819630) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 936856480538820676) (lf 7449747505) (lf 7449747505)) (lf 9329000476))) (node (node (node (lf 1368199) (lf 116557561544788) (lf 1368199) (lf 1368199)) (node (lf 105015777091735) (lf 138001460928574) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 882780299661443080) (lf 121510330671253) (lf 121510330671253)) (lf 7986733119)) (node (node (lf 29139004465157) (lf 94565113954348) (lf 29139004465157) (lf 29139004465157)) (node (lf 5570650179) (lf 1130534358286712852) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1044916484390453268) (lf 15504007363) (lf 15504007363)) (lf 3522869)) (node (node (lf 11476983971) (lf 1026940568519524404) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 1130525563401519142) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608659657) (lf 101166210547750) (lf 128108608659657) (lf 128108608659657)) (lf 3424615)) (node (node (lf 11068532857727317475340) (lf 1026922976333529146) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1103509465208782916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007267) (lf 102263909990452)))) (node (node (node (node (lf 1106053) (lf 981884783653765174) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 8486529204579442917448) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1103512764549021776) (lf 16040730831) (lf 16040730831)) (lf 2007269)) (node (node (lf 80999653353768227677749252) (lf 1117019159478976523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916399648923) (lf 1103486371437723656) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 8560027917512914272268) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 12416376981) (lf 918828889097732140) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853827) (lf 138001058578458) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 900819987475267638) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 1130511270421233712) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 8781541988576371720240) (lf 893035) (lf 893035)) (lf 3449251))) (node (node (node (lf 1089541) (lf 981886982677020730) (lf 1089541) (lf 1089541)) (node (lf 401453) (lf 8412697198885266473044) (lf 401453) (lf 401453)) (node (lf 114912791199944) (lf 8559964864919107715080) (lf 114912791199944) (lf 114912791199944)) (lf 13872496543863466164312)) (node (node (lf 1695883) (lf 102261024309276) (lf 1695883) (lf 1695883)) (node (lf 4228309039) (lf 1130534357481406472) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 1044912086343942156) (lf 122610245066907) (lf 122610245066907)) (lf 3326229)) (node (node (lf 85232590957989897477251082) (lf 9150620983040286703660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412634141899923931268) (lf 1130507971080994852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 7305658340891777351716) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 7046750217) (lf 8412697182392592056374) (lf 7046750217) (lf 7046750217)) (node (lf 120410416455883) (lf 134703329247300) (lf 120410416455883) (lf 120410416455883)) (node (lf 909415) (lf 1044946176573243466) (lf 909415) (lf 909415)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1026932874287022156) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 1117018059967332448) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728659) (lf 828759097586614280) (lf 1728659) (lf 1728659)) (lf 2105581)) (node (node (lf 5570256915) (lf 136347495694364) (lf 5570256915) (lf 5570256915)) (node (lf 1548465) (lf 1103512759985618956) (lf 1548465) (lf 1548465)) (node (lf 193520556818520) (lf 936849887495585812) (lf 193520556818520) (lf 193520556818520)) (lf 3522857)) (node (node (lf 4228112407) (lf 1117002666804314164) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 134702523793446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 8560226089090658467876) (lf 66527500755017) (lf 66527500755017)) (lf 3342687)) (node (node (lf 783720904639398026) (lf 9150485882748046737466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531386436) (lf 1130514569895690302) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657385143260282928) (lf 8560199086184591867974) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 819749699509993516))) (node (node (node (lf 9740205138888510980100) (lf 1035947770123173978) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 138003608412254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 8560181037701221892104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 210014640521278)) (node (node (lf 10182981059645083369476) (lf 8043600165833586163756) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14161584323) (lf 1103478675795738646) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520133) (lf 828753600967917590) (lf 59930162520133) (lf 59930162520133)) (lf 3522871)) (node (node (lf 15235113123) (lf 125351037239348) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 1130500274902138922) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 7674737338654227218470) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441003)) (node (node (lf 130304007577771) (lf 9150611983537613340730) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1103496271203270726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023651) (lf 9060483124)))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 9150620998433449492552) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 138004682096728) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 94567463469188) (lf 136348770959466) (lf 94567463469188) (lf 94567463469188)) (node (lf 9224227824150620029098) (lf 1103490769484300296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549304248956297288) (lf 8560054939110678544396) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195149)) (node (node (lf 1220745) (lf 8412670155297269645356) (lf 1220745) (lf 1220745)) (node (lf 125908377182403) (lf 1130514567479771162) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 855785094605422618) (lf 56631493189671) (lf 56631493189671)) (lf 3457353)) (node (node (lf 127005875298467) (lf 8043699250522946633782) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 1130514568956166192) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893029) (lf 104465953390654) (lf 893029) (lf 893029)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 102263910383674) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 116555346870356) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 828752500516749320) (lf 1728595) (lf 1728595)) (lf 1153058410315284712)) (node (node (lf 113261375733894) (lf 109958276907036) (lf 113261375733894) (lf 113261375733894)) (node (lf 12819325103) (lf 1103473177566429196) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 828747003763834900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277079)) (node (node (lf 119857170497674) (lf 981884780365135924) (lf 119857170497674) (lf 119857170497674)) (node (lf 1630279) (lf 1130514568150859812) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 6494019616045590200356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 7046832137) (lf 1035927976699232310) (lf 7046832137) (lf 7046832137)) (node (lf 927853687049044106) (lf 134704134553680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 1071971072872398928) (lf 7449927759) (lf 7449927759)) (lf 94567328481308))) (node (node (node (lf 13221798021) (lf 1117004866834595916) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680295) (lf 9150621013826612281444) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 891813890416492552) (lf 48933972369429) (lf 48933972369429)) (lf 2007261)) (node (node (lf 14161191059) (lf 1117019159478976540) (lf 14161191059) (lf 14161191059)) (node (lf 2105521) (lf 1103473178103300116) (lf 2105521) (lf 2105521)) (node (lf 6913040483) (lf 855765298966937620) (lf 6913040483) (lf 6913040483)) (lf 3309867)) (node (node (lf 2885984291) (lf 112157300195380) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 860261) (lf 828759099599880230) (lf 860261) (lf 860261)) (lf 3514795)) (node (node (lf 1417261) (lf 9150503897146556252218) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1103509464806129726) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 8560289158177139441734) (lf 974931) (lf 974931)) (lf 954857688331354156))) (node (node (node (lf 106507) (lf 126452897726560) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 1103463281693196296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 8781587002582412951560) (lf 16577716423) (lf 16577716423)) (lf 3195139)) (node (node (lf 1237015) (lf 7527109346167288709164) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 1130512368188047382) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 8560081966206000955414) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 55528894275619) (lf 125351439925300) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745161) (lf 1130512369530224682) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084331) (lf 8560226090190170095654) (lf 61030211084331) (lf 61030211084331)) (lf 3408241)) (node (node (lf 8707709976289488486564) (lf 7822338331533634011208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1130531063107223622) (lf 5436465223) (lf 5436465223)) (lf 2056403) (lf 9060565044))))))
set_option maxRecDepth 524288 in
private def p28655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca612182569e4f2f5c2048be295cb0224323864900762b94792c0db02853c8e12482b505253c861188f1f882e171a359c6b30f421a5278ecb130b122c7a5e5c2351e3a2b240cc82cb16b206b40d981b5166a2a545e58e1f1d9d3c7616586010bea192411882c31e3a09ec5ac81b302322a5270ace1515053c763248231058609cc2e185f50bfe14e478dc4910846171a78cc417017d3c5e105820d169d3bee20584071df53c56324826f05853c4e0dc8b2a9e2308c42e34f0f81b639aa786c167031d1a1e30986869ddb0fec2e34687848605ca2dfc68700ce1aac36880b30b7e0672596cb2d1dda2b0a785c647170238e45bf4f0982c214840ce4f0782022bd2782c1ad03662a1a596c1e703c62cb234bc78f0d2d3c0e3238aa51c722a82780c06502053bfe2c48b669dfb191c204840d1df72d9c71c8b629df30194766417384ae05cc1494ef78f661be277ac647011a38e41e08acd07c22fe2779c61304ae3bc673186389ddf04945464eed83c22af2775cb670a422fd234fc7a10d3d38263238b0f163e148471c8b1c8f6317a43258e090f1119de73686768d231a443d886769dd32fe42408c0e9d1313f42f48e890ec13b9e02b809e9dcb1e8436c4ee38d4a1e7c34e4ee1810e013404f4edf8c9216d44fc4e8788223a1a357c409081a2fd2344c71d01661a2435746838d063b7635480b29db702cc1a186a91db31e3c38b4ed780ce01a45b14ed582ba0772769c5211da13a1e04386471d0d3b4617483489d9300bc0ee4eb18c8e10242068eaf973e38e45cd4e7f811239fa740ce3917f52b267578ea51d020b2c5bc8eb103323abc1658ea5045a1924161825d04e63b245644e1f80a2387a764cafb00de3adc0a880d300ca030c0f1821701063b2405f83fb1d993b3e2e78bc09d9302343f4858917793ade74a8b169d630b2c5c74eaf845a01bc75881671d6e3aba762c78f0d793afe35e878f0d513abe1168eb102ce015c0438eaf00de066432482c3017e09741398e951d7a06947628b17171e01bc2fe85f51d7e14f4209834f00f63b1c0df8bca9d7f08441fd816700de14c475f8afb00ca034c76480c71d9b02cc3548ecb8d061af40844ec98bfe17d4763841509213b1e2e78aa89d8b2bec0a88b169d87173c5904ec182a205545824ebf9d5601ea75ec08101062c4a75dc0cb018e2aa275acb1502a22be235cc79f0d713ac61168649058609b475a804d1d613a460328e909cfb39f43494eb9845a01bc75bc26d03453ad6329864f045a021c7578eb383fe027a758cb35171e06e454a4eaf8c9205bc0ee46878d0e1afc0804ead82a20402755c56f03293aa60d98bb29d4f1e843624ea58ca6193c3248203040e022c1148ea382d20772750c6471c720f941f08c0317e63064172835b1d36308474fc41b09a13a763cf87129d370ffc03481551d3302cc3548e978d061c5c1a04e958c92191c749c089028139de30085f500da01bc13d8e769d23034c747c0b30d521a0c35e81029d1b06cc5b94e8b8f421aca744c7b30f113a06324808b1d013a1e1f083c09c5302347144e85824a2ada741c7a70ee939fe32486471cfd3a0611481d883330b2c5e84191832200740cc4e7f81c2051273ec79f0d4939ee323840b080e39e66018e39181939de32480b9058539d6037822d1ce7059c0d147838baa1a3634687829bff37fc31b4e71803e00cc0c74e1380a6384a737c6751cdb1ec434887a38f46192a735c6490c8e39a604481449ccf17fc2fa848c9caf18cc140810f049a09e2722c499085e159472246f78c320c8426384708d1f1a3c37b41739cae1be20b8c17102e61822732c10f04f5398e3c98e618f4e1ba272cc64b09b239643d24e5f8c5a185433d82830c8139760b680349cb7189433b46f18f661bc272cc7a70eb1395e3d986e69c5b0964375c64b1c5a1baa72ac60d0c75394e33d8e518c2a18ac14386408e8f09040cd82668d8f1d1c3d986c69c9f016c0c94e4d8f661d1a345c68b0dea09a2365c6cb1c971e5c3754e49844e075a33ec4c70b560cac1f744498882112418680150e121e7c33e4e478ce6174c3d887b30ef9391631b8e4389aa39063ca87970eb538fe30b850d0cc611c271ec01b00620cd271dc16b02d238da247c2fb091d38e6046841905f60f121b3c36718f60d8c63a436798ee31f41b38c72854b192415582a49c6f19241524c7786f20d8463b4e3580e218bc1ab4001800e001400083ff06c20d040818e338e3214be3bd86be8a5301c420c83570a5214bc3044e31816e02ec01a45018c1e1404717c64b0eca38b63cb87a882db05ac0b686089c5702345578e2988360f12713c62b0c7d389621180be9c4717dc301848a8c8b19ec3224e218c52190a3a8c79f0ea1387e035839700f5387620a843a9c3701ac03d4e1980d60e5403d4e17844a1722247c08d08320ef2244c48f0bf2122270acaa5094a2aba707c08d05ea383a709c06b072601ea708c41509a1383e1ed8411077938362548e0b8c961d1c704c7b30f45381e2cd83a90b213816306863909fa1e4c3b1c7a70ec5380e0f58e018c961b8c3c287aa9bff1e446fec7b30f6137ee072813e9bf3180c2fc85430a7a08bc0d14df78c1a15ac24c863c9beb1834310863a88a3113c22880349be705bc11381aa9be316841eb4def8336070231bc60d0c6d37b6215842f1455) (q (ReplayFast.packedGroup 6 0x1c5c35387a10db21b14352879f0e6601b405b842117ea0d9473d81c91f9204cc7e8c011068139ee031815d002605841a18e7b16cd3f26328864f03be3f2404f80a500b20fba7e4cc0508022b3c04a84cb08613e6e2528f7f1fb23f447854f7f8c922e0474dc08b1cfa3f225e3ce9b1fbe2f741658bc69d3704bc098808100c63e6c74d84271fc20824112823104563e145bd8f7f1726030401c81e31e92025a7e6c027017d3a6e7cd80810ca2191c3278fcd011a10741e083c505c60bd41fc808f1fc208241188f851d363eb27f0cfdd1f9b3e6c2528bd705962ef27cdc4a50c8e19241468fcd004a008401380b9017607747cd4f159e2a2f1a7efc649051a2e1c0458e7d04562d1e0ee8b4716dd3f7620e85c69faf2f5c1188fd69fb708c405f4fd79e2a2ef27e6c4a50c920a347e68fab011639f411581dd02d23f5c7ecc649011608ac0ee80330c8e10741e24fd79f8e2d9a7e6c28d094a04bc098808100c6191c2058fcd084e105c7ea8b811f8202341e080c1007202fc1e3809904123d227e6c4a50c8e3f2c046841d078a0b8c7e68fcf017e08ac5c14fd5882e3f4e11585c69fa3129432886470c9e19247e5808d083a0f041e2803305c60bd41fc808f1f9a3f3c7e0822b03b93f3e0408e9b81920d9474d4fcd841202fa7e5c6491702022c73e822b1f9307745b381691f8f06bc59f4fc595aa3a1c6074fc395b23a1c60c4f8597ba2f6c56584a51f093f065c38ac3170612947438b809f7f001c03b4fbd95fa2c047ddcf9107693ee61648b789ebb19c47ae4fb796f63d5c5c34f958ce2302253bc28d0b1212942538f91039a073c1d88a770cda3e527dacb05094a2c027d9cc030ce22fea7d8cfb1042a085c5ea8f5f17c53ec67a18b7b16fe3d7c7ad4faf8f1e1a027d4cf5b1f5139e63238e789f5b191c5ea8bdd1c7212945eb4fab9e1612945c34fa996f6085c5f14f9d878a3e7417a8bd29f4f0f1c1e04fa580c602cc355877b0e061aa43c7871706be0b941a182bb8a2e06a412e82ba9f473cdc78e8b26876b16241da4f5b842a3d6a7d0c4c91f3f0cfc2fa85ff09213e76354878f0e2e0b8c019806306be39ec1a14f9b878a2e027ccc2c9178d3e5e34b87349f2b05940b18f938b521ec27c8c215051a00440098139075a073a7c7c689068d3e361a0835f17e52b6e17182f515b60d027c5c671170d3e2671c8c088d5f1abc601840518193e1e35280b29f0b3a1c5eb4f839ec2083c5bd4f81975a14ac5cd4f7f8c8e101c2058bd71efb38e45ea4f7b9ef6086c10e8b5a9ef72dcc10c8be29d033a046044b4782d206bc5a34f79835e2cc27bbc1db035e2c327bac67116f53d662908f589ee316244f581cb07660ed4147866b1ee13dce2c489ea9ee316a417782f10f613dbe5e382d917513db62c48b7a8f171e9c3c585e89ed7058414681df03913da61648b589ecf034c0814f658a2e172a7b1cb8b03b62d327b0c21504162e4a7afc5390b953d762c48c089df7191c77d4f5b843a2e2a7acc35f068539ee28b81a4881f103c73d4f578ce22e2a7aacb9304c62be2751c22305851b7e3aa86de966319245988b7701163a8a7a9cf53164d076e0b481da9ea70a345c5470d8f1e1c327a8c16904053d3e382871c9e9b021c32481f503b13d2e11285c69e933b8c0594f4780ae07e40b4818e9e8b2ddc1468b929e87022c73e41db8c92022c0f981da9d73059c75c4f0d80b63c327a0c0630182025c03b8f3f8d2e1a8279ec0d302013cee0378e729e73020c0e44f358c1a3cd279bce9502813cc610f81dc9cfb192473e4f258f6a1bee3d386fa9e1f1c14351414182820a0458b4eb7810e07ec7734e7d82de089c0ee4b23961e06cc58a4adb86be2c6a411c4d1083e123237cc22103451bce31c86e98c961e4c3d387a48dab1bb40a1c7850da905063798143056a050231dc5f50bfe121a2f6c0b31cfa01da0a0c8270c7619442f686470c9217fc459814108e62b6c4a280f1136118ee78786f3055e194c326863b02420b8231dc6f3023e2a0c07481430dd22c5c143863a8dd30ad4411463b94ce050c31d8945139a090c12c86ef0e0e1e7479a81bd036e2c347398b0e8c77050c15a86f28287050c7988af10226050c7988af10ca217b42fa864d0c9217fc4f984731646278c24a89fd02361902130c2251e3d050e0a18649107e0984324828713fa20fc32885ed0c8e17fc0a089f308e61be459142618c8e19240a08b168287192441f8647028627f41438f25162d050e3798649131e0984312883f0c8e18ec37489e301f2050c0908b168dd3192424a89f28c77183431d87930f4e1ba4074864904b2252a739c2211ce5390672084d68de71bcc75b8b191e63191c324883f02813ade1658eb68df312544f146f39e6e0b2c37941738c26090c0c081728de71bcc4a286f304860a4c37c87b30dce1e4479c8f3113993ce630985ed0bfa193c30e863904ae15242b1817b0a1e271279bcbb50de6251453786f30bda17f4327824305261be43d986e70f22095c0bd8187138a143c2a48f35050e273279ac61d0c711d263d387488de73cd479b86f29e6b0924312826901fe3cd472d87b51e6f1e9c37d8f229e6b17d42ff84c909151e563cb87948d5b1ab40594f33963239fc57e47398f4e1ce2798c5ed0bea19343204f2f8c26090c12c4f2d84860a4a795c5170b81) (ReplayFast.packedGroup 6 0x3ffc6078fcf1fda145c0d2815d0b76073a7e7c217002616d40e74f8598422fec206806316de14841a34f6f8d0629dc5c3808d1cfa2dbc7b78f8497db191c71c8bfb06be0d945f68e0f181d3dbe046821f168d29de3418a77018e3dba7e6c5471f1b14844fc4f4d843e3d3253bcbc70d06302453b8bdd1f1a3e665b78f9915913e363418b2d9f323e1253bcbc70d063084204808100c6054c10e80b30d4e1e8436286d90e4a2cb47a18a77170d2cb65e3868318421024040815300c6087405986a70f421b645b78b2d170e16241468161039d2cb63418b6f178e3084204808102a6018c10e80b3165a3e160d98ba89d43161c3d84e9b8a420d22596c08b0d4e1e8433f86a50f3e1a74341808100c6192410f8f4d03b2077456a81df02ba00e41d3cfef012e0e9c096c12d00291a0e5e38e9b165a1a0c7508f8d018203247c282cd15913e365968bc71d361a0c7508b7d042e023420781550102018c32380b30d4a1e7c34e8fcd15922e4c2e78bdb1f1a3e127acc1e31eb13f365e3840f010205545968e9b0d063a845be821700c602cc354878f0e2e1a943cf873304423ffc8038fa69f8316cc7f04fa797b60b245e04ea182aa02047e682211ffa3f341108671081e085403180b30d521e3c38b86a50f3e1ccc34e86471c72300c5d98ea1011a191c7e18c191f1b078c2088f599f4e3fba341ce9b178e3f047c68683018e03040648f8504463fea341cbc71d363f047c68b7d011a191c05e83c505ea0b8c1048e39081e0554040806301661aa43c787171eb2088c7eb86830a4240227accbc716fa018c7d68b5b1eb22f4a7c6c08d0c8e02f41e282f505c6082471c840f02aa02040318f8d0166030406486711f853e3633886a90f1e1c5c20780631f1a300a7e0ce9b1f9e3f0406380c101923e141668ffa9f832cb45e38fcf16fa085c3238e9b1c72023420781550102018c05986a90f1e1b3c8018fd71fc63f047fb4fe3881e02040aa8b7d042e018c05986a90f1e1c5c80585211fc5402e5ad900985962d62801cbc7081e02040aa8b2d1f9e2df410b806301661aa43c786cf0e2e1a943cf87330c8e3a6c71c8fff2006401e3238e391d4240165ea82c91775400e7fb8bf89ed33da45ad500184ba0b0a7ffc08d0c8e3f027fbc21700c619245b58bdb02c21484161825d03393f3e5e38e9b165a05540408fcd8ce23f3406080c91f853f3610a840f00c602cc35286a90f3e1e3c39987170c8e38e4601808d081e3a8460c8fc188223f341e24ea180c60d94046864709960d0421882e3078e0f0a596c6471d3638e42fa86490bfe2cb47508f4316f608b47d5c2c304e612427abcb5b03662e4a750cbc7165a2df474d86470bea38e42fe854717c716d42db8edf025e23725bec19917c52cb674d808d178e103c0aa808100c6194c323864f1d4202f410483c1078a0f1c019801f05c60bd47ab8f4304423eac5be8b771f9e00fc1af80c71f8202cc04786a504061e7c34e870901360c3c59684f503253d5e7508f57043e3fda7fec0c701923fee5638e8717453fde5e386711d533aa45b94f57978e3d5a750ce9b178e3fdc7508f431ead3fde0468649018e03040648fc103ba009405f841117463d345694ea1978e0abc7bd8e9b081e0554040806301661a943cf869d0ce23a827f7c03901353a8604680810c8e19245c581d903ba077c019816907862d341e38ea1007a026c56c4e9b894a3a6c7f78bd7045a088c7cd4fef894a2f1c78a4e9b978e1294606840f02aa020403186491d362e0410b867117ae0b0c12e8f7f01661aa43c786bd1fde3fda7bfc0c71efd3a6e2528e9a9ff3173c5cf4ff796ce19c47fa8bd69d37192474d4ff583663dfa78ac67118192f1e5e38f151fea3f7278acbc71fea3c7c5e38f151feb08941178ff397523fc60d98b6e9e2b3c542e34fe787fa018c1748fe69fdb018c7f3c36506853c565e38c09181e02dc2108bfb1fda2f745a38b871fce3c547604fe78c920b0c1b28bc718120ba41fe80631fce097460483fd0192020403187170e321e3c3bd86a90d7e02cc1098b6f1fdf09cc79e8fb49fdb2f1c2108bfb06ca0ba405b83fd019202040318153168e2e1c10a80b30d521e3c38b8fe786863f7e28b85c2968f192473e8b46978f3f7c5e3822f044a082405e80b5094a055404086471fce38e41e08e8707b60f141718ac70b82145c7eb868380c6102c3418fec958f031c0608ac69fdb018c38b834306be2d7c0d98b969fd72ddc7f4c1b3169d3f9e11782251f353f7e5e3822f044a082405e80b5094a191c7cd8e39078a0b8c7ef8fe596d606cc5d14fdf9f9e3f5e5b18fc983662e6a7cdcb9f03662d9a5e3c5c7178e12942fa85ff084210747eb84909eff0b345cf4bc79e3e2f1a73dc649011607740128fe4978f3f747bf82151fbe12940aa8bc70102018c7da8c0501a6032420080b30d4a1a9c354879f0f421e3c39986c50db21c5c36781331cf6172c28b8fe317ea3d7c5b3826302c2067273dcc050802032405b80bb08422fd41b28e7b1f9207227bfc4a50c8e3dfc7cd808d083a009c1e24fdf9e3e3f7a7f2c08b017d3f7e0368bc71f3608547ee84a502aa02040318c050192100405986a90f1e1c5c7ef85cb0a2e3f8c5fa8f5f0a562d9c0db8c0a9fc710047f0c06306ca0d1a7efc081094a3014064815500c6100405986a90f1e))) (q (q (ReplayFast.packedGroup 6 0xd9457cc2e906812b0e0538683025a106c5618af916bf2f5c1648bbc95f31a0c21185f5083e17f42a380a716fa19242c489f90a423da2561c0a70d06108c5be812d042e106c1fd80bd0102018c324813101661aa43c787170d9e3da40b085211fce06748008bd6825b1a0c21180a7025a2b0c7a18ac916f52b0e3418423025a0e9e0538b7d0836107c1fd85fd0bea151c1d381311dbe14842e78b52874f08441d38ff88423084410d8b52825b029c0968f43158504b6053868308462df420d841f082a17f42fa8547025a3cac4ed8b5f014e0b3456549db8ca2193c04783cd07ea19244ee85bb13b504b605383fb010204c40978af902c604b45afcf4d15873ee45bd412d814e1a0c2118b7d08360fec561812d15812be6053868308462df420d83fb17022d9c096c21b0259058e01c82e9079a0264350878f0e2e2d7a053c6830c8e058c06380c101923fec7fb828d1ffa021c05389d520063bd470889d5055e132430085f50c9230147748bc716d609fc1318f4b131e162460c49d5882a107c5fc40a78d06058c06080c91ffa021c0638ffb1fee0a3403986470bfa17d4324833f014e400c7a58f811f86151c74383c116d60f942908af907362752801c06f044202fa053c6830836029a7fec6471c222b4a7c0c6471e9638446028c190b123e027fdc6471c222e8a7fbc6471c223f965698f4d17053f5e5c58f4d15b1029e0b180c90182031c057868300c6105474d8c0517462b4c1748f4d1706029c3d087151f9b01d41a040a78d8a1b6439280a69f030cfc2fe85f50c923f345b541638d06191c74f81629ecf100c7f08e789ebf191c20d8f4b1c223f925f5c37108612be61b4835f17d5058e341864702c629a61fd84d085d708bc7af416395f208540a986830102018c05986a70d521e843c786c50db21c9435e816305d6029c5fa84811ece2c02175c16315f20854040815300c602cc354878f0d7a1a0c1198a691fc20baa534c0631ece29a2603c2210b8d0bae341823315f20854040815300c602cc354878f0d7a2bcc5328a6905d629ce53985c0978f3ba45814a73836606dc7c042eb844a0baa534cc0309022c2a532c15301022f1a175c2330b8e2af46014233883e108c601416395f20854040815300c602cc354878f0e2e1a9c3d087250db21b141468683099208cc0538a7302ca058c1a0416586d2301a0b1c6d90102004c17581cf0afe3832099c0bd0479029e146821502a6020432484a71f2216241d881cf107e07341e385a9001e057c0b2816303be19b409980950f6229945348057014d3cae7758ede84671a0c1198f2b181a3f262118fe09e572be410a808102a6018c05986a90f1e1c5c35387a10db21b147c88ffb045e3f5a119cff704663e6a3bac7750f4e1ed4339423395f20854040815300c602cc354878f0e2e1a9c3d086d90d8a071415786831f222d7c74d8fc904663cac1a44ffb95f20854040815300c602cc354878f0e2e1a9c3d086d90d8a1a0c7c88b5f1f913fde3418ff71ede30327fbcaf9042a02040a9806301661aa43c787170d4e1e8436c86c50d063e445af8fc9044a3f5e7fd83409f93018c74d834106920da428b85cb183d3a6e20a842318312d7e0318e9a95f3054c34180810c8e192457c808d1c72106c1e2803316be2e1473e8fd903ba087c7eb840d1d512e1632383a51e160ffc7088b8296bf191c20d808d078a0bd417180331c720abc0318649170a39f47ec81dd1ef6087c05986a90f1e1c5c7548fd700c60d041a4835f0a422d7a5c2c647083602341e282e3074a018c7858b850e2e1e3c35480b304123f747ad4af98d063f3c57c8abd0d5d2be67fb821d02a61a0c040806301661aa43c787170d7a2be47a18b811eaa3e165bf84811ece2bd27aacf4305d22e16031834106d22e1274dc36506812be67fb821d02a61a0c769812d1d361a0c0a9821d0102018c05986a90f1e1af457c8af380c62d8c2408f6715e52be610e806301661aa43c786bd055e3f2424081b3020f018c7aa810715f13a6e10e81531f360e9e040806301661aa43c7871705d20e9c1a0836916d92cfe045864903ba05a478943a785d2018c05986a90f1e1c5c74d412d8116020403180b30d06192410f81db1e9a07640ee81df02ba04b455e83a717e92af6323841f09a10e9e35387a10cfe1a943cf869d0102018c59e8acd007a0e9a096c08100c602cc35387a10cfe1a943cf869d157a00f40d78b6715820ba40964abd8d4e1e8433f86a50f3e1a740408063167e2af41748039025b04b404b4ed3843a02040a9806301661aa43c7871717022d3c7698b7f09023e12769c0631da53fde3418fcf0c8e30347fb83fd1c2230627fbcb8b011639f45b982af1ef6054c040806301661aa43c787171fee300c2408bc716153fde1748ff71ff70da460f4ff780c60d027f1cb8b011639f45b981af1ec53f3e2118fcf1fc308bc2e34fcf88463dbc7e98fea9f8b10141ff8b811faa30127ccc20f04322d4a7c2cbc715e93dbe2118f4a978f034c53bc2631df11a0e5e3868314ee3dbc5f68bdd165b2cb47cc4bed9f0a02040a9828d17d93e1606080c91f892fb661082170c8e38e45fd840d011a018c05986a50f3e1a745f68ba90b9e303c74384111eb22b525f6c6471c722fb46108bfb081a085c03180b30d521e3c38b8f8500de1a9c3d086d90442) (ReplayFast.packedGroup 6 0x107c2118e9b13aa3dac5b541378e3a3d2c80881530102018c38e8f4b1ef602cc05386470c92147c19f8e39026e3e441468f5d13d53e460388eeb8ce22cf45c3413782a6020403180b30d4e1e8439286d90d8a029c32386491fc639e414681611f220ebc41b813703920f1c04a81df014a2b6228fcf7b014e191c2fe85f50a8e3ecc28f8ed58a423baa28fc6a70f421b643628153014e02043238649184229e47f1828d02c227ac09c81c913d219bc06b80d50b3a147c3d8471d800e1c747bd8ed51f66104c607867118313b562fe85f5067e151c80881530102018c05986a90f1e1b3c05e80b7014e191c3248f950a4227a414682b50ce22e1c76a819c9f2b054c040806301661a9c3d086c5014e191c3248c2114f230647f184111e2a0a34769c9eb027216142c5866f17a7035c06a87b08e3b02f40a980070102018c20e8417084230145b58bf905d2086405986a90f1e1c5c7ef8348800f2f4c0038b5b0e3a029c04080631da63d2c7bd8b7d200a3e4e32385fd0bea0cfc7b5c5210a8e3bae2da8a509da7029c040841f0846106c5ea8b7d17ae14841748fe71ffa307e38a8be58f421c92003c00717a70fec1ff840307fa3d2c73c40078e3a191c00384d0967b022c10f80be95ab02341e041cd80c60d94775400782a61c740408063083e108c20d8f7b01661aa43c78717000e2d8c0e68b66800f02040a9806301661a9c3d087250db21a943cf869d0836107c05e80b7014e192456a836504662fd45f283b3075e16240038f6a95ab02040a9806301661a9c3d087250db21b14211841f0836029c56a8bf517ca2cf41d74ad58102054c03180b30d521e3c38b86a70f421b140538ad5051a2d1e7e8813895ab02040a9806301661aa43c787171fc63b4c29081db1fce3f1a38ec427014e020403186470e3a2d1c60d8ad517ba2d6c5ea81551c722f5c7a58f7b16fa02cc35387a10e4a2f4c7fe4c1b8c8e10041fe8e8095ab2d1c38e8f4b1ef63ecc3238e390102054c03180b30d4e1e8439280a71f260dec60d8ad51f2a307a60dc08102a6018c05986a70f421b14053801102720a3460d8fe29f271a9c3d086c50d4a1e7c3498153014e02040318fbf1f2600161468139000a01da7cac3b51f293e4e3238e3915ab1a9c3d08725014e020456a8fe2968f1c74053808100c6191c05b80bd07f62d1c5ee8a6f17aa055471c842117ae3dec5be80b30d4a1a9c3cf87a10d3a1b1436c87251ffa001c008801305de0bc409c901316f60a3c2c481cb076619ac7c950138c923d340ec8acb03be0f3404d4ffd876a0ebc5bd83cd1e9a2b2a5e9c6471c722f5c328864f05c60b9c5e981b7035e2f8459b83870a12017c75b83f5066d2b563388c09170e0ebc7a683cd15a92d1e38e8063014e3ff41fd808102a63dec059900d1f662d1c1bd8c1b8ce2306a806c6a70f421b643628153010239e47f18f91201940465b7900f8ce22dca5a3cfbf168d403635387a10e4a0fec05b80a7010239e41d783c707920f345f98ad900b202825a3c6471c721a9c3d08725014e19245a38fe3051a0d344e84b4787f602f405b80a7010219c45a38c09076a2e1a7dfc6a50f3e1a4c0318fbe9ffb054c1fd80bd016e0204324841d08422fd45b1821901661a94353879f0f421a7436286d90e4a2f941d780071f223dae5bf8f4d03b22b340ef809a97cb086405b8081078e0f241e68be5159a3d3402c8b7f1ed6028a59ec15301023e445bf81af03b62cf238ec08100c60ffc1b2871d1e963dec8068bdd02aa3ff2806c71d1e963dec1b283ff0102018c0a98ffd81661aa43c787171dd53e3e5a78f4d15813bae19f8341068e0b8c1748e971dd6303238ec36507fe0204031871d17ba2d6c0aa8ffd16fa3dec2908f8e9ffb02f41ff80a70102018c20e8bd705d23ff47ef8fe69ffb1c5438b87a10f1e1c9435483af01660f341098fcb95963d345bd471d87fe020403181530e3a3dec05986a90f1e1c5c352879f0d260d941ff8f0f80c63ff238ec41d02a602f405b836507fe020403186490d0602cc10a82191f962d3c1748f4d03b20d0456081df0e3a0f347878fee8d07018c35386a90f421e3c3628717068204b60a980a7010200441748139051a3f2a053c683014e04b406380c91f860b347fd500b8c0217d4324822305860b2473250079e222df2802cbd509022bf406981511d1d400605986a50d521e7c3c786930e2e3ff603b800706813f0e3238fc29ff3191c2684fc39c222f6a7dcc5c704623d5a096c6470d0604b42684fa784e60b0a7c0cf430bea19242ff8b7b058609cc24643a78c8e38447d34165881a0cfc03183a705c60ba474b8eeb02ca0d1a74bc6471cef02341e24b6d9cee02fa1d3c40d00c60d041a483690a422db2096c0a70d06107c2118b7d025a27541d38b5f8b9e2e6a1d3c0a70d06107c802812d814e1a0c2118415025a2f6c1d38ba315922b0e0d98b6a874f029c34184151f4e04b6053868308462df409683a715921b6e2e78b92874f1a0c211812d074d073e354878f0e2e07361b2806315f104b6053868308362d7c7c08ac3014e1a0c2118b7d025a085c1b283fb017a02ec040806305d216240e681a502ba073c74b86da839b145c7f38715047a1e840ef86d903993e06341841b014e2d7c1fd8081014e1a0c2118b7d025a085c03181311ed302cc354878f0e2e)) (q (ReplayFast.packedGroup 6 0x54c0aa8b7d0b9e2d4c5d489d50a42106c52885891f35073e00283a7042202f404080630c9202cc33786a90f1e1b3c0e782c3033209747849008839f00141d382110cde0714040806301660cfc2fa85fd0a8e029c5348a7503662dbc5ad8b7308360a340e78f2a94eb0cfc2fa85fd0a8e191c3248b531e8a2ecc29089e894d3001453481b3201e2d6a534cb930ce22eca108cf7b04220662337c005017a0e9c33785cf1d510e9e0028423074e05547f943a7800a29a40e283a71e2e084c5a943a7874e107453a8ff516cd29d604080631ed129a632480bd016e00140408feb03ba05a45348a75041a3c4a53ac0bd000a19ba534c0bd083a018c05986a90f1e1c5c4ea85c30a2e06cc7f38b6693ab02f4337cf7916a50e9e20e80051eae001e1b280050102018c7cc800682c70014040806316ee2dec10780078d0602ca002c0a70c8e001c0378f43044200141fd81630b8e0e9c5be80bf0b7a21e21d3c40f014e1c74537416394d20fec110833f081603547ff8f4b0d5d035632384d1181d001600280d502a60b341d38f6c81ab0b3406a8005000e08847a1806f014e035c2e38703180e058c337470397b62df47ff8c09017d058e323864902c519be7ba8b8a81af275406b851f0b0a162e3388a6e8b0b2f6c2098bd48a3f035c60c841318050bbe5c1841316fd035e20b842117f1035600382210102192419f80d5055e0b0c12e80d71e96066428f80d31f02085c77c40d781aa001c1108649058609cc0028f43014e020403180d703323e84596841508362e0c602821705dd0aee15d80b28a3f035400382210c920b0c13980051e86029c040806316062bd47ff821716020bbe05982f105772f9435340d7867e17d42ff82ba81ab001400382211e86029c040806301aa171c7d480b30d4e1e8439280d71ed6001c11080d50b8e01bc05386470c923df40b1c28d106e02fa06ac005000e3d0c040806301aa058c7d480b305de2f6c20a8bdc85df1a9c3d08725000a058c0038f43014e02047aa8bed082a106c74d82f11809058e2118417181d0356002800704423d0c053808100c6058c7d480b30d4e1e8439280d501af2dec5ed8b7d1ffe0bc45eb40d58102018c05986a70f421b643628005000e088403780a70c8e19247be828d13d63e9409c86710cde2fcc00780d701aa29e460c8e0f03923c542ce858b0f61058e04086470c92107420b8c0517b629d45e98b8282570a342c24005800e088403780a70102191c324800505de054c0a882cd1eda2bf405f8481010e023441b8bd515962f5c095816285df0bbc00382210c920b0c139825d05920abc0028f430e06147a177c005000e2bec1778fe1180e2f7455e8bd498133d745eb4c079e86029c32384d114dd2eee0318f8494df191c3248bfb170e308471c828d1ee63022177c08100c60014003822115f63ec405986a70f421c947a180a70c8e19245dd8c0714de2dec5be8bd51c720bbc5eb4afb800a001c7a1808100c6191c79e8afb1f5202cc7b584d117b93dae35387a10e4a001c7a1864709a22fb6053808118422e1c5f682f118113cf6002800704423d0c03780a70102018c3238bbb1f5202cc35387a10e4a301c5bd8b7d05e22f5c0468f9c980f001400382211e8601bc05381290c8e192405f88370ce23d4a5ddc00515f7301c0034853879a214a002c2cd00091c0e040806316f2085c05986a90f1e1af479e8afa879710845dd42f185d20ed215dc4230921001600282bb02a63db420f8bd4857700140038f431ed63ea4053808100c6191c32480b30d4e1e8439282bb14de2dec5ea8b7d1c72107c5eb8bdd05df16247fe89eb07660bbc178828f0cd60f2c3d842bb800e3d0c7b58fa90102018c0598005014e191c324900d0ce20aec14686ab8b6a27aa15dcb87083e2dfa002cf6b000e029c040806306ca00140a981511eda2df457e841b17ae0ba47fe87270f1e1c5c7b84005800e3d0c7b58fa9014e020403180b3000a1a9c3d0872505762f745be841b17ae0ba47fe42bb800e3d0c7b58fa90102018c05986ab0ef61c0c354878f0e2e1a9c3d086c5000a088403780a71eaa0a3409c801105763fb27aacf43170e106c354878f0e2e3d0c7aa8b80800b0d947b580070102018c05986a90f1e1c5c0028fa11ee33dc45da40058102018c05986a70f421b14352879f0d260d9405380051efb19c47f14f71844201bc13881a90a2e0d1a7b5c0071e86029c04080630c8e1924211841d08423db47b58bd514e22dfc5fd8bf517a70a3410a858593d602cc2c2858b0cde1a9c3d086c517a604e27b6c15302aa2f727b5c08100c63dac05982d91eda08545da4f6d800e3d0c16c8b789ed70b6420e83650d062ed2096c6a90f1e1c5c35387a10d8a3f9c7f6812d17ad29a61fd83ff1ff2306a28fc5c716f904de3238ed4800f0b340538647026e001c1fd8f4b1e4e29a47be4007800e04dc28f8fc317b9147e09b8a6f16b6029c04080630c8e19240aa851f1e963dec5be80b30d4e1e8436c872514d22f540388e3917ae3d7405f821f16f605847b84f5d8c8e022c7b6887894d32df47c98b5a8a3f001c09b8bdb16b6029c32385fd0bea104c20b8bd50a8e3b545be41378c8e04dc1fd84d10a3d1c763238a688a3f191c28f840f184210342048f891f65147e1fd8f4a826f04dc0038ff9014e191c2fe85f5082a) (ReplayFast.packedGroup 6 0x3c2c2038fcf170d041e2058fc5170a2e1a06bc3fb1fa5004e5bb822b1cf5003e0028107001e004c56482108027003c11880070c920b0c083801304160f2c78f825d01022dac1398b0301a6054477c4013820e001c0078f211706022c73e8ac2801f041c0038005014e02040318647051e04b47a18f8301661a9c3d086c50db21c940e7858b0cde003c5be8bd51c722f5c7ae8589076a0ecc00983c70396077c0f180a51595003e06b8f83051e02043238649051a27ac41b8139001e034406981c903be078c0f08ef50b963ef4338858914de12045fa466f8b16073c003828f0102018c0838005025a3d0c7c180b30d4e1e8439286a50f3e1a7405386470cde2f6c5be82f117ae023474384111eb22b2a337c58b039e001c147808100c6041c002812d1e863e0c05986a90f1e1c5c35387a10db21b1405386470c920a344f588370272004400780d10392077c0f181e10b9616ec1a445cb95de2b643378b4c8b17073c003828f0102018c0838005025a3d0c7c180b30d521e3c35e8b7b0b962e2c0538bbb0b15172e0968f43000e2e0c5bd81cf17160a3c0408063020e00147c180b30d4e1e8439286471c2219c45f641cf800e0a3c0408063020e00140968f431f0602cc35387a10db21b1411781cf0d062f6c20b85cb0a5a06fc5f04683845e001c05380810c8e192414688370272003c06881c903be078c0f08f1f15d22b4c5a1866f80b6027a0e7c22f1e862e0c20b85cb0a5a06fc5c441659dfe2dca096c107039e0594003828f0102018c0968f7b01661aa43c786bd07962dcc579868282cb04b4083833f02ca1b3c2fa85fd0a8e001405386470c9227ac4f485bb1d510596003812d051e02040318f7b01661aa43c78717020e0f2c5b98b4f0cde0592341c67116dd19be05e8b3e879706cc083412d800e04b4147c1531f863db2096c12d000a3d8408380a70102018c323864901661a9c3d086c50db206cc5ad828d106e04e400781c903be078c0f08ac11dce2caa096c107025a3f547f4412d820e001c5614107800e001405386470c922e8c5368107025a2ecc5648b5302c62e6c0958413039a2ddc2c489eb051e06dc0d78b8f050e25cc52982570c3a3bc20e6c2291cf5058e5648b531766194c32385fd0bea193c324833f0a42151c52889e9035e058c0e28589038e2e7c4948e870405058e5bb8229166104b608382af000e00145d185b1082e401a083c005014e02040318b9302a6041c5d9821d01661a9c35487a10f1e1b1436c87250d7a04b45cd812b02c63d0c7dd8b7682c72e4c5d9815302c62d4a096c0051726054c0408063020e2ecc10e80b30d521e3c38b8007039a3d0c09641cd97662e8c53a841502c9041e00280071746105c7f08007000a2e8c20b8b9302a629b4053808100c6191c3248f9916a602cc35386a90f421e3c36286bd039a2e6c0958fd3020e2ddc7a28ed3175107360028b9302a6001c5d18fd5025b2ddc0968369174d001e00280a70c8e18042fa8649000e0fec1ff840307fa306c73c8f671e2204ac0e68e3909022f5c5b383cb1f9d07361ff81cc879709fc58083a7851a098c4c4412b8c8e3aba003c12b074e06642e78006842306cc8044007800e001409583a7159206645af8211010204a40318b53079602cc0aa8eb509022ea21e5c6a70f421c941e58b7704523de21e5c6471c722e7c05380810b120ed41d982e7036e10ac5cb8bad070e28321d3c3a70b9e04ac3378f431f52020403183a70d56054c05986a70f421b643628129079519be1d385cf02563a341d343cb97163d4c34143a7800a04ac00380a70102018c5c98b9b176619bc0a9821d011639f40598b530d521e3c35e816394d2041e24081068257001c324812b04620b0c0b18fe104da0f2a0b1c00502c60e9c788416397361084788412b800e0014053808100c6191c32481630db63d0c7f08f83084610742108f6d14e22fd45fd8bd502562dfa36dc0070db6054c0a88f6d17aa120457e46db800e058c1d380050db629cc5ad46db8102018c0038163041e02cc35387a10db21b1436d828d0d051b6e0038163074e171c1158fe8874f10840e6c1b316c5058e0028b9b08420bac5398b52800f001405386470bfa17d419f800702c62b240cc85470b9e3b545a94163800a001c05381631e8619bc4ea800702c63d0c0538005074d058e002800702c602040318f7b039a02cc0a986db16f90736354878f0e2e073253acb93176629a63388ba8800f058c788800502c63f8400381531f71001e1b280050102018c0038f6101661a9c3d086c50db204b434186cf851a073e0d98b5a825b020403180051ec202cc354878f0e2e1a9c3d086c5038a029c7a28b46800f0014003812d1f3208345ad412d800e058c040806301663fa47ec822b1eca04b2003c00517262ddc7ec800682c7001405381cf1e86058c564866f0d9e27560a986aa8d9f029c00281cf1e86058c56483a78cde3ea4040806301661a9c3d086c50db20e9c341828d0d57173c5be4683814e020409c800f046e0722337c6470c923d143558bb2874f2ddc2e78b8a82c7073c05e86490846058c7b68fa71d81058e21181cf017a0cfc2fa86490bfe3eac20e80050102018c0b18f6101661aa43c7871706ca018c3418af917ad058e20e81cf1e860d940b141cf867e001405386470bfa17d41d38547039e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc78e40d787f602f405d80b70026001403186470c9203240b280d700ea08cc7a18f5b042239fc0a2802f019a036c0d2840f074a38e47858aff010602cc37c86a904ba3b2a207cf431eb6001403a80c9084e0fec79b8063084a14c4207808301661a943cf86930b1616242e68c0a8b1703240318aef184a00ec1be8076881f2e2c2e68b88846700140b280d700ea004c7bd840e81af02f405b80051e6e08cc55e841b01ae16245fa440f81920fec05e80b700c6191c32482111cfe051401780cd03ba03541d28e391e162d8c57f808304c63b3206ac3fb000a3cdc03180d5010602cc354878f0d7a103c2c48b670b162c02207c0631616162c5b940d587f602f405b806301aa2d3c57a808504c602cc75f8f06842303241fd80bd016e001479b80630c8e192458e8b271c723c7458f81db1e9a07640428b0d1576077c059803d079a3b8c04d4165817a02ec05b8013000a3cdc3238649042239fc0a2802f01b607747ad8165034a145c207841b0b7a0d9406483fb017a02dc031800f01aa2b9c041803b0bd9103e009840f0421059632480bd016e191c0a2802f03ba033473f80051e6e103c20d81650b7b055c5858b010797162457a41659eb603241fd80051e6e018c1e583b5010602cc354878f0d7a059403185211616162e1318100879703241fd80bd016e018c0078c0d16ce0354580816101060f2a207ce7f1f3d0f2e13185be876b2e2c2908b4e842303241fd80051e6e018c593821d04223d0c75e8f1d083601d405986a90f1e1c5c7e04211800a2c9c79b8b0f076a3c7420d8210876b00147bb4211800a2c9c0e6c6711649004e0028013026f3a5458c4013844a004c2e3412b8ca2191c3278089010e023455d83f510a62c7a009c261000a17d42ff8423084204ac009810382062c82095c005084601d421083fb017602dc1308163044a018c323864901ae2c7404182151cfe05140598aff019a1aa43c786bd020204dc1318b62802700142118421083a17d42ff8013163e040e73f8490802704ac7a18005084601d41fd80bb016e09840b1822500c6191c32480131cfe051401780cd034a145c7f3800f0e3208543bd8af50d7e040a009c12b1e860014211807507f609840b1822516260854009412b800a108c03a841d07f602dc1308163044a191c32481cd16ce035458f8219010604aa0e6c005084601d41fd80b7044a191c32481cd028a00bc0ee8211042a0bc610c8b4e84230ba4042836504c2058c0318e98839b0014211807507f609840b18225161e08640094163800a032474a8b20826f001403186470c922c7473f814515fe00bc066810104ba1be2095ce7f028a2c040668a76820f3a7434940a7800a191c3248b1916f6022405340d7800a191c3248b1d014e2dfa06ac0050c8e192458f8b81014f3b240a2407582ae056c5828e7f1649004e7ef800f80c602143448fe6800b191c0538005018e03240078013158e2e8c0438e871efe03540cc8ac902c62d4c5cd8413039a2ddc2c48075036e041c50640d58462105c1658b6c80270b34007c0050192031c00780d70102029c00280af01aa003c09b8b7d019204ac110806f0e06161406380c100263ffc5eb82f10e4e1e3c38b82e900c63f3209bc0d5051a029c00280c70182032400780130256192432388372006104c20a863a825703540538005018e0304064800f002604ac5658b7d16b63a1c5eb8589025a03540078b7d014e001406380c10192004c5658e8717ae16243238075036e28341c58be0825b2d6c5be86470bfa17d42a38bd50a422942095c0d5038a029c00280c70182032400780130c8e04ac19f812d0ce23844537412d82560354146800f16e6029c00280c70182032400780130c8e192403a81b713a20e2c612412b8c92191c05380d5051a003c2fe85f50a8e27a40078647014e19244f585bb16e618042fa819b17a2262408d827e81ab001406380c9001e035406bcffb14e9035600280c10192003c7fb8fcb01aa3d0c7db40d5800a03047c780c91fee003c7eb80a701aa035c7c88fb281af191c2fe85f5067e14842a388771dd503560538005018e0304064800f002617f42fa84130a8e04dc7d940138c8e19245d18bdb18323f94146867113d6303c2c48c0508360352007c005018e029c3238649001e105c7a58013158e2e4c043828d106a02fc1178b5301ae2e6c00280c7014e191c3248075036e2744083c38b1759035e00784171e960cfc00280c701923fec31d400f800a032406080c7014e191c3248ba317b62b4c7f28225051a021c41a80bf000f108c210863a800b0014007800701ae0664564810703663bf206bc007001e0fec7884007801e029c323864901ae001c207812d02560a344f585bd1c223082095c00f000e103c38e8bdc800f003c003822f1dd9001e00386471c2208447f8812a8423003c09581b31df5073e0f18900800f035c00783fb000e029c32386010bea19245ed8fe1051a2dac0e78bf91c7230142038bc71dd2098c13f8988839f003c1fd8fe1000e10142058c051ebe303a095c00f07f63f8400280071746003c32381cf0256101c7088ba8839f003c0038005080a102c5cf8f5f1751035e00780050c8e035c2078107025a073c20684091c22191c74041cf9716022c73e8e8c825b003c20780070e3a303a083ceb11765035e00780d7020e) (ReplayFast.packedGroup 6 0x29e09280918ca6193417040139f32054c040800515162aa45468a9100ce032c1fe828d02c202cc35387a10db207240ef81e303c229f454380871dcd001e003809116322c9c0098abd0399004e009808b0c92087c0ee8025012202fc0038b27161e2c7c58c8f4d0ca218042fe85f50c9e151c58e8521014e09fc5788263025a0fd433884151649029e04880051506047458b4091800e1924009808b043e0774012800501222a645be80bf014e0cfc09885850b9a2f82053c013038a02447e581db166e010c5ad8067000e3c9c5be8bd701021924045821f03ba05745ea82e90a42029c57e80d3002a19fc3d087151da1029e00281191531024604080070c92004c045821f03ba00940ec81df1e9a076c0a980a7021203540484131804a0074095c38f00f5024600280911549042620980be81ab004c0458649043e077401280a7003a02fc1a6807a8123001455b84091516019c04840a782a602040038f7b0c92004c045821f03ba00947a686010bea1abc053827f0256040c06a8b671602301456780c514c9035632786511e9a0fd404581db043e19240ec81df03ba00940408153021217d42fe85471dae05740e280d5026205140928b58828b098c5818ab9056a276a098cf4d038a04b40a28f8f02622daa096c647025a26e20a2c52117f22b34098c3cd0b76269a096c9c90752269206ac081161630647eb8f631806034c06a412b8102054c2fa85ff014e1242084c6af1dae0014552809102060402053c0070d5e3b5c32480130116087c0ee802503b2077c7a681db0c76040c08c80a68207105405f4101800a2adc06bc671155d001e0098007043e171a06ac2e900860f34062809b002a3ebc35040a7800a2a94048c00515162aa45438a7d0432010c1e680c500eb3d2404d40138bfa17d4324801300ea3e8c0a981511eda2f5c5ad8b7b16fa2bf424085890a8e2f540968521026227e203ac09116323dbc03a40919ede3db2009cebd000a029c06a8fa301ae040c0098a99024a2ed2009c6010bea09fc0098649051a02445b38b01181a019c0b080d304c604044c74091851a18042fa827f0026191c3248091025604244f5819d0b12098c5b941098122191c268810882570cfc20f810914de19c416c8bd0821312947da826316dd024614686470c9220244058989131e0eac0ce8589075a034c5b9816114ca042435f877b0d0a1b7400a81c9006e02440ef809f15b1040e0538e6681af03547d186010bea029c13f8b7b17022d3c57a8b8b04c6035c55e8f8a81af2e2c53586470bfa17d43248b7f0a8e0ed44c689b913920a2c253866d0b0e15f43d840d58c0217d4053827f000a1944327822504c2040c0a08b19163e2a0c5878af1164201ac13180d5084202fc04380d70255040e053810301aa01c419f8421157a098411286010bea09fc32886470c9e02fc04383f5028a2f5c7d68bdb10a62b2a0a2c6470c920a344058837107e20bc7da83a904c62d9a09bc6010bea09fc00286470c922a2c5408a991c2a0e9a081c261044a18042fa827f000a1944323864f151a2dec5c08b4f15ea01ac13180d5084202fc0438827102e035e1fa83a9102503562fa85ff1ede1242053c0a701aa3e8c08c80050c8e17f42fa864915162a645528ab7051a16244f58e150902151c7c68aa081ab001c7a540a7800a04645464013802608541098b5a80270bc45bd4005800a029c00980d504662b2206ac2cd0009029e00280130c9208b416182731e863a5406b85c70bea17fc21180d480273a540b1900b000b001409b8013000a191c05382111e86040c11981451d3e01d20a2c6471c72023400285f50c9217fc0a28165163905163238e39011a17d432485ff04ca0514002806304bd099600280631cfe097e58a8ebd164e031c20680b30d521e3c38b825f15b63a5a12fc005164e2c542088ec2846710747f042118026029c3238e39011a17d432485ff02c6059673f8145828a00c41e2841b0921029e05381651e863a5406b419d87962c2a053c0a71fc205960098e9502c7001459141039ec23e0c5bb40a78026108c0538e7f0bea17fc06ac4210921029e002842300ea105c0b1842107f6018c58a8b1f16422c7410780851ed1004e0028f3700c6191c324801301aa2c647998b7d011205145728031014e020c10b858917ae38e41e28bd507f6104420d816317b62f741b281590bd9029e06a80a7043e2dea06ac01301aa040c7a18e9501ae0234801410381aa00143238649020608440468e39078a2c7401881448203040435f877b0da216cc0ce410380263dec06a800500c6191c3248103074a02341e083c5078e00cc01882e305ea39ac58d8b27161e382401f835f081a0d2438987150e361e7c3d087550e1219fc369830f061a3cc40028f370b32138453380631d7a2c4c0b08f09002a06dc0d7826504be11147444103867e004c2fa85ff02ca39fc24640d7800a3e8a06ac0d701aa02f40098f431d2a001479b8b21164e3ffc78e40d5800a035c1198075017a02dc0098f370c8e19247bd81030a3e103c73f8145005e03340ee82ef0b12035471c8fff17f1035606a816308262fd2207cb2108262c72119c0bd016e001479b86470c92105474d841b164230140a28589005e07745c141038bea0cfc06b80bd000a17fc1088fff020508460098e9502cb001479b8b27161e)) (q (ReplayFast.packedGroup 6 0x122a528c3251c7d2836276803493f3132c25649eb8c3a3952096c4c50c2e04b24f4c4ed09d600d24edc44d0975275622984bc93a30aac33449c981e2053a4dcc6a50bd126963d182431dee0a524c7c6e90c6d26361218294931305a40eb49298f2a1dda481c6e91ca924063ca8e5491ff08a414d82c290ef021c05f48538036063a41bc6650cce0fba41ac4c5097d16fe292869d0b7d202602c80a08f67016c0ca47b18d3e1c523d7c61703291eb601f835f06861eae08380768f53013405047a7899e114c25d47a581c204f23d0c5af07ed1e7e0298e188f2f036c09e478f818a01141e9809a85ff13cc30442fd85fe0bf430442d785be0b5c334478d88260d5a3c4c44b081d1e1671d81948ef70e1c1ab477985a619a23b9cf3f01311dc603680be8edf085c76e476b898e19a23b3c22302051d9622586f68ebf0b941a0475d846238923abc24305211d561e980988e9b131c239474582da06523a1cf01002b14bc00a4741882610d239dc3eb01411cde77b87a28e630bcc19a472f80660cda395c46101e91c9611885c88e271c4c358472382da065a390c42105e60d5a38fc2e50685034e0a880d31e01080621080be83fb080433281fc8e3b167c2f6471b85e60e1c19c44ff9c5e13fa38bc50906710be6179833885ef0be417b86088da7055436947138d723c02388c2670de21b9a385ce6d0ce51c1e1c7801288931aa431d427d8c6609fa13ac2750bf609f203ac07f00e9111e2238448801f1014007452985f614a2382c0c917d51c0e03f8f4086cf15241b3412b80e204aa380c07f1fdd1be61bd8c768deb191c715407780c601da27fc60f09fd026e03f809a8397020c0e54135810204d209cc08102710d160348344868701a41a1409780fe025a1d8c08507610d060348340869301a41a4434780d20d1a082c06502090ebe04283ae876702141d9409980fe0262377c42d1be10966309825884b7184c12d44698c2211a2233c61108cd1196308846484af184c12b46398c1a18e231ec60d0c79118e308846289f7183c27d44fd8c1e13f2372c6151c4d1b8e3cb876e8dc31e5c37a46dd8f2e1d922f6c7a70bd91b6e3d3872a8db31e9c37046c98f4e1b222c5c78f0b151b5e3c787408d6b1e3c35a46d38f3e3e1a368c79f0e451b3e38387008d9b1c1c37746c58e0e1b92361c7070dad1afe38386cc8d7b1d7c3ae46af8ebe1d32355c75f0e751aa63af87308d4f1d7c39046a58f0a1de234ec7850ee11a263c2872e8d0b1e1438f46838f0a1d9a2dec7b30b791a063d987728cff1ecc3b5466f8e0a1d5a336c7050e89192e38287368c8b1c1438846438ef61d0a2c3c7a10b0d19063d0870a8c7f1ebc325463b8f5a192a2f6c7a50c9517a63d5864a8b971ea432545bf8f1a17a22dec7890bd1005634280148b171a0400a45878cfe00522c2c0d300ca3ab228fc06f0df114563098f288a27022c72445118c2a3882287c6150c890ef604683bc8147021c051450d8c2e143a0d1c06f03450efe04683be878702341e141ab80de06aa0d3c06f034d069603781a4835301bc0d441dd811607720ebc08b03ad0a8632482a08983185431f44738c3211ca25ec647097912fe32384be8977191c25d435780e20d5a050c0870141027e043809e814b021c05244a78c2e143223cc6170a2911de30b851088eb185c28944718c3211e2212c61908e9103e30c84708797186423b43c58c2a190a1e0c6150c810a9e32482a685471924151429f8c920a7a1dac0891bf504fe044813e827b022409e43ad8c8e1302059c3a50165024604580908757001478143a780de37ca178c005156d0bbe0028aae85d70014554428b800a2a92132c0051541097e0028a9c843300145484211800a2a320edc005151507660028a868393001453e419d800a2a0a0b2c005153105160028ab2825b16ac33441018f0a1b8a06bc5af03fd035606a81408167001c1118649058618042fa80b31cc903563238be30b6e2942059c2c9000d029e3cf86c28123192479840079d2a001a03dc0051529001e06a8007176a0244003c00700f6029a003c165051a01ec06b80070ca619341708101003a02ca06bc0051522191c55b814501ad02ce7a180b3010e194c327810102ce3aca080c101045e01bc2fa85ff034609c478d40b3800a2a4455286530ca2191c3278649040629f409681e31c22240c48083f5016501ee003806f1e86067430085f50ca6072432781cf040a013408c812504f208840d4807b010e400c1a78e66839f088411e41c9824a07220e6c0330675072603786010bea39cc08c8278833b001416c8a9482cb001c0028f43151a04945bc416382ce06520aec167032504de1a8848c820310841754007800e035658b8005024a2a0a003c007176a024600281251531004e035805100f5001e00980070c8e0354708809102023b3c00380130c8e03547088136828b3844098410182022e3a048c09117a104de0488101024a04c60028ec68213107c2a340d7800a035a080c005024a2a4206ac64d000e194c1708013024a0402048c0051d09004e00380130212029c324822b011607740b480051e0a2a2a009c00500262a940928bbc8027001c00980d5014e191c7088007026e046c048412d800a191c3248e15039e29f2084c005014e2a4206ac091000a3bba009c007014e004a059c3a911fd) (ReplayFast.packedGroup 6 0x5cc35787c916d61f5c3df8b7b04921f8c31080b7011a021c2b1859516f21f741fb83f50afa1f7c24a87d48afb0c8421d45638c4218342f68b770f2603a472a8639092a15f42b187df14ee1f925bdc2490c422dec3ef84c70fba2de45ad4b7b8f7e1f5424a87e28fab1f5407882590d9a1e7472a4b798b361fa25bbc60d0b96392c12c87d496e7165c5b7c61d16b52dae16c82ad1077021c045820303fa16b45a747c9850e05cc40586210f921e4c59847c98d5e1f641438173055a021c045876316d605ec3e482d904051f262ca85ad107e1f2441d4b6b810e022c16c81fc8fdf090412c46af850e05cc35787ef101504de317813696c7167441f47ef8c421fbc0c0824116c6095a42ec09510b91abe357802b03be00640c78b6f05b22daa5b7c0b50056068c0ef808b024a2dbc62281b9047a356a5b7c08b05b22dca357c0b503be08f435746fd8dfa0a4a5b3c6210c3e2082357c1df010e006401582cb0d5e0a345b7818f16cd1abe0ef801900561aba5b9c1af035a31525b7c1e503c232825b6c6eb0a292dae04582371a7d1abe5b5818f0d5d2dae043808903ca07846454b679926078c6a24b638d9a1e745984b5f8c422d6e3068b5a8dfb1bf43ca8b3096b71ba4598c5670c7121e643c87ce8f87157c27e46cf88821192343c08d0112130c343417384d2210c41581730fa604bc43d87c3098621cc4038249011a022407882590dce37f422983ad056a1b3a3e1c84304d205cc3e9812f0f852c4623282590e7b1b3439e46af810e022c0448c891a22078c6894687889a12fa0b9c6af0d0e05cc40346af8d0e20ac05a802b01122c440d186af0302201a588c1df105b00643e5c02b031d1a1e4158249016a00ac3f582ad0d0e068c40386130f9605ec12b86cd10591f2e043808b011208142d6888f030e1abe687826319e11a1e15680870116201c343817b030e08142d6888e84d302d413486af05861f2a416c89f0b2e18fa3e5c11b164a1f4c08987ca8f872cfc43d46cf8992396a357c2690f861b3c33d86ae8d9f1f0c13486ce8fb717a434685d2852b022c044829516221cda3e3c7af04091bfe35286fe8f071e0c2f446cf9ca21abe15a882a8aff17a434184fa8afb1f8c24c87da895b1a942c742698f8e022c3e182690c1a02dc05a808d0112171c4168b3116b62d7c5b1857d1a3615fc31d86af0ce212b22bec57d0b1218ec31f86af0d9e0a542f3867109552d8e044811b1a492d7e15a88269663022c04680b7016a171c0438089098a2cc421c8d2b191e34746988d2d0b120f3442e482d8f861f1c1348865025e044c5ad8b3110592d6e15a88169663130c15a8b3096a713a43044b4f80322d36015819490cb0ad43e0468f9372163a134c7c301fe21943e086210492159c134868f0c71219605a82c310c92c8e2cb85a110b921e6097887896431f542ce880090cb044c08d87cb810e022459147c989c2156c27e47c7967e1f0c05a81130f8e1f241618b3f102e29c415a87ca905b021c045828d193a051c66547cb810e1f2c4328cdf028e32c23e5c08910ca349a345c68b0f6d1f1e0898a710f8603fc043808902361f1c3e58b3116411f2e07f8a7102362d343e3c7c10f961f1c24a8b4f055e20b25a7c62104922d3a5a6c0ff056a2d32417c6cd105d2d3e1348e550d1f1a3c3ce4b4d8c42092409782930d161bf25a3c59d104d2d0e1218e2c967f0234044887588a612fa380c03900ee3cfc380486590ca125443a4b3790de12544414b31902a125440d482d811602246918d89051a367a3e1c82d0f850f0631583c0965b02d411e4b2b8d1a17a24c7c60d131d20b608d8b251086202c31080870112044c41c882d16412c9631588338cf60f02417c79d0c7120b63068499092a20b44198a7906420c94417883b0ac616943794b239a3e32940a38cd096433364691814719592c6e113816f03492c661108b02962b01640514b0d8c2639842f681e904b52c2e2ce81c70f463bdc1484b0582ea05dc30446ad8106082c3564b0382ce06923bdc2f30ef52c0626289d495ff188c33a4afd9b520dc46dc4afb843e08f255ec59f15792be622084aa95e301b45784af58baa2bce34687988f571eac1a04af180e21222577c4a5075d1cae024872a95d3022c11480be95cf08b40d14ae588c2126a359c37508c201dc35980f495b701947474ad980be00d2569c4ef0c621822567c4750b5616b40514acd817a069400e8e1a955310645544acb8b1e1eee15781c5053d1d2e35787bb0e961a942da858d0bbb17743394ac7857a092c14f4ac38ace157c4c04ac18b6e15542ea4abd89be13f255dc5250cfe1d8255cc5b50ce92ade2b986e49567167c3d14aaf881e180c2534a99889a103a54ac6110bd1225e33d8a949123224444b867b15312aa617d8356867b184c2f443338666007c19e4aa58cf619a2550c5e90d1a176254ec05907ca0bd419a4a999122394444b4a95850e0f02548c4c3089a11ca546c60d0bd92a2e39c876309f6178c2314a6b8b2e29aa543c44d07952a0e19583ca8b2316743d186810b212a06319827894fb0c9453cc44b084929de192847094eb159c79a4a738bd21a942c94a71889611ca537c32b08e929b637e8e4b1e5d29a6319810f04f12246534860d010a020c3d18681112229ae2da859094d3165c4484a678eb21352532c633021e))) (q (q (ReplayFast.packedGroup 6 0x22141ac80bb00e201ac2b08b0d10ce125c63a8dcd06e22e025c2c3590af52c362b0807100d62c3463a8c6b06e62a2a586c56106b202ec0388b0d1b9a0dc46ec843516ff131c3c44b0d86fe2a2a2b0c545110622145c28ba316fe15842138883110a01c4035802510ce125c5cf8b0c96ff2e1405d835908762dfa2b0c32b10fa15845454ba78bc20962545c5451106221454587f70c663cd440c87931cc21fba5bfc07100de01ac0128d7716fe31ca5d1c3590176009c00b8435066a2c3454586330c5e224a5cfcc7516ff2e6c5bf81af173d2c36038806f1af22c346bb4b9f9aa60dec6a84b9b97360dec1be8ddc973737641bf8dda970b2e14038806b18562db4672837b19cd2e5e3c9873908d12e165c2836b06d233bc5c2835910360d7c1b28ce3172e209c6614b9780de06bc6644b8580d60d6440d8b84972716f43c84b85985e0d84616400b8e323b642978edd00163c022a2c545085e0d6405d807100d62e1421d8c72971f10ec63d4b8b89c2166427e4b858a8a0d6405d843b17092e26274850c90e7180c2fb848c8f3721cc62846a78d4e1e6a5c2c42f110602ec05c806f00d6313463d8499170a225429085c918fd2df62bd857909d211d243dc4b909a1151643d836906be2df42a2842f06b202ec0378025087635f46e78b7f170f06bc6aa4b7f8a121eca43dc883170e2dfc24c8493112a21c454588030c3618cc41487ef10f61b9a5bfc42f06b22dfa5c3c42f06b2220c5bf8b858932124c4388b838c5e2a2a5bfc0bb00e22e025bec42f06b202ec0388b7d16fe0dfc5c0c43b1bb12dfe1ac80bb00e210ec6ed4b7d86d20dac217835901762de621d8de68a8b10bc1ac80bb16f215141b5843b19d915162178359017601c45be45418a8a17dc2a04b79885e0d6405d807116f22df621d8ce496f7131c5384b79885e0d641af881b19c62de4441857a96f301bc6648509035e330a5bbce430c792db61ac881a8e2f009c00b8716904f14244134a838896131c5414b6b8c3a19ca5b1c2e9075d2d1e0a88e90966f1e4c7308256964300fc03b830f0c821a523d8c6931d3a0d02316c7b101310f16316828307891eb617287ac962301c4037806b189634dc0dc8d60961b01c4037806b06c20dec6254ac780e201b42464a77817601c40368a76951701c4036844b091929de246845309a1299e320830c912720640cd887e91072bc405d807100da13443158453091921ee6fe88798b6e19ca439c1ad18b5219639e8f2e90bb06cc0d78d42909b16b423c483389d2150a413c017004a065237ec6fd14cd206e05d843a8f8f19843e348178d321c641b28f0e902b18cc17e48138496203e15582a090170b941ae83408ffb10841ab47ed85ea0ef225bc4b71cd11fa60b881a28f4f13141db87a68fcb17a4352858c8fc70aa456344fb8f261d8c27d46c78d8e05323f0c61f0c6d1f7e22587dd8c6618223ecc4e109f51dd6319848a8e97177c2f08b108bc7165c265874b0bc6177c3ba858c8463066411885c28e97132c2cb874b09511bf62cf84930aba0c2454546ef89d21bf2344c5a9012a17a434483d88953132c254444988921bba3e7c5b309c616323c1c319065200d22e2c6130f050fd63098b6c856331246b3835f1ad1050e0b98143106618ac0a1c3f5016a0ac403e82ad02e602dc043808b0f9e15d42d685c50406081411a817b02851f5e6ae8d6b0b1235d20a1c0b50056068c0a188991056227c0cd87d58b6635d20a1cb670c721e4c3cc8e61028614543f68def0ff91f3e1fa8173016e02d4046808b0f9e362c6db85c5112616246e147cf87ea02d40b980b70b8a02d401581a30f9e370c2d988268f9f066c6b947c98aaa22621fac56707ea1f062a4855511321efe33d86e487eb0ac40b980b7016a0fd431482c30ace20ac15a889f0b8e16d46d146e989d216fe1a8854287eb159c0b98549078a0ac403e82ad010e022c41582490abe223c2d6889f040a201c2cb817b0c260a52158c80b107e165c1588b5f10850a562e58e4b04ad01f603e82b11086202c3108b310c1a1f645b186e880fb0fd4124807d056216fc44f87eb0b3a071c343887b052a04bc3e945bf80fa0ac43f583f510e616fc44f46fd8ade129a2dfc61104920aca2c1c19b0b7d160621585d28ac700ac0d143f580fa20ac158c173164901f603e881b07ea0ac4124860d05670ad458542b180fa220a049cdfd0ce901f61fa807d0f82183412487cf10ca2c2a03ec3f50c1a022c044856300fa2d1c40a863f0d0e1afc40b812f0896024c68e81c7104d024e24c880f0dee204c04a814c80fb09a40b983f50c421834046808700fa022c04485a30c7617b435e87931caa12642c08249038e2c2c68c8cf91936361c15982b101263a441fe840709b116060438089166e2134343844b10f21bdc42e8c8c8ac70fd40b984950ac61aac22e8087005200642c080f101fa11942ef8e55190a2c343c94581892a18342c185810116209c0e385671b15160e30685490b062d1c357c5ed0f2618f22c1c60d0b0337d43c98b210bd9158e306879b0c7637d45a343f582e61f5c1fa87df049218843f1860d011a022c24a8e550f2617b45bc87dd0ac61e2c3f485810b06361a2b1c08d011210fc22088350fc10fd60b980b500561a1c3f081a30f7e1f5c124862104d202240978cf31a2e098c37e4173850e) (ReplayFast.packedGroup 6 0x1aac2f3846699c7166c2cc8a2e99bf05ec12b4cd988b604ec25e4cd18a9a18e227dc5a509f5332e309890299930bec20c83be998713842cc8e2f09f92cde1208b369963027410147e589c216643f24cad89d23296317860893a319244e84ca19cc618f264ec59f09f5240630e8900954b0ab45524c9b8eee1b743ec4c938c1a183c4c0484f804e213a647cb7d08f1323621785690ba5322e22a8034990b18bc2434c7f8c5e151a143c4e30c3e0a1a5a1c6131685319e20e822b18cd31de0bb81690a19319e0ee80331ced318e2a8887917ab2f543db4c6188ae00d262fc495092e284a3f0c5510fc1306e35282af1835316e2b2863698b30c8c3774c5581c204fa626ce5508cb1e4c730873908c92e9e2f685cb0f26392c5d3863898971fbc4e647798ada1de2622ce830efe174a43cc62310f130e627087868deb1bd42ea81ad0a4930d63158486986718a429e4c318b6e291a254c441095130be01a82530df3115c304436786ce1be2615c11108ae039a613ca5b0996294a57ecafd18c5309600f8194804b009405c81dc954b18545524c21864611d260dc7b90ce930661978c0f831a11d2606c60d0c2225aa605c5b715fd30262f687931e69301e14082748fe3009c3f84c05892612544604c038926125450d4bfb8926125451049b994d6165c4dc4bf98d96096a494c92914d529ce3078a7297eb05bc11381dc97e7036c07e4bed82d206525f5cf250ce929ce2cc8a7288cb11942f3825894e713845394bd18c3a240a3d2c59f14c112463d28490973f124c24a8956964f167c2cb897e963f01245e847178a961c5a27dc54d09f51f1e32e87c68a47188c29148178192205a58ec45314c9003e064800e8f0f167c3c34b1380862e7a2f1c5b50bc51f7e30c87de8eab03143aa4b0f844602fa381c0390e05219e1fe8866957b165c3e746f58a962af2002c0050de922460408647010a2c7c71c8b1d01062c4c7a18b0f1fb22c9c2fe85f511212f8e0268e1a8e77015439d4be1817a0efa4c6c081010626325eec423045602fa448c5210a8e22425edc167034507b670081ec97af02140418a6a8f87092c13b4787830e1f0a354c6a90f0d2f563ca8f3497a708840d44bd188c203da3d5c02f00360652001d001000600343d54bc782ce069a5dec6050a852eee2ec8af30c792ed6303827a97671a4c03b434585ca0d125cdc42309a12e4e02d80fc945b165c2d0859f14592e1e2d18920970315742a9856514bd28762db85b514390dae31884e90a790d9e1b583668df30dac63e86f919010dae1b58b9a96f315a42b38a1a943f152c2ae855b143d285e50d8551142d12de07284b696db05a40c94b11889a12f2586c0c5080601d255dc60905ee2a2e2788034910718746ff867290f712544c7486785ce0f241d7483185860aa471b47fd8a561ff2289c16f0a25206e20d887a8b8718bc29e45c18b8202f42e146e18b6e19d43db86e10dc6099c2f285248e2f137c55e85b71575151611081a489f7187c26f84fb0c710a1e5c98638804f01b41ac8545050e1c5c013836906ca206c684402780da01ac0748c3506ba009c6184827817602e42e3443f887e118a3dec4b9027d1ab679c86df0d591c5e1ac80bb087615143de828706ca0d7c1b480e906b22de46e787170fef01b40388489017620c238bc06f1afa1c5c5c347bd850e1514074806b0f7a0d841ae882718da009e1ac80bb00e201b4013801709121fdc19a883195221342413c5450f7a03a41ac80bb086a1fde5bd888310ce124c24b88848f7b01ac2a287f7019e0a1c5b68c7b07fe01bc0358c4f00c20b641658c5918ce0834065826302ae3b3414087bc8fef2db43fb47c5819e3c021f5c1591e010a1e143807107d60d6440d8b8087d70a1c03882d90f8a0fac6c9837f1b2a01c40378d61035e209c6a343eb8f8a0a1c038806f07d620c41bf81b31af5218e1ed8e0f15220cd21f5c2d9104e0faa3e2c28700e22db43e2483180e201bc0d98d788f8b1f141bd83751b951f166e683711bb11c4e34f809687d72c340388a8b16210a1e038806b0a8a317c63a83eb0926125c143888487d701ac03880e900462ed41f5813f18710fae035807101d22ed43898c27153e099400b80a1013e1f141f585af16f6218c097883105562eca1f5c07100d60fac1f68c7306da31aa3e2cb7b0f892ece16e86688e2701ac038806d1866033c5dd8c3902a21c4c5d94bbb804604fa5daca911106219e433849910e12ece020814701e92eb630183ca9753131c2384ba395e6174a5cfc1e701351de627484a68cdf133433786c085b70b6c3bc45238b6e148a353c6a707012e5e366825a8a8b15142648af0971f18e45c1ce6304b11fde03887f717032e041b483651b712e066d7837b1b592de6038806b06d60d9c5bc836118f90dae1b4836a96f301c4035836719010dae1b2836b1bcd2c3611a81b316212a2e0d78d468fef01c40358c5f18c60d84630456180e201b473340b381660a2a2abc1870fed15162b08545110622145c1887f0aae2a2a2b0c5610a8a220c4428359017601ac4338497161a2de4637835b171d2de62a28883110a219c24b806b161a0d64038830310360d9c5cb863c961b1514441888510ce125c2b0835901760d941b58b0d16f202ec037871708762e1c6be4b0d86be0d941ac80bb0876373a2b0c5451106)) (q (ReplayFast.packedGroup 6 0x186702887f0c3e2cc43c88dfd0f321a3434e87931d06159c037806d10f216dc605815b055e3d9403082b5180e2062440cbad08e9018603088810b6e187c2cb8abd09c6163c6c58af5080e14940b08f629ecb159c11b85a315e93816038806f1c0a31fa7b1c0cb0415381630e8027108e01bc03885410ade21f42cf856700d6137470288810b6a2bd40dc81ad18a53d861928a989e630c9437747178c461c5a40bc3ff102d3ace2cc8eb2983316bc60c47d98b321f62537c5ab14dd2c4e0618b12992716b479843f38c26324a005c06500150fc61f9866307e13d7e1b8803f00ed2d1e0408b469ebb183c2f64f5b847602fa7acc0f11e5d3d5e02e83348d971b2c7974f55844a02fa62fcc5f1412126451f4f538b2e168451a4f4d840e081411d81dc9e97132c72d4f4983e60b2415143f7810e02341fb4f4582223d062468f0b09153bd67788ef49e7f042c13d4a818c0e2a0279ec4eb063e129a79cc4790a1a13ac19a4f37859a001a799c6050bee09e229bc5370c112656318854292cb26544b24f3189da062c2864c7798ee0772795c10d01cd3a263198e8883d7071c0f54bcb9796086237cc62f0df13ca6044808b1c6d278604689e09e4b191c7924f2784322f2c0034f259de21f7622987dc9e3b017c2534755808a1d5274dc60502d63a6a429c02f10a5278617a8034939f273c4e9849713c1273e24a89ce9e370f0c27582f508e93c5e11481dc9df73bec4784f158b12072a710ce97000d26567108499132930363098c0c94ef29dc5784f13821e39945408f0f845a0692785c41f06ad3c261dc83ee9e0f39cc25f4995932a265c24a899a9e0b18c477886089e0700ec03b4c578b5207c242ecc57187e217469a4eff830207024e7c499139d3bf60c085149df725340e389869deb18cc37c4909921612544844ef1849a3bc2776c90f1262124c49142878c1a0a1a62bceed18ad3bc61278034886b105421a4eef845e0692776c1b9035a3122775cc651b2206cc6b94ee98f063b9e3198457049e1822732c6331cc93b8e0878274934b184c4d2496592ca26ca62bcd5f10ba315a001c06900053b3e7678d5f036e315a180c45506013b562158ed38b422a82768c10f09193b3e0da81bf18912f565ea8b6a9d9b16845e84ecb857e02fa764c5b51c8d3b1e3078d229cff39fc3d1469189921a42489c76512253b0e3178609151713bc5454d9f855e367a2f3ce5312f912ae2f384aa8e47017c3914ec18b6a163a75fc5a70b3224e264dc6050b851ab664d8eb28417082c35644678e7a119a75ec6130529024e049877c9a87092c6a187c28dfb124c37e4eb58ae21b922eec5dd0b1d177e2ef84aa9a330abc68c49338b2e24ca759c4e10b1d1bf621786fc895b17a427084ac9d63138c31385b31d5f066c2924433886602fa100c07104010f5e1d483d69d5b10b45504cc38c1e330a411c82309153aa621583d69d3f08bc3f44e9b894e017c0c74e9988aa0d2c1804bd18c1a2f42748c5730f7d2b5620d8ad49d1f08dc2ea4e8d86062df2744c4550c113a162088ad49d0316d457a4acb9d0637f45654e7f9c9a12aa73ec783094d39ee289826d053d39e62da86250ce519e62f687b50cf139ce20d83be9cd7362c57987e09c8713a472145bf8c5e16fa733c5c3045e068a731c351074139561208dbe9ca313a423b4e49850229a2721c3510b8539061e685d6852b090414a4e0b9c863952488c9110b52166c4904911944616744884df59c162be2473c8e71bea23ba6d1c2811b4509f6087827c9b471f8c28982bd1b4538be2da85d29c5b0074019833496a7185c5a949038c7e1b3412b85e1120538ae715859b0b3a2452715ca290b5224ba713c579094d38962d1898e852b060414a4b878b2e2e1a5cfc23703d525964e18493133525464a8895712fa124c4b5495192ca2e7c24c895092cb254c24b89649c4326b424b89969c3337bc14f4e15885a10bc4a74e0989c616cc2c74e018aca154c4c24dff885a174a6fdc56512a91abe30686ae9beb16a44af4df385420a8c0458dee9be3022404582a29bdf094412980349b7f184c7164db985ea0efa6dbc6170c92094427686089b5f0ea42f14ba3974618f2565c4e30b762b2c57f4dad9b5a166c2ce89189b5b24e42d48a349a33071468c49178b2e245a6d4c5a311f5368e31987c29b3f12ac09482a09b2717046df4af595ea3cd26c5c5b70aa2174a62cc5ab18b1362624c85650d5d361e0c08cf2999718846654d7b8c9200d41288aba9aef06242804d618656103a6adc2f50785245e2d085a3122d35562258c349267168c2cf89329aa70cac5bf4d518482096407484248cef132c33b4d4781d229c2698c6491a612a662618a989a8b18c427886089a87144c14f41d79c6e0a8411481d69a7f18344814d379c823952698c24b0fbd34b630685cb1c961fbc07484729a57130c226805f00b60f2a693c59d0bd9349630985ec9a4738bc3ec4d1b8d9a346a68fc61d10f534762dd86230ce5346e2f082569a3304a4151451f803a147a689c67f0f21283623c850d065e28325a9c63316a52cde59b8df49a231eec33a4d0f8c5e34261a8848699a3187c6684cf980ae028a679c24104ad2e5e5cb863e91cf16742cd88e699e30aa412582bd054133be24a80f11899339e02b80a099cb1254626c74b18991aae31d86eb04b2) (ReplayFast.packedGroup 6 0x303e1558c0f03a63862607c035027637ca5efc5ad0662303a5e2c0a104092efe276818b14dd091e2cb8d3e81d7091c0758258940b185c30c8b950e362e623e3cab10f8e304a185c30b12d51f1e1b28bfc86170c2c4b045778be61984015808b0032021c79487c700f909a66b080e90bd617c41348577140a049c5e4838f0919281616c8a04970b0d342464a05940a15dc13486170bd618542f88ef509192c1e06480c7174128160928a0504d235845588b07175600ec0638bbe8aef35842bb81251ebe2ac401d8d6104d215dc5028b07170a304c0648bbf80ee1a4c35c8e2105962f7a5c2c5eb0be2122c246841f087528161348d610bd617c41ac848d0916107c2bb8125170a2ac41bd843b18251fc606781048aef185c30a857b179109a66b0811b17922e1408d8119152600ec6b08bc904d22efc06480770d261a6474e86430fe20c0c230849b09a62f142bb88e989020e6a2bbc6170c2a15dc2408517068a2ee23f8c11b02322a4c01d8269177e032403b86931d3a35846dc42699ac2046c5e4826908c228141c88bb684d3046c08c8a930c2e186408782690fe23dbc0c88b331dfe23a44b34f6f8cc2195411d82e1171a08b40d98b56970b185c30a8b849b732f2430b86151b7215ea7b6c3ff068d36e66dc8bb907fe0d1c28b8574905f18844178cf296b7167c5ad4f6b92ee060c476492d830e06044964f6981fe13243454f678bca095a77fc1810c2e186477f4f638c2e18542ba4c05871615ea502c6150c3225440788c0511ae125c5024f5f8c2e18542bd4f559d3a1cfa77fc187123d23a60c188e89deb0d442ba4107820e13ea502ca0501e222f2768ce9d0e113abe1f2833a9cdf0fa4404462d818a13ec1e6862c9c43055c3e24e0589be15fa6dccbc9070e2eda691c0c91ebd300e2cc8d22958f235c0788a408fe32b1c2f585f10fe202fa51eca451806295a508c4971479281e5088c03140d28f624c8a3c9b2f185c30c82f89ac717ac2f8834d090e10541d042698be619841344ac78bd617c456342699e5209a26b0c55f1ac2185c30a8567130203c446d4d618c2e185430c855f1a77159c52240bb809202ea69bc63104fd34b631282b51cdd34363138eae99c71b5477f46f5846a1bd266ec183171533460e982a48e5f00743974cc780aa028a449c89314e132762d6850c988b131c6b04c419dea00d2604c4231ea91e6e604879b1881302660481b3035e352a604cd3b0372358a603c15102aa34325c1c3ff0806365a3d9c1670f652dae2258b118c663b4257fc6190c8e130c3344af589962daa579c6630cce080a578c04d0145299671082f5000d22562258a6491270174207488d856a09241484889821e049a442c621166121fe2118f1090fb16ac23c427382ce09cc5734871845607722efc4cb1bfa39342ef867290d718442f648698ace21a240cc181030626022ecc8190bb121a62af855514bd217e2d18aa090b3223c3f58189100d158e2b180be90af00f403b4097805a0cda01cc039012d213e251813e833b3a540ce484b807201da424c4111b71211e1d284ba9083006c420484584920a4a420c031066d20a632286a2904f01440ca818f0b5a129a113c4e90ada14320b7c16f044e068a40fc2f51ce50056135881f00ca00520e6c05f039a065a40fc26704d6055c780481d88360ef2408c6070bf6122a2abcab9055e155a406c69d0f711a9e35386369007115c24647fb8c1a302237ac4e10d061a9437a84fc8ff331142c647f780be2782256c60f09591fd6290851b1b611a2e312868b1cb51fce6718a610b4a28d23f8c1030826121a3e8c171034d1dee298877a8f7b05643e246b38816202a2b0c6bb1d1603da27dc40505d20d02224c0e10f790b56050801f077d0b4601d86b2858f0b44163866881770b941ae8461061901c62168e5880db130c58840618b421122013c0f10fdd005e3158017004e200c31586331052090405d884f0eca2bc43fb885f09a203a454c8325111a16946df4027802e18bc31985f901760184013806d103e212c3b28af110b2134454c84c3064a22242d28d2c80db17e4317801700c201c403680b9898e103a036c0170c5e0184013806d108a168400b86330c5e01842fc806d004e203469680bb098613445784071804e01b4319880d0bf201c405c8d2d08de1fda05cc5a1108901c6181802706563274424406d8c6602ec3b28af10fee13440748a9906060c94036824100e2215c5c18cd080e3130c2fc85a11a5901b640884fb1039018605d87fb15e2134454c83030fe21d9419287f309f61fe200bc62b00c22bc4264801710061fd430d8022802f2bc4264862f0c36018400b806d004621a2036caf10992186c011855917aa16ec4354023892a34da00bc0bb15e213443158871002e18ac3198829048218bc44a8af10bd617ec2b0806d00d6049c16582d505ba1f440788dbf00e2165415084b10cd1005e011801701f901c641480b900e201bc42082c31e5e0ad43738cc719ba37f42908afe90332bcc31c4717898612ea37aceb302f607140ff4061904e01822abc23505c10186013884700c2221440c887f0aaa009c423867b0aae2adc43e4557804e211c40c887f0c4616dc37a8c0b055e2bd444985570e2d2bd6037806d050609d237ac4df0b3e1ed43db87b90ec61b8c34686f4903301c403785710a81))))) (q (q (q (ReplayFast.packedGroup 6 0x220c4aa897b09ae261c306876512be10b42d085111a1e260c7cd86758b6e1f6a26bc97b0282220c4aa866b12d21d944af842d0896186433d862b1ee6130472f8ab71d6a25144bf89830336135c3e889830b8239b42db8d8109920e2c61a466b828225ec24a8fa489af189c324894b056a1b820a0c6750b6e260c31787b912be1d6c4b98453098a1f8472984d713aa12ec4c3866b0ce204a41dc860d10f218dc3c987951bb2050447742938b5e0a746588dee82831bec0a087ff10022c9c30b84e90c12306411f8def0526252a3adc97b0996135e4bd8e53130e1d6c26b47e18a223e923dcc5a117a23e9233ac97b1ca6261c30685110cea257c2d0842d0f7239ac265898312e618bc2298d891a12255233ac61d0a2218344bd87ff10021f843c987910f2a37f46ec8af50cea23bc4b982af08a613143d384bb07722c9c44b894b056a2c744a2489795de303a3adc9010eb5220e4bd84991f4907c608081f08a23132430e851090f3156c7d38dfa8fc3316c3f0863712aa3ea44c147b992f610b42b38b768dfb03ec19384248a2325ec288897f1ca6261c44b85490f72260c2b786fc8f7325ec43c85b70f72220c346849512d2354c4af898f8b4237fa44bce53130e25ec3ff8801112e260c7cd85b71106126424a895512d229f4225832501f203ec4f48e3e912f394c4c3862f112e13a44198fc90a79225e4bd83510dfb39144aa45118abe39b44c1851112d21bf44aa897b1c8a3e9237ec59f12f61d944af842d1eba1d6426c4571833e05e2288c59f0c1e14442d8870a8a2325ec2cf86fd12aa225c21385111f62263a288c35112f612544c385110ae230cc731811d10e5225e4bd862f1f66125444b89869f6725ec5bb89871f6319ec75a4e6d8b3e183c7368878964f25fc5938f5c9f5f0c5c20742a784ee09e462a82a69cff04bc73f4fad89d229ba7d5c3510c5e112c2434fa98ab63e9e62c897e9f4b394c4c349d18b5e27426ecc5a30b9522a630f8638828322a432486471d2a05044a5812f12e5263e4c7898698eb31d46ec45118ae214427d0c56d07892e7e2d18b9e874f3e841d3829e829703c40a54fa38b6a16dc5314417882e10ea605c62f0919024e04985d2901b16dc605880d0a493ac62aa8eb09dbb09e413d822d1db93e8611681aa94d30af41258a689f3f1884379c60d0de53bce2168ed28783061c1e04d3d89a621e2645c78110531b8c68644fd808a0c3441480988783184c2f4863f0d061b347b384fc850b0a141e04a7794ee14fa577c5ab031a02741558205167a081a3a4c32310f915362a6861f1de512ae3da86fb0e9212ac14946ff8b6a3aca057c7150d2a0d04057807685a30344168458f880e2bba06fc0df19150a462c786ff052105c61a58633089618641938389070e3bc40a28d611cca05c401a4b818f2e21d202ac0550141285e5c08a16994727a423b4c538b421fea256c59909592cfe59f8d831ab206bc6414b3f967e314c0de8d3c993f33c43f182bd01c22c6c13f4c97926210b448c4a1f811a106c05f41e1943e328c64b81e1193d3e7632b866505c131d61af837118e93e6e2a8898290cb03c443284689f33165c7044f9586422ea27c4c5ad08e929462fb85f914a137d60e3888c9b0b18446fa4a778c0a17dc13b4017802e29da6a5c3e51ab5350606d813e943f287c6c281e51a95287e0f381e31a81285e50f8a16896312c409f4f8382de3cec1024201844a080276ec17103492b3670d8acd1f05087e10f8edc95b310741128ad88e3f0ffc1ad871e8a770bcc7c445358a6a14ec30445378a6614da153c80f0a260a9a78cc2251e313c560638076842f085c78a400b80160d027c9c35b0ebd3e4658281dc886f0f6c21b4f8f8d823d3c1a34edd83e608f210ac15704290d0e174834295b301ac05f42158106085476e42f785ee2b627c6c40d068d147e28f8e1a9f170e247ba484987b62122796c4b91c7129b65368f2c9f130e1c3fe435f86be31bc1b28dce86bf0d6c1af8c7a9f0f11ec23f81709efb04545e1cf7d17853e1630b81629f07007c1ab4add968a09a456e485181062142380c0c10e013e0602a80fc9d5f016430b86191d5d3dfe02e80fc9d5f0bd47574f7d84d22b8a7bcc26918393dde555826914fd3bae58d8b1904093b3e1f08cc8988f2b6c0058c3f80220d020d8c1b11a9e35cc0d78c648363311c0db81b1187d311e69a81bd189130f67678eea987712c47494b3f836206dc621479b89a22cfc05f45418f36311c2a08c3b0f36311c2a08c3c988f1e6c0dd81bd0362311a61dc1b518753dd60298e1a994b112c6524f49855a02241408f4902e53dc60788dbe9dff16ac77f40218ace00827b2c6630f113bfe263832b07ed00867b980209df30c943c44851842a3be23f2c2a91e511f2630787e480431f2401083510ad22142699c597113d15060db81bf037a34ca010c54100423dc43e447c184963ca22b1c08b0112092c152454180423d942a48eff06d500862a487c1004202dc05a85630b8e15027b2cf731ec92ef62fd8bbc9ee719ec2a486e49ee315241e24f6f811602247b742a38116022415582a29edf0aa41514f658abe223a77fc0b7016a171a506c5ab14193bd62da8f649b7316ac2534d6181f204340934bad898e0cac5d68a6e9a7f166c2f64025840a081c0128b3c906b00c422c813d1069) (q (ReplayFast.packedGroup 6 0x116609789a4877b022405f41eb8d8a07aa1b5c55f16f10d0e52784cb14ad0c4623986510a6901ae19c83350b562e22006c05100d6386a005cc47001a002a072cf8f1e0101be319848d10e617fc303810480d7059c0728bc7034a3c3c03580ff00de0a041888acd164d09e622883ca84e70b9413941059d123102072c16700a23aac08240e394ae29842f18a4e80d701bc0b380e304f203940b3805100d62f1c0d2810b032a02d44f4882684f3038c13c8bc702ce3c3c037828106233ccc413427981c60412139c069081a3b6a10ac9550849038e0718bc7021e038c0b38eef0a8a0e5c0928d0119fa173c68141a388c2012418840e380a2038a0d0c6470c12057622d815c82c704dc22a8c6082bb116401a410580de059c072c051032a13a441340e382ce3aaa037c39500de00840288f8502ce01ac0718bc7034a3c3c1e280bd10d229941de40e380a2059c035839500de008407280e3071204146ff87830a663e1477385ff181504160b3836b0329038e1c480e502ce0e5403580e281cb0e5403780210712059c028806b01ca068c5e3822f042a058a072c19502161e0a071cdf9181501be709806f01c6342c709811d1b79038e0288167032a05741178bdb02ce3bbc29980511f0a01ac071808b1e863ba2071c16702ba3bbc28b810503420d641c4811f00de03941ff80e30112021c1398cbd1a0e33fc67d8cf5190e0d0c065804103c6051c389871484e708bc0878bda81c70c640ae822f17b6059c7778533034201bc0288f8500d61e0c13c827301c6001c78242798f063bbc2998b091dcd05760288f8502ce01ac13c815d034a3c3c05a80bd14ca06541dec5071dd109e60b38bc7071201440ca82158a0e170a0d0c16700a208cc10a81a3017a065417a81a0842b0bd40b3805102ba069405e819503430c8c1df41059e762c641c482d9059a04645408c0a81cb341408e8db080df047c1c48e1306b2059c037816f1e76068c73a8bc7045e03940928db081cb145c032810507fe06841a38ed9042a333466780e519c1085671081251b4104166768dc91bd638842068f8e80df047c1c48e1306b201447c2816700d609740378ced1bb630543f881950d820c6428583231e9e13ec6f1808d13c2260c29b836b17c20692037c25d07120d640b3805100d601bc2a28b1b034a3c3c77780b5017a065418c83230f060efc06681051bc236546c68dc50806032c0ab8850820b04141ff80650d823b147a784fb1b1e36646e380e581960852037c3590a2e01bc07281a18d823d3c7b640e582ba14cc12e811f00a23e140b3806b0b0a06543f88aed01ca3302037c15d0a66068428b825d023e0e241ac80511f0a059c0358bff1bba33a409281950632142c191827901ca34a403781510b0a1b047a78dd707fa13ba037c08d083a0ef44c1806e89df033c6ee806b1bae37ec6ef842310fe21dc27780c51965039618c80890f060394782427986460c645ff863101fe022c61d89830f063c146eb827901ca0ff43ae8d29180e377c6fdc4a509a619ba277cf6d1b1a37146eb83fd10a10576318811f071201441b58dfb0a7a057433185af0c0613bc239833a9bf737ec6ffc05102c537ee1b583890ddd37365c98f7f08e90fb61f688088427015c0ca41cb82c2084c0e5406f80de00d40d281a308b62d4a29bc41d1dde1fb422d8536987710741df4acd871e14c45664bdd81162f72369c0810da50f461e883c90b191dae30c876a853f0aa414f4c339866388a485c497092a242a60fc62b0ae9240671980d28dab240460f84fa83871b540e144b7896e1e5c61d84728b4b169451785a9126916962d385a51231372e75f89350b3a298239ecc450c0629ba1e0c55f07811b3e39e86ce8e3b183c38e4c038c1e300a6a2c56d0dc934262cf818707e932c62258cb0971f18845c74cb1881e2dac6588894974f18345d34cb185e63c2a652c44b14e22dac4aa82f3081d025e00c8096993f15bc5c44c7589d23e2257ac0c515e931ce2cb86ae98d7165c4354c5b810e07f2421c5b50b2e1f6a41fc84318b6165c41f4c5b80421fea593c633164d30d630e8b8e98673c2c4394bb58b2e36fa365c12f01e21b2a5bbc5cb0f2a29d25b1cc931cf92c9e2468a81045a144238dc05f0a121c6a58ece3d1efd2bd61e683fd00e92bbe087813695b3114c24547378e6e3c8a55bc86b0eb210a424984da9447181476e49db81e22d0a4c4c5b71a59261e2cb8a22930718141278e7c92ff030c03a46cb8d96052a45cc597117205024bdc10d10e525ce2cb8140917322e407889e292d317ec246495f8bf617cc30086071f211a9e2b286a692ab03e407d80349297093c64f49458c32329241ac3b91069240e2cb8ec083d716740f54901880a2d8a477c3ff1f25225e0468ad89097030442548838986276a43cc5f50bfa17042a184210c8e38e4788800690030ab47a647ff8c26240a3eec4c51e111ab632387dc8b33166435647e1849a3512337c66f0f891f460c8819502d22bca3dcc60d0c2625d23adc3850e811c5e2258717027d1b8602d8e5c8073078c01c4437882210da258c0db09610b1616282cf0cd119ae25c8e288bf308ac4c445118bf22ed21afc51106be0da41b0835d18d91446288866b06ea0db4639466b9b960dec635451198ea37320d4c22d0351135e27a8574828319ac4b481410896) (ReplayFast.packedGroup 6 0x122a51ec9170d5d20de2138836937f187c31089be922b126448a41779bde05dc51e4c318c1e381251ecd4103ad28462da8c30940f152c37a4309940e284451e4307860e29141828309145d0c1e18383091449280e6f68a0285fb0bf42464133826610ea28dc51b13991cde39b899286f30d4c389422184421fa21b9c09518ad0dbe638836f06fe0dcc1bc8c6c98f71be465580348ac3033c2b087c498e30dbc638837506da31f2638cc7106f6374219cc031067131be207866308e931466198f8886df31bc628836f06e23202628cc7b06ee379a501ca03085a285261bcd5b000e339c7524263986e098c6284737885a265a28dca6111c227f428d8a528a3b35f4624451b8c1e1cda28cc5190a3614746d945199ad214646ba4d7d9ad20d946b64c6f9ba6373c1be8c6e9af3017419c41e59a6a32640f28d5c989f313c6bc83651af912ce25986089cfb071414f4e758b561daa735c0bd0585322e6d98d750a3a370a4c7cc8b131d342e4f48d0a9ccf344c31c4de1889a378417a84be985f092c41a8b8e95a72b4c5458c2e9cbb16844d34e438b461bca71fc99309322682714c3251c4711d43018424802f2eb41958bbf031a005a70cc08b010e0812705c17b105d220648b8f9e8ccb199c33288809c0f18d42bc4df3819201da622c2ab1e5237cc4aa44719dfe2efc2388c449bff16d429b4dfb855637ca6fcc5970de537ce12881d31bdf350471b4b7d8b562df443e4deb8f063e226f0c44d1e0e01b26efc5970ff537760748ba69bb7159c2cb8f9e9b9316ac18e87dc9b3318346c4c5970bd9251627489449a7f15bc6e44c3389d230ca666c6131a7d29de1108a768073030401c4c158b2e1562506c6c51419303e2b78e428dd315bc3744c098d0e3332528c57314a11b162758d9885330a6436240918ca6193c103809104090a5e3248c1485270a5c14947f98b2e1fe24e2c60d1b1115662ac87fa9213242477642a38546303a48ecdf11811242e2cf859713892426484890b09322472680c5ab0a192e065c083bf0f2e34022abc5b50efe1ed42ab85d48cb7195c32d81fe94ab07ec0514a43898a16bc1fc83ef013a0edc5ed8c0e91b3290c52a8cef11b1375e08a84889b930d4464984e91cce1ba2239c4731f5e2552389c5f30e2521266648849073d26fe4df8495135d329e1548ca68dd318bc3744dc7821a30ca694cd2903fd286631a8a189b8b16d40a0490d97022a422d4c5a9120e166c48645a98b3a16a45004da189d2368264dc619193536de4aa8a709b63165c2d1890c9b4f2a2c29f4d99863a36e2681cb1b1b3120ce6818832930f16844c34da588ae35ea6c7c31f1b1d36861958db89463165c2d08a30908f13244234b638b5a2d8a283c507020936660d2822103fd2f4648b8bd09b2b02f421c4d8f89d20cc467d43cb9a0e152479e86170042129c30185fd0bee0f2a6c6ce2b092a24426bdc6331e8934a667382029a172e3c3ef4d078042152423c850d066227a2682c6051d361432619c4eb1865340e006839e999b2a446668a98832700cc00f81929a0301b420d8b8189862e0267fc6190c1219442394cfd8c32191c2268608979702cc5e54cfb8c3211446174cf5855a0812674c4c708e211cc207831b12a911c6263844f08a22554196847099c307fc1098202999f18742658e0a87971b841e542a784960af4153406f822201ba666c31712a929de3188223044a29da660c24f1e7d26560cf8994997b0d445b54cab88aa311a2ecc2350bb132a62da898e94330dac50c4ca797b6302250cca190ff512ae15a8f4b099604bc2554845856a37f477b8e5b09922114094806c8e6f04bc39b4ca58b6a1bd2363cc5504fd15fe307857e895f1b1c2574ca38ec21a047594c9b8896311a50cc59f0b2e28625dacbb519360f341e48ca6993736941e98ca8976b32ac6da83cf1b4d09e61208bb4802f005c13c4bdd802e2f721dec017077901be00b806e8343005c0d0415d802e0572082c0170209085600b821482c7005c0b14535802e14d2643c01719491b8600b86e092ab005c4aa4b63802e2d8a149c017052505c600b817098c3005c6514a1f802e287a06fc01701bd2a2e00b8a8a988f005c76142f7802e0bda3fbc0170fed310600b8f189877005c7ed4c0f802e303a617c0171e0927a600b89e88f37005c3cd4c15802e30ba604c0171c31301e00b8f5a97ff005c60449e1802e27825f0c0171e492f6e00b8eca971f005c7784433802e10ca5bcc0171bdd2d6e00b8df2967b005c6bd4a0d802e283255dc01715751e0e00b8782964f005c59e4ae9802e2ba2587c017161d21de00b88768ebb005c3ae4767802e1d9a081c017020502fe00b80be806b005c01a4451802e114258cce830ed92a962d78aa48783167c1e041eb83d62e2a37ac68d0b3e1bd42ea41eb83d61da2584c5b11c0d2b36097809519112abe2bc850c84db09b40b740b9863602e2543c2e506192a0630e8b5a92d3181c4b441ad835a2a22532c6210bb1260e2618a8692bf0ffc1a0492d8b6605022a8c55118a521fe1208b8e815b02b403b48518b2e16cc2e943b5889a0ed2389c6050bf6180430385431d3e326a362c22912bd16161248243128116062b983250982195c32c8aae87a30f442e945378b42160229ac6170c9236dc617453389da059c28644ef809e386a22dc92d1ed5))) (q (q (ReplayFast.packedGroup 6 0x159c03985458c3a11ae51686f287a316d41e8427786962e3a123c6170c8e1a1c2268a990fc2363a11ec1111db9085622582148343284424b8a1c80e70684123832500e608f415e85d90b5a3e242768276848f08f41668073047a0af423585450b5a0ab412381fe8c43180c2fe8a2288d711ac2a2c5450c3a159c6c686f28a8b01cc11e82bd0ace28f42d682ad03fe3c5c2768f890ace28f4235c5ad055a202410342779002015453e42758fc633c458d8274847b06840398277193e15bc2748c9d050208f47ce427780e609dc1408ee31cae151213bc07303420a047ce82811dc6043c72b8e491e6606941278475016a1e0a11eca770479091e7c484ed1e2d068612380730c6a06842d682ad191e20247ba82050116188413b846b0c9218de225831f1af616a6198831f1a1512ce4868a9115320bd45c042db889622545b5810f1e1630cc18f8c6e83430684039810f0c6e30cc69841a1834216a412382350ace3a0462f424789660b6c2d682ad048e081a16dc073096618d416d863796d61994664890c85b70a04324824b19e20b6c1da8b52896712cc03985ad055a081c3d48621021e3142259c63500e6068436d860d18be254448489cf0502043c1218c3316160abc7ce850d08ea1e7c310446b8b5a323c7ba823b040a09dc2bc8c7683430684039863709d22f447c488091eea12cc13bc5ad055a081404584e91f1218c430b8bdf063e1b1c5c7880117ea33f478d80b3160a11ac13b44b397a216b4156863709d23e240d08809040a08ec03986310c2e38b471e81dd012233c409f84b305ad18de0d080730c6a18dc5e885ad055a08ec647857910120cc464e8c93040a17dc0ee808b129627a236dc28114d109d662a82748c6f0684039863517a216b4156823b0c6e15e41028eeb193a31dc2fb82bd05021f0a0d0c1a109d22f442d682ad040e20247c446c78c92074c67d4571849a15c2332c44b0c66043c411463d9e36001a31bc579191e016479c42db85520af46a18f9d0bee2aba0d0c0730c6a06845e885ad0af2323c6498910834318cc1548da30b5a081c3f181d30b5a252c15487c1057a092c30b8d030d8e068402c8c8e858b043c6194277858a0b6c13b4621963a0a0444444b3849612cc67845d9922e2dba232c59708c9119e2178cce88cb16844ee43d981e21d2c232863680e7119c21480730ace18d430683d9135a267421687db137e1abc2d88c0f12c910a62cb8e5c87b30f6423385670852347c4a0442981e22e9a1ecc4670ace18d445988ad115e165c24a842d0c7a10a45dd87930f320ab42d682350db61a341ec8851193e22c2233c5670c4201cc23389870de5119e2b386210c721e4c7308881004e2d7c0bbc5970b42230a03ec0f108ce009a039c073064a17642b38073064a1cdc2a08a9911c6245c3328f65064a11d4714860509d613b40bb807d12a919962b38ddd0cc9238e4a0893d12860504638893e8e6f188403983250ace18e43c98e610e6e220631085670fff37e40a0473791023e243018d508bb30ab42d68f890c0613ac27685d88ddb31cc0a045d98dfa31a410a45418ade3942214c9170c1a18f43c984290ffe23ec66688f48853238c69381408703245c37942479012015471140738ace01cc1238c531c7d091e0398d1316bd0296546879280e702942d682ad0c6a323c1988bc502de0c0c21e85670c7a1e643428ecd00e626844c983810b2e269a039cecd014a16b41568635191e0cc45e2816f0852091c0398cca870310bc2ec838280e701cc2cb8a0080e7159c31e87931cc233cc3cc86850c6a16b46478303087a10bc1c08383067e01cc0d78c4e848f18847668247145110a605282ad0a8224f44a0893b1bee126421487930db616b42b386350b421cdc5dd4541814a0ab42b386210c721e4c36d86ed122a16b42b386351b5216842a04737846a0f62376c0a50b5a0ab431a8c8f06622f140b78303087a1bb42b386210c721e643428ecd129e38541c189730bb32eec0d981b91a7115062ec83d9840e07fc0478be302de0f6474685408ddb159c31086390f2618346be85ec83e307c437640a597a2239411a85670c1a029424c88e713261cdc76948e7920e3e7a052c43d17a2239405282350ace239c47988f9134222bc4cb81810856025464a48f38c4218e43c98e611b0e38ac47948e7922a35f44a08da914c923962b3891711ca1abc47388f3961a12647cf88f2961b3e7c47c48e7887a159c11b81811a92239c24c8f9f0e6d239e4738f9f132d239e2158b0c91cb159c30688e7122a36a4550823711ca12644764da9885638544a947ff83021ffa473c56711ce1aba6bec5a112b5344e2cb85a1140212645144ca19942009a586cf9f134124564ad8499129d241e2d085a3122a241a10dc21b1619329e3338206852f18bc14b480f8c661824246826f000d1b1e363880e9223202440041d583aa329a2d4c5a9092e2442655c5971b5119be0ac866e886710cc1fc41a193d20682634c08b178913ce015802d09e5098e1318c68994728bc52783a914c12e2e6518b8a99030c745be42ff82da0bfa62bcc5713e5295602b8a5498e3138c63849bf937e1aba2c1c2490b0526fe4df86f298e316cc1d4842d0ff131b63318f30963303a45414abd957a2c647584c57910a344c75847a58b2e1e9227fc60f09fd037e01a80df01b2) (ReplayFast.packedGroup 6 0x1a64425828d823e3122145cb5716b2126c24e84d30bb211ec6b842658a1e112c6b9839907420c9408a813710d108c669183c905ce299c34a4219843210f411882651ad60d646b382e708ba1e2439d8c99008a0f3c18687090c8a3a7434d84fb109635a41c68c4884cb08641324231843208c4132c411087108c61188393189208643ad8d691ade097e12f8d6a84c3105421c425f8422015464c42339eaa1272118c43d043308646b484130afa2dfa111c2e70619086e0698d16843335bc5bf83e907b632646b5811f189208461b4820d85d210143d8884a8417089420e877083f32d3c36f41cb83961c220f9c403080235d45ff8d7083d70f4c27e41db9a82128c25c88671ad5072e74e88ee839317446b9419d9db23e320ccc5d11abd060e5b68d5c82cb1c0458981df03c634d42fc8d5c82c3183c559413195da2bac33440d5846e060c2af81ea8167252c64985731c59019e31484c0800b17f460c85ad000a1b1464e84a70646386c32385fd0bea051403383a51c720f6c73b83ab05d610741b1853d143a0bc2033c00717963ae403d40058ca2191c32483c70b5a077c06a8bf5000a062c0f9850903f23c5c43887a107f23dec1d28e39084e387c1d58ed704be067410c81c905e21034022828f12fd001632480d517ea3a5444886530c8e18042fe85f50bfe0f1c2d681df14460c8c18e879f033a07640ed80670262081c0e480b300860f6c633800505d60bc40aa821a826319245fa81db00ce022c32383c71a960fa40fa800705160bac10c83fd019608342e782f10ffa1d7413282ef05d2163c0aa82ba81ab17f460c86530c8e16b406a8205159e035c6a58f3681ab194c32886470bfa17d42d6850907ee035410187a107f2098471c84111c3e0bc413280bf20060674108822303b6151c0b28521051a3b7a06ac5090c8e0f1c0ef8eb701aa3a1c70f8e11000e097c0ce821105160bbc7908ac905ce163c0cc81db0e5216240e540d59d6e16b4328850907ee194c0ef83ef01aa08cc0988be3024a316411882e08263191c71c8ed7074a0674108821905d60eac75d81db05e20ffc0b0841d1876059414681530415035675b80d5001a04c206ac5b10c8e194428485ad07de38e42fe85f501a904c60988218846708cc00682f081ab151c2da80d485b7184435541f1930a237c16d89cb0482184c0f88899126e0c8431f85cb0d9a1b745318f710fde29240748c39098e005c52f4937946616844c286130bd21a3431f86cd14b210b416d89cb1f46174c2eb81bb19e50f2e2cb862509963b22190c59714c50a9e31282b50ced07c646f893705b6272c1538a33012a26142d182371b0e06040f842a7854e0f2c52f832116fd0f2e7d182a7126e0f2c488861313090f2e19585ab098e15241e5885308450a9e4c282a7126e168c16d8e551395265e312899685b728b451985a10db627ec4c282431b7e0fd407482a702f6294453e82da94a3261452f86db1a1227ea51ec181173d28b64c28a630b2e1b6c4fd88df04863dc44718a489453165c7644a238c2e11d432786089403165c2d08a00845f14b41178b02936722d407889b2923325840c08918903b12e440e476f81061dba50bc9e91b7128366de8caf1b22353c0f38c969033281c40c818711e1281e40c893493bb18d4640807286f300b41bc8c7a938b168c74749ad8c7e346c37949a78aaa08dc0cd8ce31b0d0a4615a8290933b159c41749979bea0ad45f549939a0201ca4b3c18d0545135e0c6818b00690d6e1e9830f86b61a843868ed905ca1c7c187851709ad247e48f818112cd24ee02f80591e9921f62d98a068a9f16ac610452788960c7c19885348907184c5cb447f8a9e137c293447d88fa120c0b6447b88fe11ec0b6470587fa0f24382440b8d723a742058c3f07d50cde01883368673006c19c41d7827e075a211c32b10f90426211810881c7328c071444f83a6113a281c5ad1e99041630b831d065e140c5c78035020a3a5449d423d8c2e180c2fe84eb047925760638b20929f324c01a818d141920062d6801d031a0274400423d8c662e3c11e8034929716b4276818b08e911463018bdf08a10fc65f183f09287191c2628aa4927f165c2178a20927b18cc660480d8c46203249dc24f185521462d188f08b7716ec2ce870a8d5f183435785ed10a11a3e271868e8c6f191c54c82470c6d1cf639e80729243168c4e2491586562df2486c5a30aaa16dc48643c58ae60f1241bc303106d24462d1890d96563a3a483c31d065e2e3a47dc0210b6a32a42ea8861046a16bc47348f991c203c452542a7949203c446f4275857a09d431882a68fc3248c07888a48b4f112c3f08c86864313d46e583030642285c2d343378e9a0cdc21248f589be13fa2d3c60f0b4e381449b45a78c1e169c70289848b4f169c6bb48f39da22a1a473c08b010e080a472cf75024d238e3b284c71961230e0458c5a88e7114423948b182da00d21a7c57b0aea0d3c1cd46df8dc200ce0198c2483971b7c0e548af9a8e21fa451c8a307b22482456cd470fdd2226251848e90a31ed43bf8d3d1b15167e2cf885091031ea4404839a90a316844ae4833898637822b8c0311b49113e27885708173113c05c458194a216023e1c6471c723cda06ace9501a905c60b88b6a8e6f15bc41943118c320c42363c4e91b8d0a4e04482928bb3)) (q (ReplayFast.packedGroup 6 0x554624801101ea017c0008cc500a6034468b8089019e33dc00480cd1ada0314020800310960f1c1e686971ad60bd44f0881d02d235c46ae840104160b346ba8d6502b61dba0aac00102aa331207ac001198a03d40aac053019e04d608c8cf681eb04d462480450e05014e0088d6d000233140208d6f02aa0bd40f580531892000c4258703078e1a540ef8e8b01ea11740f2813500be073419a8509074107960008cc5008235b40088d6f02aa07ac0298c4900060f1c664413583be023c42e8afb03c90266039849e80a700447c58d6d002235bc0aa81eb000233140208099078e014c07a86b70cda207c6b884d30935014e6b6815500220bd404c83c700a6117419a83951ae617342e88d75112e357a04ccd6d1ad20ffc0088d6f02aa07ac0628001198a010404c86a10d463b6435a864b01ea10c422e84d31ae20d1c50f8135072a35cc2e88519044a357a0f5c36100da35a20aacd6f002235b40008cc5008235ac1e68155189207ac1ac8f7483d700440008cc5008235b46b78d6b079a0554624862d1f1635a20aac37b000500466b68d6700220db46b740119ada359c0008cc51ade1d5435086b5018a1184395801103d5054e0468001198a01044258003078e123c40e84a30072345a09aca9d1932031417a8d6907fe046467b8489143e08245a3866b1a2d01b61ac81351eea01b209ac35905ea04d424784b502a610dc6b64153884e0d64000804514e2014c19a413586b20f6c7ba8044814f01fc0008cc5019e056456d8209077901b662480a706b201b41ed804480db2aa417a848f00da27543ad83350666198c6b6805f044e01cc50140a786b235bc1bd8d6d07b610d201cc001198a051c06886930d2a029c34f8135000233140a3815502a635c46b2841b15d22c3c01c41dd85ea014c1c9886283b7128c70741d5804217442e68d5f040235d20cccd231f2e1c1209cc2111add036e1ba8d6e809f0da46b740399aba00e46af40459ada31241bd8d6e8007212c06087728003013c000800307c20152001c28d1932000c06d8d17008a0d6442586930d72036414540038002013c208804500062e4c1ac8c9910961a5434f8d3508720f1c3808b1303ca2c9c6af404f822635ac000804506b233dc027838b072e35a4624820d09f6326438c80550a5e0f1c069821b0da9013e09c804f00b606c209cc11f19ee01141ac800302a21a4c35c80d302710546624884b187a06c475b8c988003076c6b38d6d008a044c67b800107fe0ff46b48d6b070e02346b981f3033100060ed8d6700ba000c0ea8d690002054409c41d583ba35c40ed8d6700ba35b402282f3070e0e2420f8d731892008406480bf04122d1c68b80db0f2e075401a40019ade35b40228359000207ec349811f1be631220fdce9d0d720d040088f0083bb35b42008d6f09a613240ed8d67008a044c67b822303f6077462441fb86b207ec10c8d6904bf0e1c6b9422382b21ae43a880d3099a086e68b84a31a810866269873f0ace127a0fdc0c902b200042058bb283bb0e2424441db9ada076c6b884011ade134c0898cf703ba056468b8d410946133408f875318921a5c69141dd9ada044c67b80d30a5e1a64691828c83b7047c022830303ba33dc6b68c491a461a4c35c86d103b6086a0eec11511d1052648088ee808b2c94022857b06d635ca022c003164a35bc4a880e900062c946b781dd008a168c484404583be16540228b2509de13d46b38d6f18920dd464785a10e0232640a4808703f6135c6af82e312b905260228b2502921b1c71341dd9b7e395411f8e6512c904e65f98d16808b086409c8d69000635bc1328c4906d2088c0ee852f04be35b41ff80451e9e1a6c4258f811931011610c81391ad2017400184fb068235ac17183e313c235e42768045051d097e1f483db193208446b54223827235a40018f5705ea097a10cc1391ad2000c06c80db1c7a33dc68b80d30a5e35bc14681dd8d320da440b884b1ada0fa464c414981ba2d5c5ac81dc827301740018b5716b20be41798335078e052468b8f7f005e033406e80d919ee04e40eec4e90df104e60a882f315520d5c78587211ad602f41fd8d7101a6129435d8ea717ca04e41d9828903ba1f5a0a4c00300ba0be417983350b56022406d89e91b99011606d8dcc800703a422e82191ada35bc022811319ee0aec1708c490192000c4a988bd09361cfc32186b90d32034c425885717f20522001c0031ad2088c179846f08da08646b682e1189203246b78045022633dc15d8b5716b2134c6b8841f1e1638d41758d1701a614bc34c884b10ae326469a808708f636da175c05d0112036c59e879684470b8462482191ada044c67b8d671532348c34986b904450b8602284ee85770db41bd8d671892099602e8e1a8007044c00182191ada33dc14688170a5e088e0698d411a2d000e6b782191ada0d841ff833f0d0e044c67b8489099e02fc104811f189203240018b4702ae345c6b282bf0f2d011610c8265044635a43b283591ade35b422e8055193201146b38317072a312440b82110a5e190c6b5849b09a635c440e828f9a2e044c145c0d319ed0116477804507a623ca111c76506b235b422e838f070e31246b38a99007e348c24780550d2a35ac5da8641044509961ac8d6f043235b422e8d7300421d9402a8c9904ca0d2c4aa828b0c86) (ReplayFast.packedGroup 6 0x33146b38d6f08c20104093810d000635ac0248d71080e0b9c624803b061a1c2436883af0b1e128c09f8d168023011c6b680031ad60024008853b1aea10240208c491ade0dec0248d7109a6018a024c0410012000402940478012104c21d4011808231240048d73008e35b40088cf7009232640268001198a033c6b980210082312442586930d723c0471081591aca35c43b38c3c80930fa43a04011801235cc0108041090201240088c41187900466b280111ae1012600484131ae600840208b0f1879011e6b981d5001101060048f8b1ade01046b68009000635ac0008cc51ace0124173836d07921184186870f0c86011c1c78d730ace1272023c001198a359c0018d6b008235b41e48d6f08c20db402383f113fd011e0008a788083384c09a8d6f1ace00241c680131a6a01040008cc5019e01940018d6b05ce0124042806d0b0e1aec023406d800635ac17383cf000233142308049011a0c4c067817f01ee01b4358408d80023314384806d8d72011e3de80b08013011c6b480031ad60004662806d1ada0464624851d00760324004406d808e000c6b58d6905d200046628119189200ec6b7821106d2326427d80af1cde1c643208d670c8602ec23083c7093a339c2ec4063800635ac0008cc5007603240cc80771ace1a6c325843100af0f1c1e688091931011e6b480031ad60ba42028cf700ae01b41a480470a2e1702023cd69000635ac174840519ee015c0368349008e1aec5f287d50761013e14d8f16808f000c6b58d6919ee015c03684fb06b20ba4202804f000233140678069010a1fc41f580d31c4209746b88d171aca004c69a804700c60ec4393858b02be23fc6ae406381121d74001806280db000466280cf000635ac17484050e2a1c645f2852f07621fc41f580d31c4209746b88d171aca02243ae806391fe1f5a027ccf71ad2000c6b58001198a312401d804f00c613ea027cc49009e35a202bc001198a33dc0018d6b1ad210141e380571ace0f3c64c87a918920ac4024875f00c71c647a7852f0d3602b43e2405780ae35b41e38d6900c632640368c49072610d4244406d800604e46b5406380ae39bc6b64057878e000c6b583cd079232644048d66809b0dfc6b7404582be085a020cbe3193100e601085d10b9a357c5ff8d748007000c64c8041009a00e46b88d6f0002331405083e107ca35b46b3836d09a6118424d8001198a1cfc35c87bd0269010601c8d71000632646b783a51892011402080c71ada357c1f08ecf14aa35a41b48001198a39bc2ec8d6708c208cc3594039800233140018c991ade018c1e383e107ca35b46b380391892348c34a8641017635a4029c481024d00e6031800319320f946b383e11ada0f1c6b78001198a00e40298d688073018c0018c99007202741f283e700ae04ac0008cc51a6a35bc6b38461175235cc23c850f09f234ea02bc063000632641f08d6d1d6e1c1c0e48d5e8073000466280031932018c1f28d6707c235b41e380391a2e034404f8001198a35bc230804906da013402b8c491a6a348c34a86411d160c540c38b1e80c7018c00f8e7280c7000c0508c9880a7072c05d403980da014c0018c99074a00e46b680411ade134c0008cc50f520f946b38ba908c2231a029c00319320e9401c8d6d008235bc2698401000233143d483c707ca359c024846106da014c21887350e1a1b5c18a8a810941014e01c8d6d1ade000c64c83a500821ea41f28d6706da00046628049078e3b842698401025202ac05480cb1abe04640fa8eb719ee357469a815f0cde111c2574041989203240224039800632641f0841105a9000e6b7808d000233140208c490182018c6b483691096014c68b814705a200e400181db1acd014e1d2804100a601b640d8d7080c70e9402080531ae231246b7800100c6345c224812680c70bec0608001198a051c168815300da359a020c04101320e340314099808210640008cc51ada000c0a38d17023233dc04c8f2d1ae102660628401014d01066b780011ad201046b381dd1ada0d8404c40419ad235bc020811919ee0004662835d019a0264058ce1d1ae101066b7800106b2026421381dd072e359c6b981351ad20b940008cc508c201a4020807f16aa033c0668d7101c2202c1a280b10a321f142b0874317ba1aec36082451aba1904336815f0346153424e40e188c2010438a87190c82190c186849b07aa3962066c7bd1c661aca04ccd691ade00046628d6d000603140a38d17023233dc40d8d7109a6033c1ff815908160394399873f0862154424f4063883210ea029cc49018201166b78d6b00023314624803b008a35b41bd84d300ee1a4c34c864300c6014c5728d6680c73a746b58419083a35a46ba85b71f19014e6b780451ada134c624837b08020004662803b00ee1a6c3258431078e1a4c35c87bd19ee1a64321808d00c61fb42518a91017e08243698d1701c2014c1998e2d0fee0262029cc491ade35b41bd8001198a00ec03b86930ea23a74269840100a635a41d0854912be0d1c26682ed02b62032029c1d504bd01166b78c49082210e40008cc500762d5c5ac83c707c20f741ed83df1932359c1ba80770d2a1a7c16b82c71abe35940b280118ce235d2004c10700ed000e0aa8003187a000c6af81551892004407a805f0a12011438181df03c6060a001c155008a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc259413d8b463af209cc4cb0cf104d60bd80e9175a01ca095c6cf0fdd01be3f2806e8093006c02440e18bee0382093c4f11329005e77f801682330bec20c8e970a51041e3d2851a81ff191c61b40f787ee10ca07ac45505f903962aa898e81c317bc31040dd8b423aa206dc59b07ad034e39b85408133192427486170b5a324c04c829718f6092c1bc40d1846a3bca062c60d135900163268004816728647298a1a80cf050401c82ad0b2e019c4bb84e10abe16d405986830d4a1a3437a87d90b5e0f444ad40b380ce25dc30785970bd1019e03380b31f42033c4be40b38072019c2cb82ad12f216cc2aa80b312fa19ec14185c10c462f342f68556816725e42aa861f0ffd019e033897d1bb62502033c67b01b6019c4bc85b301b603444bb80d3007203140598941033615540d380dc81b703444bb80d300720314059895b128215b42b98979034e36a421e85b3033617046c040c581a6011c30880d112ee250401c894312da110406d85490ada03144bc876d09c616cc313819b0b063a0c3c580791f3208fc0e2829f055e203206dc03901a225dc2d689411926036c3bc8979034e16cc0cd855501b9036e01c80d112ee324c4a0832312a615a406d8979034e16cc0cd80dd8b82360a06dc67b1a89034e33d803901a225dc2d682ad01a6256c002876a81a700e406889770b5a0ab433d8aff12da16044a9859708560ea4069830307ae1cb437186e5018b03444bb89410ada0312069c03901a225dc2d689410ef22af44bc40d19502179a01cc0d112fa00e42b4855f12a63a444bb403980720aa432480d301a225f433d8dc511da08dc0a0859d0baa1dfc3b1886b19ba011c4bb85811cea15b44a9895b087a10ac6088ed48073034c068897d1b8a23b40a0807901aa25dc7d089410b0a00e2069c9790aaa03444be8dc5028223b472f89411d621b8c3c089c481a323b477a8140819f25cc5b740cd92e62a32065c7c90fb60f242bf40c59d6225e2060c0dd0c0a17ec30386590cae3734293840e81771b144a740b18386145203cc0bb018201e474889f480f301e4058894880f301e44fa80c1078a02ea03cc5671292184c0608079018a03a47ca89d90bb216840bd89ac818b159c4a480c10eca27642d08ba680f3252402380c500f203c445b40798502159c0608cdb15c6043c0938cbb00f20e541cb838f19a6335c66a8049027a052465f40c581d2159c4a489f30b2e2e9a060c8b7018a030402389cf0ace0f644a44017898e005a060c0c1018b394c4fa40c18182262c05d8d5300e605ec4e989490ad620ba060c0bb1aa601cc0bd844b0c2e20e42b38633021e2dac61980c10ca21f7c0b68ee7129208fc2d48257042a1b341a9879d115227c2060c637112a18cc2258c871126103c658802f02ce14245cd8da6817727bc1e08948816318d405889f1131622143c98e6109d2159c05d8e0b015d02ee0238027116d02c64fa8c57131502be5378072815b31ac0a040ab8ba61f6c3c085db105102a601580191076063a053c0f105b5027e0cd89cc81333c74286408d9366251a045c4eb08e901de30b8cac80df2f6c14f406d8cc217cc71b40658556081c32d809d03a600d201cc2b30bb600e2031c42f0aba28a202bc5970b6a2e8a028c19b0001013630f8e670a49011e7298a3f16e62902020c18107e900ee2cb85a3125d00e62ce81c704920a42004c0090072320c0dc8d58807306fc0dd8c428013367462e81bd1a99000e3df80030e9201cc004808b010e00342d68cf4801b0084043808b165a07843f54009824a000c03c800908f214341c4897b13d1002603c80030e9201cc3df85ad15e2002437481f1001a11dc63086030bee13ac0868b8510060efc1c68bb5123215546a7400d8f7e000c3a4807300121ba40f880410712170401c4009800616b403c81cf00120e24282800d0b863e743ae811909110036001807900120e4c2d681cf0e922bc403987bf03e21554506400988ee1504276823d034d000e00686e900a200ec1c48003016a02dc3e585c9055a20ec7a480091622043c288400982863ca47b78607047e17ec157848d090e03fc26480470d162082001c03b06320c941918009001a1ba43df84d7009a000a029c5670701013600686e90b8100ee00686e9009a170401d404d80a2003401587cb055a20ec4138f490c0a39943f2814280771efc028800d0dd2002450b89e916c6129c3318ef90007000c606891716ee07c2001c9170ab204947d18002801300241928323001a1ba43df803a809300a4017806e808f00e4020403b801a04941c484570b822c44020803903e228c42b389be80731fd46454009806200bc0148215001a049437487bf0012159c2e08dc31b8236ac5088461023e336a008cd831baa32e46f2819b079e26a2004c1f11f461704001c5551b8500060238d67001200441c28d6d000635ac02b8041189200441ac8001198a00ec00480471ace0e146b680c900ee1a6c32580031ad60ff41c38d731ade10c426980391ae1011e6b7801106b200046628041189200ec00480031ad611841188d6d0716011c34a8150808f00046628d6f08c2010462480031ad60b9c004801100760d641188d6d071635cc0de8d350c820c341e383cf19ce3262008c041189200446b380db0022359c00480031ad6011c1e383c90e8235b2023c0010022) (ReplayFast.packedGroup 6 0x198c156834b038600cc103873b110100460168351069a0d2c22586fd0eca02840038a791532002c07c87890cc6006c1568f831ca6385c01a80110ace02445918b670de502462ec856709ae1512008c01b03e2024410a894b1f4615d443480108123014441540359ca600d401683510696001c53c801b055a048c16483a302e615d44a58214806b00b41a68765087100b60038a7902261d940168261091100b60038a79023e0e6a005ce85091e2b546eb839a800f0c9422586fd000e1d9400d82ad006a176472987f307e6002c0a1802d012200bc04b8663013e2f1204bca710eca112c01a800b00360c942ec8e530fe6050c1818096813f07140ba8c9b009e041c7d184ac812f176472983f3022604dc0f888691862013a048c09108e5002e7298765006a17640058317064a0c0c22586fd00360ab46f88b5b123a2de41518c55038a074c09b83a703e2038c2e08fa310d215d42cc809f1b05024633183ed1e9900d60058317064a112c37e82ad006a2fb448e4035800e0c9422586fd0c321d14315861b0eca050c0bd832507e600d43f9862f0c5607c41928303003623d4027c9c714ae293c15389f6806b159c235402d87e600844618861110e08d47564025806a2de4668400b8eca006c027800b1cd60092005c317005a013c04887650bb20c941ac801b055a025c01580b5016e008479485c70c0a394c5738c7f03e220ac447800b100d025e07c831708961bf4003801b12aa2de40e98c9b022621cc0d481788123112c37e876500360ab453886631c322f1447f829904520b0c0e98f2b0069013e18b844b0dfa001c30c804f0c5e04dc7d5816d021a302471884d0809f0c5c192844b0dfa1d9400d82ad01220e5406f80e714e22a44268804f016e39ac6b0809681cf037c192844b0dfa006c07380f51cd6134207acdfb0329039e07c8091062e0c94003844b0c321a1c60f86e081bf024401683251aaa15d204bc13f00690246016832508961bf43b2801b055a02445388a910cc6025c2448c55032a1e140b48ea31a51025e548844b0dfa006c15684d11cd606543d5813e8123047c192844b005a03e45a78619000e07e42fd87650742212404884891b2a040a048c32508961bf40ca816901f2001c3b2801b0c3211f438b8d951061013e40482c90fa100b60168389070e0d34192876508961bf46648317000e006c1568619169a013c017816b08f6059c0b487171c6e3a8c40487d114e2048461e404f88961bf43b28c0908e6255401a84d1021a358440880e719ce0b640278af2805b0e241c38351003600b401580b5118606ac16481b0805b006c3b2834d004a0d44392831708961bf41568b79005a11cc4aa80350cc60434073804f178900b61a8876508961bf41568387062e2de42ec83891992001c30c802f03a62f1415286570e2e1b947c38fa3167d0096751880915d207f2003c76500360ab422586490c9e17d42fe86010c8e194467f87891ab6001c735802d00aa0092016c6471ab6001c3248ea301fd006e00d807b005a2dac44a841f0122025c7fc8b6b06a618cc225861902da2d3c3d582f70429025e44a8b6b083e186465883570ca22052048c89516d6107c087801b00f600b4319844b0c3204dc1a58ff905fd006e03d8e530896043c00d8097026e21a400d844b021e025c09b86190c6600b403d8091050205c200dc01b021e00b431982ad0896186453c840f01f6198c3288e19178a03d45828954812f006c44a8b6b083e01ec01682ad08961cbc420809705e6321c4aa80351e16198c188805904fa2c3c103401b821e112c3b285af16fe1d34196801a812300ac04384f30122182200dc2ad1c3200b4319844b091a1dd4179841f1e163fe4225861900362b4a03dc02d00f61f7c16280df089618cc53e8f61022e208a06fc02d00f61f7c276844b039101ee3288ef90bfa2f7c0028647005a112c30c840f1ab6001c06f807b101e09bc1aa84d10ee901ee70d807a81bf1944658406b8cb20a12016c02d0496093400f8019055a112c449866312760852016c2ad005a037c035824d0cc6321a06fcaff0cc901ae3438664805b195c156802d171e0b7c473402d8cb209340168c868053115c088813700520b0401781a5050224f2014c24f1c91006e0188029005e255406f81191c7a0ce400d8163024601aa0b1c457049e00bc59a81c88037006c014802f038e001442941198232048449e4119822200a4017801b02c6093c7878e4881bf0a0406f406b822218cc4018457049e00c400d83390ae2365c035811916a5037e0bd80de839301dc78940df849e044449e8031003600bc01489550c66200c06f841f0ef63c4c1a8806a838f185c4838506838713ac18041278c7e36fc366824304b60604482404986520c645c7861706a215bc274812718f5000e319861706a2034c2b78c5900920c641948127000638c421c8e6283830d6c3c741a782ce084a09fc13f1c75002659f8bd30011068e0b78bd303fd046608c87c31e4d05ce6f881728017066c120862709be061c3c387610ed21bc433f86c304ce09ac292847f0382055c10e85b90472002a0aac1551081066611b837283073cbc03c417f8ab607c20b2c0b7151604220afc63f09fe1b347b341598a2a01e20aac02f005233a419c415395220ed419b813e82a3090438887ee82930e943e74143889a)) (q (ReplayFast.packedGroup 6 0x8c034804a80db3abc5ce4043837e010a034c05f1f09010e00085d1154d00ce2a5817e8003010c0008033004606fc025c1bd165d010e0198023151e00040dd8a84806717ac2f88033082601a2019c04b0002008c019804300462cbc02ec1b31651010e0dc803f835e2d42019c0010066010c02580c300ba01d41c8803f15d208b41c883590046198432e81ff023e1a4c081865f0c2e185432e887700da206208fc3911d3a047c1ac8b3b068a2ce208fce9d06b2008c0dc8b99068a2e5203acb49004601d2061c04b0002008c09185171ec501a620a84868097185430b8ab10aea030c019c0010c2e18542bd8ab11692307401981308087012c28b800100ba010c1ac8069150a2d2459d8391007e2ce408f810380463c5459740698086012c03480c38be23ddc089813680eb06e45d5406980d2008c0dc8b8d024204fa034c023155606e45d2404380ba000430b86150166040c021857b1839010e05980230c2e18640988a8f152e2a7c107806906ba2a6c19983db07d20f1c5518a7b080a010c06181e700ea056c70e8aac826302cc011836903722e62081ca8516760da45a2405d8096017430b8615180901765588c1d06a200ce32f86610caa19740598103006601741348130827f09a4570404b8002008c7b1813e807f00fc54d804b150904fe5588123975600b60dc8b48800300b400040c7804606dc0da8a8e8003000430b861510d2000406383510a920e7a000c0c70046197c30b86610caa1974000838b15622eac09181310f6606cc5b84123818e00041c58f788003031c000839e820f33840c840018c2a185c0008575018e17c408d813681ef2aac30b87ab0c3209a45c98a7e818f3d7c05980c71562040c07b40c78c2e18541b54001800200b45db40338c2e18641c282f8805b017c01186170cc2186432e819100661ebc19d83e90059000601186170c2a2e345498107179215ec2ba838b0a2e2ee406381b30001047e3498e9d0689031e0118b8d018e08bc5e7811d881a1eb2083c023037e2e32081c37f06ea2fba07bcbe906ee307201fc03f007a2ce2027c11f1785008e011810f009d01b607b85d8809f013c01181c70bd617cc13d82c91a6d013e01181c7009e14c42f88b10809f008c14081c70046185c30a85f117922bbc1b540238c2e013c0c881c70c2a18642f88103020e2064540861d123e01b468784c90046116a083c1c91665040e0e381cf039501b630b8615016615ec1b584971839013e0e381d3009e17c409b811d1ef9013e0e981cd047615dc0e386170bd6185430585f103aa04dc09f8d0f1ac6048c0b781030a920d3c3d2830318aa01b40838ec7009d07562bb8c0683a7185c30a857b06d60b645e441cd847615dc0e386170bde17ac30a8567039a02cc2bd8c0706aa150c2e18f1f0a3e1f1a0e6c1c71502159c30b86190be2343c2648bd50b6a06920e5c6170bde18542a485bf06d504fe0e385ef0bd617c409f41c98c2e18542f88b490af604dc08b8adc838f185c30a85750c2a185c43481c70c2a17047d18c22838f159c2e08c230b6e159c2e08c230c2e2a042da8a5c8167394c05941c38c262432065c4e1019506ae70a8066826b20bc09a887e816706ac0598db116dd02ce0e380b303562dcc50981c9133222fc0d181c2839305042b38f9f105e21fc500817b01d22eb445f81a31411071e54081aa8387006c50441b18b6a1ddc3db8d110dfd06ae4ab81c313ae06c40d541c38362243c2d18957067a04040e18ebd1335070e0d8890f12ae1f8c0e28a3c8363285451088c112ae184c2cb863f0d9a06c44eb8f59141616d4696801b133506c646089570c26165c31f86cd1b121ed436d899b0fde39e401380e90996282c5488a0e8357010448741a991aa009c4e041a591b205020d1c567092a33bc3764171892e05c20ccc9730a2a1192038c5a100e1029631a8073014a327201dc03b092a2e1a0cac9730b2e0604451415982b2019a0c1c59f166e16844d1417992e62cdc655405180a22732020c5a3008105d618f808a82e711440c5844e82e31264023404980921bba0b1c61902da1c8c7278424829f34ac685407f80fe09ca00ac07f0029050e5e381a2827f301c0848d0e8247114c1a684cf090d04662d680050c79044646d8a57095627da07ac6130ad210bc07a40ff8302066207ac23710bd039e51b88cd01e230d206fca4d119e33bc51c40b791ee2284417887f01e205ec074891b1f2a01ca05ac555138902962ba854f0af1027e45a89a71149025e27185b30aaa1fe2048c1ed152a16443468e40810b2584455809511e1020e2fa85fd028a21e42b3853f1f460bc2040c59d1c1101fe048807f16621874048407f810a1e4c04f80911502222c0418793013e05043c980970d92020403f85a10f9a27240a780e910da005c42d40838f26020c04fce8317ad020e0488a810f26398436c807f0106209444587e70b4605043f781ef01d205ec039809f175a21b204fc0810d9201fc0a089c90f99025e0528090810b021404b80850281025e3c986db0df6263441e408581220214041892914e9024672988050c26021404189b9113901560c18066806b0d4c2bc402d9ea2081a008c8691861002e12d8972800f1d94156844b0dfa001c3c48a791532198c005801111ce00b410a894b0cc600d467387d0806b0ab402a8206805b) (ReplayFast.packedGroup 6 0x14242b3843d00fe379a047c53302de063c1568d2880ff00240bd81ab0ace2cdc30e84290de501d602b8009006a14242b3843d016631946de837b1b8100d603a8635087a02cc1b7803506bd01d621e806d0012015c31a80b3089629e407c836f081e19443338075000220b40c7857902d6311a03aca9906be123c26b808701523d2457e8bb509322152036c057003a006400f8331042901a65c385ec8013015c03980091f5a381c21140098166015c2b389dd0c6a01cc2d58c8f06060cbc0048ddf09d201cc0a0861d00d221bc0b8804708ce10bc72280230d4e132419f8b010c5e114c29a849080d3159c30e86390f221bc43cc86850f261ce424b83d91166090446a846308d210bc4ce8445088603cc1c1817d035e0052004c0570ace18d42bc861d132613745b981410c721e643c8869d0de2002402e83d91166237468687470ce2318a02ec9b1148e284468640098c6a15e42e0805703420174004405f898a008a02bc057150202cc02f85d902f601a424c899d137901a62ec817b150218344f58793030617b202fc0b300d2126402b805f0c1a27ac3c9806d121617b2036c0b3093227ac3c98e61098e22b2034c0b300ae017c2638a81137a15ac457405f82e22a044f587930c1a17b42cb81a480af019c05984990166019c2b5842f00ae050202ec0b302e2004c39e404f8aa602ca026c549109900f62b78098805b10ac059402599d200bc00e80b9188a00947ca81528047394c3dc802d14ea1e5401e80231bb22492025c16910a6075a022c1770bd9008e0118e53005a00f453a87931cc2006c03388cb008e3d6436d807880870a04789403d80461b6c01e8e53005a18742b380430166126421780571c8a132406f88950045010e729802d004629d43c985670f722dbc6c4871d0b46168402189e7124e006c12180e68087008c021807b1225010e72980df005900f672980cf005b25d401e89ed048600b44688023003628ec7b8859714a500fe311874b03e2124c62c80b2807b1b6c011402d9256168c3dc85cb1c9625d40118efd0db627b2011c0231ca600b452783c112e900b6729802312ea26ec3dc802d1256168c14a402d9ca6008c0168a270b4216b44ba89bb048223443dc85cb0bd2392c371868d007a03c451d825702f6294c75881f11e622e2405985491bfd00f67298023005a289c2d089751caa26ea016ce53004623444ba802d01d203c400b8a3a805b394c01189bb12ea09e45294023804600b445389630346019a016c0230ace00b201bc323016500b630e86f30b2e037a011c02d004618742b384710bb205ec37985a112b220bc4cf402d804600dc30e803d0166159401681711c4a23dc4508ca1123500f630e8567007a02dc2d18f9f135621ec4da403d80ce23ac4b184951c4900de01180370166159c192803d026a019c47585a30d5e1e246368970807b187472188f6806f18742b2802d026a26d447b84991c4900b6033892111d5008e54089b70ace25bc12080e7105e21fc0bd80e916f61762007c4e50099000600781250001003e0278001806e00b40078001007a00fc07b865d0046198430b819119c2007410187ab0c2a2c1c0df81b316d22dc42bd835916e2145c0218b5d1a461a4c74e871f06a22d82021c6190e363abc5b08b651fce03f47a7804315bd00fe01b865d0046198430b800f007a0644670801d04061eac01685170002185430c8ba1151e2d4458380c7175615ec1ac803f172a28147578b9d1fce03f47a78ae100871a6c781403f8a2e008c1a88b9907fe1eb201bc0010046185c01f819102d23d1c0ef87af00be00dc5d08a8f158a010c5ca4037807e05a43d7805f0c2e06440ef8f47001e000401b81b316d22afc5ae804387a60dc43804037800200fc7a381690f5e017c01b86170322077c016800f0c2a2a9c5448a7b1536031c2e7878f07a62ac455a830f0a562a7a01fc00f007b00f401f805d150900fe0dc81ac807b008c547803f165d00b600086150c2e21a42ba8c1300462eac2e785c11845003e01186170c2a003c2ba886916362ac45d5802d0046185c330865d02ce041a007c00f00860004025804300d2011400780010c2e064401e852d005900f630b8191007901a60078043000214c429c8c130b9e308a022c00f00860004022804b956214b455a85cf154d01160078043000201145fb8bfd0a5a173c6004045801e010c00080450a5a1f1c059839d00d200b2022c1df001e145c0008617008a012c0368bf10e3e1c5434f878f03722b5c0d38b4a80db173c007404b80462c1c60b811d17cd0116034803d807a06e45a0403d8b9e06e45a5400f8086145c00080230cc219745d58ba1151e14c429680c917322ec41b2804b007a2b1402281ff02de2e34136827117222bdc10e815700fe003c0368b94808b008c000851700862a3c5d58531173214b45d88ba1007a2b140258b2f1706185c30a88190bb20f1c03a808f172a3abc5ce8fe70a261c545ba8ee50089023e06487ac80eb00040118ba1151e2e641b280b30a2e0e6c7578b9d1fce0ba438a8be51dea0ec201ec02317562e84064804b165e00f41b286170cc2185432e808f040e20642ec83c700ea07a43fd407581360674350404b8046185c30a80691f0a069c0c88b95006e2b140ef81c08087008c0218a8f00022e841be80b30a9217345d88539073a))) (q (q (ReplayFast.packedGroup 6 0x309c0288a4b00ab014c6a987a480a7000c7a9405195f21d3c35f814a8097050472a803a807f000c0a0803d11c2184c00a800f01de00ec01181df1136296c61386250c7e1e8c31d86bf1c9a1af40a6867713f2136415c82b715e900f60018f5300060504007803f0f4900ee00186db139900d67268dfd1b3e396a00ac1410006005401a804b09d200ec12580b88077000c01e800f0096050415685ad0076184c2e58e4b09d200d44e68e5519e603a447c817b02222f7c0ba8bc511fe0a8a025c00314b600ec51a842d007a07c47d185550ba61a3419e81408077000c0078141007e00f430985cb1c9600ec625403f800603a400b88f8807b05040018f530f4a00ec00782ad0c8e04b416e8595007e000c007889f006a1e947a982ad0c8e04b452d84531aa61e9c47c803d00ee24fc060843b19ad00fe001800f055a07c40a1805080771b6c01ac003001e227c4fe80351496050447c803b1ea61e9441a84c51002296c229803f01c60abc0838045971e392201dc003006a050447c8b4313f900d6001800f13fa006c4e688450282058430980250f46354c7a9400f8006050449c800f008227f200ac3c10049003e00182a91272003c15e82811a8618c40f881c30281003e0a08003139a000c09e89388017000c52d80230166238425589cd02821b2c525801b01ea24e2004c5ab063a022a001c0090006015c03d80030016015c39e80030d0e191c004805710a639c40a7400b8012000c005801b001d002e53a87931cc2000c02b85670e7a05ec3fd80731632002a007c0090006015c12587e3055233c415e82751cf6315413f85f7009602ba004c003006a001c30e8003006a1d9402940038ace000c4b987fa8007015c001800f007600542d6800902f6159c2cb80c4802b16b4004817b0ace18740a086390f263984417825b136203c44594009993e0022007c5671e6a1e4c7308045000618346c481410352159c79a87910de2187424a8ce519de03cc07688b311ba16dc59b819b048205f400780148077000c2b38f350f26159c30685ed007606540924045800601144d78c15136101162b38f350f321a743c886f10f263984001861d1b3201740a088c9148e179427284e719e60614075819b0029000e36d8a750f26398402b8567019a01a40228171092a02cc0ac807900aa000c12a8f5908be234c14388d480d3015c53a8793019a398430680690bda16b44c388011b12278c43785151e5e05ec0748281014a18c463a8b89021e241c082819f04f502960528056808b015c53a8793019a159c1ec8e610c1a01142d58c4d0bda22e428a8efd02f604d415688011c3202c4052c0a513d20a0408580e08163001453a87930e7213a43188c7501860c0c483843f01610116306804480e701cc0bd8198826b159c3068d891145015e2b387fb12662a045b981a50036001c02b41318172008a092c03b02f1048e25d8022822320cc4c1410193ca2d0c4b540ff8ace157c01240df82f6176401281870615009606f89c7004a0444011845311b627dc15a862501fe260408084c3152203a407141018166260401289f7148a0c24078886501c6131418340df804a27dc4c0824301be0404092812311b5049601288e30965037e080802513ee2604121888f11b6037c091ca450f4a3dc206fc6470986037a080c2810c66260401289f70046236c74986cb025e2c5c522844b0036058c5038d1481ff03fc087810106a204dc43984530245040607f8281021e0384080812391b6008c1408981004a27dc447812f0d963a4c5228b1708962dac37e82770fbd0406087828101c207c4319802513ee260456c80b911b613241268c09148a3d643738dfd1a3a298207fc02513ee26044e38625056a236c088802301fe07c40cd812302a103fe01289f7138e0ad44c0824308a6343c7b48136804b260436d89c7026203fc0128453111e18941f98101098a1e9c53087a50bd217b435287b50b6a19cc55c84c9055e2c0425d83a50772301c53582931cf900964c0802314c21b6c4e3824107e618940128343148a11043d28124826304f449a41259c1a3a84385410191b626040928a4501e20402092c981152203a4080c7f31caa03fe36d89c681c729b479781290dce1a4425e4025804a02cc1f9898111b6001c49a87650b4a17a408080ff145d009601283590cca271c312864908960d0c447893501c6131c5bf8ce91126055412883f3018e07c42dd8a60804b0d0c00d8025138e1ed473c8a60804b008c447801b138e0444092802504a233a2092c3f30fe617b2091c0e901e22a44522411f8ac6092c324817316a5047600e809d0a05041e4e682b513f9040e1af839b016503f63318ca68003000439140f780020baa073c00108f9037e00085a681bb000411040cf80023e42064c00113a1031e0008c468187000477340b980021ab205bc00117c102c60008aba815300043f4407f80022c1203ac00102d901b618280dc806b002400980571aa600240bd8057016601b401a850b063e142421e856700ea01fc24c836700ce332404780b706f631e40548235043e0b4c16480b1123a01e2054c0a9024229c2054c44b028a199c05480b919ce0b2c6148263079a268205cc001021a121445840b78a12159c63e80b71afd023e79d808e816f159c28481b305b2366a04dc1b31b3501fe02b8009006a) (ReplayFast.packedGroup 6 0x24b405540119ca6001c3b280e30dd5003653c80070eca394c1818a7d01c6006c0c8800d003a0094008812a803b29c43288a79064e00042258351026e1c4c08680c68037394c53c830314fa0094003876501c6152409285008033032c0408036802b02f40548164800322545b5841f00021e2406580808003000444a8b6b083e1b6c25b8281021e354c192831f11ca39cc2378036800303c432c8285000200bc00e844b01e2194400d84c7014618cc03a807f01e6009404087e301720052000c0f1003600643288633089600a40c98001042900a607880810056213c00c8031042a00a40aa402b81e2131c00d802b162a331c53c402b81e2131c00d80f3004a0056015801500aa022a015c01b024a00aa02ac18900a900ae07884c7003600ac04040558906044407480b0805700ac678805505023242015c0f3025e32241fa8084803303c426380810cce006c044802b0032021c3e0819700d6017441f80e101d62b34062406b80d603c672980f0825b10f407a836b023f15ec6ab40f18f120c0c0058025023e00943c48cbd0256137c181801b0eca03cc09640b1860629e2034c12b0282002a01fc069016100ee01d80f1007d052e0a58066829b2434095414181de1a3a09fc07d004604ee049879a818302c41e580c0823b10f407a811d1b6903fe0fb82350b6a165c07f85d50efe349400240ff8a922e2407f411981c60462099c3a9001502566e2870a80ab014404a805482630f0401240db801601b606d86a900d9047e0a08c02823b36ec2528d208233120c04241118c1e057a085c025030e001409240698d1201a201ccdc5007102ce1b480b2820f10bc05940ed86f602ca072c37f0165035624980b2819b15a405940cb8946134205dc4a3078502e62518e68804712f401140b7897e008a05ac3ad004502b61db802281330eec01140978772008a049c4cf0045024609d80228103130c011407d88a6008a03dc01d127501b62cb8e2e80c7063408e40498c8e046201bc87509a1005e0768106800b3714002802500160fcc4b9801701722b0c06540179b8a0014012800b12e60fcc2f48ac30b5e1f241d28c03108620dc37a4005800a02e400b804909d2002c6e2806300f2092c08f80730262192406683a9006e020405985370d5201b2031c0cd0132189427480b912e603342a4856f016610ac29b80931c8e1a3415784c900ce018c011862f00f631d42938c0d0bd101ee0c6818b12ce05741a98c848093005c15580050172002c033812b0aaa138c2db897301ca32a403c877f0efa092c56540378b5a012469f4017800a02e401b8073181a005c323807d0b5a25cc0668067156e02cc216807b009204ac2aa867480f725cc03c8d3f131204aa01bc067000a02e421680170b5a0ab457f84c300fa25cc03d8ef900f210f442282b50f462f641678e6b15d234a200bc02300c6019a002c0cd00ce018c0118005177e005c09f8954800b019c03180231b8a002c00283c712e603346068453006e01f441a88011a5a17b43d180790eda1dfc3408c2f016e2d4c26e812b0b1a32342aa86d50a4500de03380630046114c03984c5019a00dc048895118b204ac31180970102211c5144037884e10bc6e48037148502460318023098a25cc06680ad0eb21dfc26a85d30992152466c80ba810315242aa8099025500e6088800b00fa02444cb8079007204ac05a808081230444005810b00fa3034039823701aa024401280b90b56380c488868f02f615245c4812a8073002c03e80d5004a08dc088810b0072053401185e31b5e0e9405c87651f5a19f40bd8133082e2ebc701414d801601f406a82470049052e21680b8816b3a0c3bf80b480c7002c0318073099611046068597029601f473f80148297052c031cdaf0172132c3b280b3085e006c03c86250796018c2a48e011b4200920a5c073181a132c2cb85b51b0a1c2c09c81290c4a0abc4098078828b184c0428ad08287240c3dd8ab882831574059413f8b5e1d941dc831b110638743ee41359806002a096c12509fd012e12182410095037e0128b8b01be1662001c003158d04060018100804b000c01240858006021204fc003013d0236001808c824f000c093400d80060032095c00303e1049600188188223000c77d410b80062142083c00311f5041600187e081eb000c50140f380061692077c0031f4503b60018d3281d7000c42c40e3800636b2070c00310c103360018806818b000c3e940c380062892060c003135102e600189608163000c51540af80062312052c00311ad022e00188a480fb000c4a640798006251a039c00312d501c6001892280d3000c498405d80061faa02bc0031385015600189de80a3000c482404b8006264201fc00313c900f600188fc8077000c45d4035800623c200ac0031155003e00188b48017000c00a802311c2002c01a89fd001e001c52586cb0281002e001803513fa0054005403580060054011804b1496110401e800f007e014c6138a5b0282238401d82410c4a184c156889f0fde01f409586e706062fec72680350b7a12a430385fb0c0a13dc1d280251d32306429a404b8006015401f403d807a00fe0018a5b0006050401d8613002a003c01f81290c4a008c156889f099619dc15782a104a2012c47c8ce900e228d201fc1410076090401f8dbf00060054011814111c2)) (q (ReplayFast.packedGroup 6 0x3e309800d0f463bdc0e28757055e01242f486a50042002c0078b0900f900860e282890c260034034800f0c5e08ac067401b848600347b880c2801f16b40e282ad0512184c0068bf500d218bc6078c7509d201ec398854680130a24309800d0c7e1b3400c817b055a1e8c77b85e90d4a16bc70c800f004207143ab89a5055e04a4004845900be01f401180b701260e94603800b040e164c53983e509ba006a004c2ad02f616bc70c8289001100861448613001a18fc366801902f60ab42f6877f01ae08d4560810b0256303c0058107019a210a007c2890c26003431f86cd003205ec15685ed0efe16c400780d7046a17142eb8549020e1d24085400f855a0a24309800d0c7e1b3400c817b0b5e38643d18ef7038a08ac3ab89a5055e04a4007845900130024031810a801f017c09f400982f62234085800f0012011200fc00d0202120c6df82db02f6042c11f804b060631d44a58042803b00344ed401b88ea009200cc5150076096a00ac0410115004e1558013017a08ec15f81d100de07fc06b81fd0c0e001433185ad1f3a0284012811b003e0efc09184c9030e39b44b4812d06a204aa009c0050556004c00c801b00a6005400e80210cc600a2010c64905560014009824b0032006c3028015005617ec30380a90042007433181ff053a02fc08480b4803b004c2fd86050032006c12580150c92181c0548021003900ae0128053001618142fd8607180e0374010801d0cc600a40158549194a0cf2015c6050bf614fc2108bbc80530094005812b10fa0cf2010c02500160e947ee8cc90a8e03bc3e440198052007c00986070056008405f80a1013200640fe402b80be028407e4029803e004c00a8021004a002c30382ab180e026400e866301022f140e285b501fe00cc06f40218026181c02f801b012e007609d81228037017c06485af04a6181c1558b7900ca02746038205015a006614e80b6802b181400a800918322de200ac00b0c0a09441298deb01ea32742a480050c26210a009c005001616d42cb80130262184c2d68b8918ea327c2a487db0606041c07a80a50656029c023401380160aac09584e30c46004c00a8025003216b431185b5055615240278c930e9221341948783178a02440e282a118363e6200cc5ad0016165c2da86130baa08d40ff81c500d1005609584e30c4606c436e878680271dfc3be8e831bfa050a006c5970015001e36d8007001a002a003c0070002041409e808c801b001c3098d890f6a165c3d1868105520034008c5e5047e17840a1400d9b7e001e01a800700ce0034264807d12e6000460687a30d0218ec35e801109b6052c083805f1a1e002c091814902550046264807d0002303403980d51a1e0532006c00112e6303404a86db0c4a01e2003c06712e6000460687a31bfa132c36d80791cf2002a000ce530002001c1b58e53001a05ec00080251986002a006ce530002009409a8303001a001c7298b7f01e900360068e5316fe0c0c0008135004900360068007087900367298001021600040038e53023d00060038e5300222a0c21e80f5003229c453c866301020cc418f80010a1a007400580bb0d8e378c4f483a901c10006010801114f20c7c1988a710102194433180191ca6001c54180f5087a0004006818b00260434427801513c234bc6f484a51bc5004e472808f1afe004c16c809b18f90036010801b002229e41988a710102199c32886630032394c0038a8301ea10f4000844b162a32d44298d05031e021403b800d025602e404f81471a5d0086010801114e219443318019000e394c027812b1a0a2512010c021002229e418f8a710102001c729844b09ae013c086812b0c5e302c1aa80cb0915006e0088e530032001c54180f5087a33b400d8013003b004453886630032001c28686c71a0d006e6168ceb01ca33b200cc01114e2004400c850914f1006633185491ca6001c00d8019191d006e0088a831ca6020400380f5000203040054019803a152400d83031ca6001c0088a8301ea168400c80670c2600fc550823501f9006672980070022020454180f5087a006400280fd0c26034200cc145003100767298007002202043318549150603d40578c8f0606036a00dce53000e198c64780111506202200cc13300c100560738e310195004600a805b0022001c729844b1aa603e43c48303063e00640c584d713c2022401080e1001602dc016806c8033001c00a8013002a00443c485090a16112c72980071aa60c7c6828f0d19f205ec074808300ee04ac0278119185232dc07680b3196a1e346594015800e394c48a8121022600544088969083e112c00380110f120c7c2fd8f4101ee0c7c7398018802b001c72980f5087a394c2258bc100ee03bc6c940118022045c06c846f098e02040038e53022a10f4081884f1112120408e40119ca6001c619846f0cc6129c2638081089615e43178c0b091622241aa84b100310036017884f1c75001e008862f06a2001c19280d2800f0034000844b002204dc08a80f901f60d440038e53024a06440ec80150a92008438980c6802b112c00080110c5e003407d80f91f5604dc08a80070322394c09281d9002a00940088e53000e3eac3b280e3019602043c483030a010046729812b001a03a400387650002006c309801104b61fbc0c0803c8037038c0a580790aaa) (ReplayFast.packedGroup 3 0xe53000200140038003007200d2003c007000b0014001c0090006002c028803b003d002e36d8613001a18fc366800b008e029401380568017184c006863f0d9a17a435285ed0f6a1dfc007800700160aa4008801719be004a007c613001a17b43da85e90d4a1e8c265800b0b6a0aa400681390bbe34642ee400983be000c309800d001200ec093400983be001a001c613001a090c004863f0d9a000c12c4009801e00240208070801f002400e80148013184c006863f0d9a0a2400c817b0012006c08582ad0c2616b400781ff040a2f1411a8059009a3bca00dc01b015d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28655 : (runProg 6 (evenMask 217) (s28655,get4 s28655 0) p28655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4300 u90 90) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,(R Z5659 u117 117),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6650,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4658 u112 112) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5964,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u107 Z2233 107),(R Z6879 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3321⟩,⟨⟨(R Z514 u12 12),Z5227,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1706,Z6212,Z1706,Z1706⟩,⟨Z2586,(R Z7252 u28 28),Z2586,Z2586⟩,Z3596⟩,⟨⟨(R u20 Z875 20),(R Z5406 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1839,Z6472,Z1839,Z1839⟩,⟨Z2725,Z7626,Z2725,Z2725⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R Z5703 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6708,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4929 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1496,Z6004,Z1496,Z1496⟩,⟨(R Z2268 u12 12),Z6983,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5273 u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1749,Z6276,Z1749,Z1749⟩,⟨Z2632,(R Z7357 u28 28),Z2632,Z2632⟩,Z3658⟩,⟨⟨Z961,(R Z5457 u112 112),Z961,Z961⟩,⟨(R Z1869 u108 108),Z6514,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7739 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R Z5772 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6804,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z335 7),(R Z5000 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1584 96),Z6052,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2347,Z7066,Z2347,Z2347⟩,Z3430⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5320 u90 90) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1787 u43 43),Z6382,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2662,Z7510,Z2662,Z2662⟩,Z3727⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5490 u112 112) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1921 u117 117),(R Z6552 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7764 u28 28) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨Z1353,(R Z5858 u117 117),Z1353,Z1353⟩,⟨Z2151,(R Z6843 u28 28),Z2151,Z2151⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5052 u78 78) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1654 96),Z6126,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u57 Z2512 57),Z7143,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3528⟩,⟨⟨(R u1 Z823 1),(R Z5371 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨Z2680,Z7581,Z2680,Z2680⟩,Z3775⟩,⟨⟨Z1077,(R Z5544 u112 112),Z1077,Z1077⟩,⟨Z1954,Z6596,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z7832,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4313,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5668 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4674,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R (R u107 Z2237 107) u108 108),Z6918,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3328⟩,⟨⟨(R Z519 u43 43),Z5248,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1726,Z6228,Z1726,Z1726⟩,⟨Z2602,(R Z7283 u108 108),Z2602,Z2602⟩,Z3632⟩,⟨⟨Z882,Z5423,Z882,Z882⟩,⟨Z1848,Z6488,Z1848,Z1848⟩,⟨Z2735,(R (R Z7648 u28 28) u108 108),Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R Z5734 u112 112) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6729,Z2041,Z2041⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6012,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z599,Z5287,Z599,Z599⟩,⟨Z1754,Z6350,Z1754,Z1754⟩,⟨Z2642,Z7381,Z2642,Z2642⟩,Z3668⟩,⟨⟨(R Z968 u84 84),Z5462,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z6524,Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R (R Z7744 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),Z5781,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R Z6808 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z5017 u78 78) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1637 96),(R Z6064 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2401,Z7102,Z2401,Z2401⟩,Z3452⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5333 u90 90) u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1791 u43 43),Z6394,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2666,Z7517,Z2666,Z2666⟩,Z3735⟩,⟨⟨Z1044,(R Z5499 u117 117),Z1044,Z1044⟩,⟨Z1925,(R Z6562 u28 28),Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),Z7789,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),Z5898,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2162 u46 46),Z6854,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3210 126)⟩,⟨⟨Z440,(R Z5198 u90 90),Z440,Z440⟩,⟨(R u1 Z1672 1),Z6152,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z7156,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3564⟩,⟨⟨(R u65 Z843 65),(R (R Z5378 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6430,Z1827,Z1827⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7590 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3783⟩,⟨⟨Z1095,Z5561,Z1095,Z1095⟩,⟨Z1963,(R Z6614 u108 108),Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u61 61),Z7846,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4326,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R Z5687 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6681,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z259,(R Z4695 u117 117),Z259,Z259⟩,⟨(R (R Z1469 u30 30) u61 61),Z5988,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2241 107),(R Z6949 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3341⟩,⟨⟨(R u107 Z535 107),Z5258,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1736,Z6245,Z1736,Z1736⟩,⟨Z2610,Z7308,Z2610,Z2610⟩,Z3641⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5429,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1856,Z6498,Z1856,Z1856⟩,⟨(R Z2743 u61 61),(R Z7695 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R Z5743 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6756,Z2052,Z2052⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),(R Z4961 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1564,Z6022,Z1564,Z1564⟩,⟨Z2325,(R Z7005 u108 108),Z2325,Z2325⟩,Z3412⟩,⟨⟨Z615,(R Z5296 u112 112),Z615,Z615⟩,⟨Z1758,Z6360,Z1758,Z1758⟩,⟨Z2649,(R Z7394 u108 108),Z2649,Z2649⟩,Z3677⟩,⟨⟨(R u20 Z974 20),(R Z5469 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1894,Z6530,Z1894,Z1894⟩,⟨Z2825,(R Z7752 u28 28),Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1279 121),(R Z5828 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6816,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z392 1),(R Z5034 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6081,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z7128 u28 28),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R Z5353 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),Z6406,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2671 56),Z7547,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3750⟩,⟨⟨Z1051,Z5524,Z1051,Z1051⟩,⟨Z1936,(R Z6568 u28 28),Z1936,Z1936⟩,⟨(R u56 Z2897 56),Z7810,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1375,Z5926,Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6861,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3231 63)⟩,⟨⟨Z459,(R Z5206 u90 90),Z459,Z459⟩,⟨(R u1 Z1678 1),Z6172,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z7174,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩,⟨⟨(R u65 Z851 65),(R Z5392 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6442,Z1831,Z1831⟩,⟨Z2700,(R Z7594 u28 28),Z2700,Z2700⟩,Z3789⟩,⟨⟨(R Z1102 u30 30),(R Z5567 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,Z6626,Z1972,Z1972⟩,(R u121 Z2952 121),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4342 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R Z5694 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6688,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,Z4704,Z269,Z269⟩,⟨Z1484,Z5996,Z1484,Z1484⟩,⟨Z2259,(R Z6961 u28 28),Z2259,Z2259⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5266,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,⟨Z2619,(R Z7333 u28 28),Z2619,Z2619⟩,Z3647⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5450 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z6506,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2777 62),Z7721,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4396 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5764 u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6772,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4975 u78 78) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1572 63),Z6036,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2336,Z7036,Z2336,Z2336⟩,Z3422⟩,⟨⟨Z625,(R Z5308 u117 117),Z625,Z625⟩,⟨Z1762,Z6370,Z1762,Z1762⟩,⟨Z2658,Z7496,Z2658,Z2658⟩,Z3708⟩,⟨⟨(R u20 Z982 20),Z5483,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1902,(R Z6542 u28 28),Z1902,Z1902⟩,⟨(R u56 Z2831 56),(R (R Z7759 u28 28) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5845 u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z6835 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5043 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6100,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z7133 u28 28) u108 108),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R Z5365 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z6412 u28 28),Z1818,Z1818⟩,⟨(R u20 Z2675 20),Z7566,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3759⟩,⟨⟨(R Z1073 u117 117),(R Z5535 u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1950 u46 46),Z6581,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7823 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4636 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1390,Z5950,Z1390,Z1390⟩,⟨(R Z2188 u108 108),Z6872,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z470 76),(R Z5215 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R Z7228 u28 28),Z2576,Z2576⟩,Z3589⟩,⟨⟨Z859,(R (R Z5398 u90 90) u112 112),Z859,Z859⟩,⟨Z1835,(R Z6456 u28 28),Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7614 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3806⟩,⟨⟨Z1108,(R Z5577 u117 117),Z1108,Z1108⟩,⟨Z1976,Z6636,Z1976,Z1976⟩,(R u121 Z2956 121),(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1126,Z5661,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6652,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4660 u112 112) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1427 96),Z5968,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2234 107),Z6883,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3322⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5231 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1712,Z6216,Z1712,Z1712⟩,⟨Z2589,(R Z7256 u28 28),Z2589,Z2589⟩,Z3610⟩,⟨⟨(R u20 Z877 20),(R (R Z5408 u90 90) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1844,Z6476,Z1844,Z1844⟩,⟨Z2726,Z7632,Z2726,Z2726⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4354 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z5713 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6710,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z296 u72 72),(R (R Z4933 u78 78) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1497,Z6006,Z1497,Z1497⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u76 Z586 76),Z5275,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1750,(R Z6280 u108 108),Z1750,Z1750⟩,⟨Z2634,(R (R Z7358 u28 28) u108 108),Z2634,Z2634⟩,Z3661⟩,⟨⟨(R Z964 u84 84),Z5458,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u108 108),Z6516,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7740 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R Z5775 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z6805,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u7 Z337 7),(R (R Z5008 u78 78) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6056,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u126 Z2380 126),Z7090,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩,⟨⟨(R Z650 u78 78),(R Z5322 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1788,Z6384,Z1788,Z1788⟩,⟨Z2663,(R Z7512 u28 28),Z2663,Z2663⟩,Z3729⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5492 u112 112),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1922 u117 117),(R (R Z6554 u28 28) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7768 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4558,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,(R Z5864 u117 117),Z1358,Z1358⟩,⟨(R Z2157 u46 46),(R (R Z6844 u28 28) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z428 65),(R Z5193 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z6130 u28 28),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7147,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩,⟨⟨(R u1 Z828 1),(R Z5374 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,Z6424,Z1824,Z1824⟩,⟨(R u20 Z2681 20),Z7586,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3776⟩,⟨⟨Z1079,(R Z5547 u117 117),Z1079,Z1079⟩,⟨Z1956,Z6600,Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z7835,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4316,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),Z5670,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6668,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2965⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1459,Z5980,Z1459,Z1459⟩,⟨(R (R u107 Z2238 107) u108 108),Z6921,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3333⟩,⟨⟨(R u76 Z522 76),(R Z5251 u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1729,Z6232,Z1729,Z1729⟩,⟨Z2605,Z7285,Z2605,Z2605⟩,Z3633⟩,⟨⟨Z897,(R Z5424 u112 112),Z897,Z897⟩,⟨Z1850,Z6492,Z1850,Z1850⟩,⟨Z2738,(R Z7650 u28 28),Z2738,Z2738⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4364,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5736 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),Z6741,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z303 7),(R (R Z4950 u78 78) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u126 Z1535 126),(R Z6014 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6996 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z602,Z5290,Z602,Z602⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨Z2645,(R Z7384 u108 108),Z2645,Z2645⟩,Z3672⟩,⟨⟨Z969,Z5465,Z969,Z969⟩,⟨Z1885,Z6526,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z7746 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),(R Z5784 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6811,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5029 u78 78) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6068,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u63 Z2404 63),(R Z7114 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3454⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5336 u90 90) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1793 107),Z6398,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2667 56),Z7520,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3738⟩,⟨⟨Z1046,Z5501,Z1046,Z1046⟩,⟨Z1927,(R Z6564 u28 28),Z1927,Z1927⟩,⟨(R (R Z2877 u117 117) u127 127),Z7798,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1365 u28 28),Z5906,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2167,Z6856,Z2167,Z2167⟩,(R u63 Z3228 63)⟩,⟨⟨Z446,(R Z5200 u90 90),Z446,Z446⟩,⟨(R u1 Z1674 1),Z6162,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z7163 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R u65 Z845 65),(R Z5380 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z6432,Z1828,Z1828⟩,⟨(R u20 Z2686 20),(R Z7591 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3784⟩,⟨⟨(R Z1098 u30 30),(R Z5562 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,(R Z6616 u108 108),Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7848,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R (R Z5689 u112 112) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6682,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z261,(R Z4696 u117 117),Z261,Z261⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5990 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,Z6950,Z2253,Z2253⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5260,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1737,Z6248,Z1737,Z1737⟩,⟨Z2611,Z7309,Z2611,Z2611⟩,Z3642⟩,⟨⟨(R Z913 u84 84),Z5443,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,Z6500,Z1857,Z1857⟩,⟨(R Z2744 u61 61),(R Z7714 u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,Z5745,Z1177,Z1177⟩,⟨Z2057,Z6757,Z2057,Z2057⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4962 u78 78) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1565,Z6024,Z1565,Z1565⟩,⟨Z2328,Z7020,Z2328,Z2328⟩,Z3413⟩,⟨⟨Z620,(R Z5299 u117 117),Z620,Z620⟩,⟨Z1759,(R Z6362 u28 28),Z1759,Z1759⟩,⟨Z2652,Z7490,Z2652,Z2652⟩,Z3689⟩,⟨⟨(R u20 Z976 20),Z5471,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1895,Z6532,Z1895,Z1895⟩,⟨(R u56 Z2826 56),(R Z7753 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),(R Z5833 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6817,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5037 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1643 96),Z6084,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,(R Z7129 u28 28),Z2459,Z2459⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5356 u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z6408,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2672 56),(R Z7548 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3753⟩,⟨⟨Z1054,(R Z5525 u112 112),Z1054,Z1054⟩,⟨Z1937,Z6572,Z1937,Z1937⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7813 u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨Z1384,Z5930,Z1384,Z1384⟩,⟨(R Z2185 u108 108),Z6864,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z460,Z5210,Z460,Z460⟩,⟨(R u65 Z1689 65),Z6184,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z7178 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3574⟩,⟨⟨(R u65 Z853 65),(R (R Z5393 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z6448,Z1832,Z1832⟩,⟨Z2706,(R Z7595 u28 28),Z2706,Z2706⟩,Z3801⟩,⟨⟨Z1103,(R (R Z5568 u112 112) u117 117),Z1103,Z1103⟩,⟨Z1973,Z6628,Z1973,Z1973⟩,(R u121 Z2953 121),(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4344 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),Z5696,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6692 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018⟩,⟨⟨Z270,(R Z4713 u117 117),Z270,Z270⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6972 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5269,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1743,Z6264,Z1743,Z1743⟩,⟨Z2620,Z7337,Z2620,Z2620⟩,Z3649⟩,⟨⟨(R u20 Z926 20),Z5452,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1866 u108 108),Z6508,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2780 62),Z7725,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4400,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1210 96),Z5766,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),Z6793,(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4977 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1574 u32 32),Z6040,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2342,(R Z7043 u28 28),Z2342,Z2342⟩,Z3424⟩,⟨⟨Z644,(R Z5315 u90 90),Z644,Z644⟩,⟨Z1763,Z6374,Z1763,Z1763⟩,⟨Z2659,Z7499,Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u20 Z983 20),Z5486,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1908,(R Z6544 u28 28),Z1908,Z1908⟩,⟨(R u63 Z2836 63),(R Z7760 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4539 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5848 u112 112) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z6837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z418 65),(R Z5045 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1650 96),Z6108,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7135 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),(R (R Z5366 u90 90) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R u56 Z2677 56),Z7567,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3760⟩,⟨⟨(R Z1074 u117 117),Z5537,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,⟨(R u57 Z2935 57),Z7825,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4208⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4644,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z6874 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u76 Z481 76),(R Z5218 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),(R Z6196 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7236,Z2581,Z2581⟩,Z3591⟩,⟨⟨Z864,(R (R (R Z5399 u90 90) u112 112) u117 117),Z864,Z864⟩,⟨Z1836,Z6460,Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),Z7616,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3823⟩,⟨⟨Z1114,Z5579,Z1114,Z1114⟩,⟨Z1977,Z6644,Z1977,Z1977⟩,(R u121 Z2957 121),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4307 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,(R Z5665 u112 112),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6656,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4666 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1430 76),Z5974,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2235 107),(R Z6891 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3323⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5233,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1723,Z6224,Z1723,Z1723⟩,⟨Z2592,Z7276,Z2592,Z2592⟩,Z3613⟩,⟨⟨(R u20 Z878 20),(R Z5410 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1845,(R Z6480 u108 108),Z1845,Z1845⟩,⟨Z2729,Z7641,Z2729,Z2729⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4355 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),Z5715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z6712,Z2024,Z2024⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4935 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1498,Z6008,Z1498,Z1498⟩,⟨Z2310,(R Z6992 u28 28),Z2310,Z2310⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5285 u112 112),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1752,Z6284,Z1752,Z1752⟩,⟨Z2635,(R Z7361 u28 28),Z2635,Z2635⟩,Z3663⟩,⟨⟨(R Z966 u84 84),Z5459,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z6518 u108 108),Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R Z7742 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1244 57),Z5777,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2093 57),Z6806,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u7 Z338 7),(R Z5010 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1634 96),Z6058,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2382 126),(R Z7097 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨(R Z651 u79 79),(R (R Z5323 u90 90) u117 117),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1789 u43 43),(R Z6386 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2664,Z7513,Z2664,Z2664⟩,Z3732⟩,⟨⟨Z1023,(R Z5495 u117 117),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z6558 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7780,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4560,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1359,Z5878,Z1359,Z1359⟩,⟨(R Z2159 u46 46),(R Z6846 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z431 65),(R Z5196 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z6136,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z7153,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3534⟩,⟨⟨(R u1 Z830 1),(R (R Z5375 u90 90) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R u56 Z2683 56),(R Z7588 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3778⟩,⟨⟨Z1082,Z5549,Z1082,Z1082⟩,⟨Z1957,Z6604,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7842,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4322,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1135 7),(R Z5683 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6672,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4686,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,Z5984,Z1461,Z1461⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6922 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3335⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5254 u117 117),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1734,Z6240,Z1734,Z1734⟩,⟨Z2607,Z7290,Z2607,Z2607⟩,Z3635⟩,⟨⟨Z909,Z5426,Z909,Z909⟩,⟨Z1851,(R Z6494 u28 28),Z1851,Z1851⟩,⟨(R Z2740 u61 61),Z7671,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5739 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),Z6743,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z304 7),(R Z4955 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6018,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6997 u28 28) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨Z606,(R Z5292 u112 112),Z606,Z606⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨Z2646,(R Z7388 u108 108),Z2646,Z2646⟩,Z3674⟩,⟨⟨(R u20 Z971 20),(R Z5466 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1888,Z6528,Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z7749 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4500 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R (R Z5819 u112 112) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6813,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3195 126)⟩,⟨⟨Z387,(R Z5030 u78 78),Z387,Z387⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6076,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2423 u43 43),Z7116,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3458⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5338 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1796 107),Z6400,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2668,Z7521,Z2668,Z2668⟩,Z3739⟩,⟨⟨Z1047,(R Z5504 u117 117),Z1047,Z1047⟩,⟨Z1928,(R Z6565 u28 28),Z1928,Z1928⟩,⟨(R u56 Z2884 56),(R Z7799 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1372,Z5910,Z1372,Z1372⟩,⟨Z2171,Z6858,Z2171,Z2171⟩,(R u63 Z3229 63)⟩,⟨⟨Z450,(R (R Z5201 u90 90) u112 112),Z450,Z450⟩,⟨(R u1 Z1675 1),Z6164,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z7165,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R u65 Z847 65),(R (R Z5390 u90 90) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z6436 u108 108),Z1829,Z1829⟩,⟨Z2694,(R Z7592 u28 28),Z2694,Z2694⟩,Z3786⟩,⟨⟨(R Z1100 u30 30),Z5564,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,Z6620,Z1968,Z1968⟩,(R u121 Z2950 121),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4332,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z5691 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6684,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z267,Z4702,Z267,Z267⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5992 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,Z6954,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u76 Z574 76),(R Z5261 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1738,Z6252,Z1738,Z1738⟩,⟨Z2612,(R Z7310 u28 28),Z2612,Z2612⟩,Z3644⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5444,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1860,Z6502,Z1860,Z1860⟩,⟨Z2772,Z7716,Z2772,Z2772⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z5748 u117 117),Z1182,Z1182⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z6760 u108 108),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,Z3071⟩,⟨⟨(R u71 Z325 71),(R Z4964 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1566 63),Z6026,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2330,Z7029,Z2330,Z2330⟩,Z3415⟩,⟨⟨Z621,Z5301,Z621,Z621⟩,⟨Z1760,(R Z6364 u28 28),Z1760,Z1760⟩,⟨Z2655,(R Z7491 u28 28),Z2655,Z2655⟩,Z3691⟩,⟨⟨(R u20 Z977 20),(R Z5481 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1897,(R Z6536 u28 28),Z1897,Z1897⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7754 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4528 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,(R (R Z5839 u112 112) u117 117),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6818,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5038 u78 78) u112 112) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6092,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7130 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R (R Z5359 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1808 107),(R Z6409 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7557 u108 108),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3756⟩,⟨⟨Z1060,Z5527,Z1060,Z1060⟩,⟨Z1943,Z6576,Z1943,Z1943⟩,⟨(R (R u56 Z2900 56) u64 64),Z7817,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4624 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1388,Z5934,Z1388,Z1388⟩,⟨(R Z2186 u108 108),(R Z6865 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z462 u12 12),Z5211,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),Z6188,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z7186,Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u65 Z854 65),(R Z5395 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z6450,Z1833,Z1833⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7596 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3803⟩,⟨⟨Z1105,(R Z5570 u112 112),Z1105,Z1105⟩,⟨Z1974,Z6632,Z1974,Z1974⟩,(R u121 Z2954 121),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R Z5698 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6694 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z292,(R Z4715 u117 117),Z292,Z292⟩,⟨Z1490,Z6000,Z1490,Z1490⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6978 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3372⟩,⟨⟨(R u76 Z580 76),(R Z5270 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1744,Z6268,Z1744,Z1744⟩,⟨Z2623,(R Z7339 u108 108),Z2623,Z2623⟩,Z3651⟩,⟨⟨Z943,Z5454,Z943,Z943⟩,⟨Z1867,Z6510,Z1867,Z1867⟩,⟨(R u62 Z2781 62),Z7732,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4407 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5768 u112 112),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6795,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4995 u78 78) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1580 96),Z6048,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2344,Z7051,Z2344,Z2344⟩,Z3425⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5316 u90 90),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1764,Z6376,Z1764,Z1764⟩,⟨Z2660,Z7500,Z2660,Z2660⟩,Z3715⟩,⟨⟨(R u20 Z986 20),(R Z5488 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1919,(R Z6548 u28 28),Z1919,Z1919⟩,⟨(R u63 Z2839 63),(R Z7761 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4540 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z5853 u117 117),Z1341,Z1341⟩,⟨Z2136,Z6838,Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5047 u78 78) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z6114,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨Z2507,Z7138,Z2507,Z2507⟩,Z3522⟩,⟨⟨Z811,(R Z5367 u90 90),Z811,Z811⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨(R u56 Z2678 56),(R Z7568 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3762⟩,⟨⟨(R Z1075 u117 117),(R Z5538 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,Z6592,Z1952,Z1952⟩,⟨(R u57 Z2939 57),(R Z7828 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4212⟩⟩,⟨⟨⟨Z194,(R Z4650 u112 112),Z194,Z194⟩,⟨Z1392,Z5956,Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z6876,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3317⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5220,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),Z6200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z7238 u28 28),Z2582,Z2582⟩,Z3593⟩,⟨⟨(R u20 Z866 20),(R (R Z5401 u90 90) u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1837,Z6464,Z1837,Z1837⟩,⟨Z2722,(R Z7623 u108 108),Z2722,Z2722⟩,Z3826⟩,⟨⟨Z1123,(R Z5582 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6646,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2958 121),(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4308 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1128,Z5666,Z1128,Z1128⟩,⟨(R u7 Z1992 7),(R Z6660 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4668 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5976,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6915,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3324⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5247,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1724,Z6226,Z1724,Z1724⟩,⟨Z2596,Z7281,Z2596,Z2596⟩,Z3620⟩,⟨⟨(R u20 Z879 20),(R (R Z5413 u90 90) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1847,Z6484,Z1847,Z1847⟩,⟨Z2731,(R Z7646 u28 28),Z2731,Z2731⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4356 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),Z5730,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6724,Z2030,Z2030⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z298 u78 78),(R (R Z4944 u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1499,Z6010,Z1499,Z1499⟩,⟨Z2313,(R Z6993 u28 28),Z2313,Z2313⟩,Z3384⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5286,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1753,Z6292,Z1753,Z1753⟩,⟨Z2637,(R Z7366 u108 108),Z2637,Z2637⟩,Z3665⟩,⟨⟨(R Z967 u84 84),(R Z5460 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z6520 u108 108),Z1876,Z1876⟩,⟨(R u62 Z2790 62),(R Z7743 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4486 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1245 57),(R Z5779 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),Z6807,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5014 u78 78) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6060,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u126 Z2391 126),Z7098,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3451⟩,⟨⟨Z657,(R Z5325 u90 90),Z657,Z657⟩,⟨(R Z1790 u43 43),Z6392,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2665,Z7515,Z2665,Z2665⟩,Z3733⟩,⟨⟨Z1032,Z5497,Z1032,Z1032⟩,⟨Z1924,(R Z6560 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7785,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4562 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),Z5890,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u46 46),(R Z6852 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3209 126)⟩,⟨⟨Z436,(R Z5197 u90 90),Z436,Z436⟩,⟨(R u1 Z1666 1),Z6148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z7154 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R Z5376 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,Z6428,Z1826,Z1826⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7589 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3780⟩,⟨⟨Z1088,Z5560,Z1088,Z1088⟩,⟨Z1960,Z6610,Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z7844 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z5685,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6680,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨Z1464,Z5986,Z1464,Z1464⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6928 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3339⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5256,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1735,Z6244,Z1735,Z1735⟩,⟨Z2608,Z7307,Z2608,Z2608⟩,Z3637⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5427 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,(R Z6496 u28 28),Z1854,Z1854⟩,⟨(R Z2741 u61 61),Z7676,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R Z6744 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4959 u78 78) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6999 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨Z609,(R (R Z5294 u112 112) u117 117),Z609,Z609⟩,⟨Z1757,Z6358,Z1757,Z1757⟩,⟨Z2647,Z7390,Z2647,Z2647⟩,Z3675⟩,⟨⟨(R u20 Z973 20),Z5468,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1893,Z6529,Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),Z5826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6814 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5032 u78 78) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1641 96),Z6080,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u107 Z2438 107),Z7126,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3501⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5352 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1797,Z6404,Z1797,Z1797⟩,⟨(R u20 Z2670 20),(R Z7529 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3741⟩,⟨⟨Z1049,Z5522,Z1049,Z1049⟩,⟨Z1931,(R Z6566 u28 28),Z1931,Z1931⟩,⟨(R u56 Z2888 56),(R Z7808 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1373,Z5918,Z1373,Z1373⟩,⟨Z2180,(R Z6859 u108 108),Z2180,Z2180⟩,(R u63 Z3230 63)⟩,⟨⟨Z457,(R (R Z5204 u90 90) u117 117),Z457,Z457⟩,⟨(R u1 Z1677 1),Z6168,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),(R Z7168 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R Z5391 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6440,Z1830,Z1830⟩,⟨Z2695,(R (R Z7593 u28 28) u108 108),Z2695,Z2695⟩,Z3787⟩,⟨⟨(R Z1101 u30 30),(R Z5566 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,Z6622,Z1971,Z1971⟩,(R u121 Z2951 121),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),Z5693,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6686,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z268,Z4703,Z268,Z268⟩,⟨Z1479,Z5994,Z1479,Z1479⟩,⟨Z2256,Z6957,Z2256,Z2256⟩,Z3353⟩,⟨⟨(R u76 Z575 76),(R Z5264 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1740,(R Z6256 u28 28),Z1740,Z1740⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,Z3645⟩,⟨⟨(R Z915 u90 90),(R Z5447 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1863,Z6504,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7717,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3861⟩⟩,⟨⟨⟨Z35,Z4392,Z35,Z35⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5762,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6762,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4972 u78 78) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1571 63),Z6028,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2334,(R Z7032 u108 108),Z2334,Z2334⟩,Z3420⟩,⟨⟨Z623,Z5305,Z623,Z623⟩,⟨Z1761,Z6368,Z1761,Z1761⟩,⟨Z2657,Z7494,Z2657,Z2657⟩,Z3696⟩,⟨⟨(R u20 Z980 20),Z5482,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1899,(R Z6538 u28 28),Z1899,Z1899⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7757 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5841 u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z5040 u78 78) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6098,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7132 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3515⟩,⟨⟨(R u7 Z722 7),(R Z5361 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R Z6410 u28 28),Z1814,Z1814⟩,⟨Z2674,Z7559,Z2674,Z2674⟩,Z3757⟩,⟨⟨(R Z1072 u117 117),Z5530,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1945 u46 46),Z6580,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7821,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z4196⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4630,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1389,Z5942,Z1389,Z1389⟩,⟨Z2187,Z6867,Z2187,Z2187⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z464 u12 12),Z5214,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1694 65),Z6190,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2566,(R Z7217 u28 28),Z2566,Z2566⟩,Z3579⟩,⟨⟨(R u65 Z856 65),(R (R Z5397 u90 90) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6452,Z1834,Z1834⟩,⟨(R Z2716 u84 84),Z7613,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3805⟩,⟨⟨Z1106,Z5575,Z1106,Z1106⟩,⟨Z1975,Z6634,Z1975,Z1975⟩,(R u121 Z2955 121),(R (R Z4286 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),Z5700,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z6700 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4716 u117 117),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1495,Z6002,Z1495,Z1495⟩,⟨(R (R Z2267 u12 12) u43 43),Z6980,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5271,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1746,Z6272,Z1746,Z1746⟩,⟨Z2629,(R Z7353 u28 28),Z2629,Z2629⟩,Z3656⟩,⟨⟨Z958,Z5456,Z958,Z958⟩,⟨(R Z1868 u108 108),Z6512,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7737 u28 28) u108 108),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5770 u112 112) u117 117),Z1235,Z1235⟩,⟨Z2083,(R Z6796 u28 28),Z2083,Z2083⟩,(R Z3118 u108 108)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4998 u78 78) u117 117),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u96 Z1581 96),Z6050,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,(R Z7058 u28 28),Z2346,Z2346⟩,Z3427⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5319 u90 90),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1765,Z6380,Z1765,Z1765⟩,⟨Z2661,Z7501,Z2661,Z2661⟩,Z3725⟩,⟨⟨(R u20 Z989 20),(R Z5489 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1920 u117 117),(R Z6550 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2842 63),(R Z7762 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1352,Z5855,Z1352,Z1352⟩,⟨Z2140,(R Z6841 u28 28),Z2140,Z2140⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z422 65),(R Z5049 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6118,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u57 Z2509 57),(R Z7141 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R (R Z5369 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7578 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3763⟩,⟨⟨Z1076,Z5540,Z1076,Z1076⟩,⟨Z1953,Z6594,Z1953,Z1953⟩,⟨(R u57 Z2940 57),Z7830,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R u107 Z2232 107),Z6877,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3319⟩,⟨⟨Z493,Z5224,Z493,Z493⟩,⟨(R u65 Z1701 65),Z6208,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z7246,Z2585,Z2585⟩,Z3594⟩,⟨⟨Z873,(R (R Z5404 u90 90) u117 117),Z873,Z873⟩,⟨Z1838,Z6468,Z1838,Z1838⟩,⟨Z2723,Z7625,Z2723,Z2723⟩,Z3827⟩,⟨⟨Z1124,Z5653,Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6648,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2959 121),(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28655 ok28655)
