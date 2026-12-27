import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s20840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371972904725949218860) (lf 57349) (lf 57349)) (node (lf 7010591510958326464662) (lf 6494001601647080685604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690051153) (lf 3342661)) (node (node (lf 647199) (lf 7822338327135587500096) (lf 647199) (lf 647199)) (lf 8412670170696942895236) (lf 66527500754985) (lf 3408249)) (node (node (lf 10805797005) (lf 1035937872572366920) (lf 10805797005) (lf 10805797005)) (lf 5436465223) (lf 17114783975) (lf 918828887084204072)) (node (node (lf 22542605918217) (lf 9150621011627589025888) (lf 22542605918217) (lf 22542605918217)) (lf 53332287332425) (lf 3244301) (lf 1144039658134208552))) (node (node (node (lf 1089541) (lf 7822320307239519846454) (lf 1089541) (lf 1089541)) (node (lf 1581245) (lf 972878685722574886) (lf 1581245) (lf 1581245)) (lf 1153045214564909216) (lf 3260753)) (node (node (lf 5570256915) (lf 8412697187890150195264) (lf 5570256915) (lf 5570256915)) (lf 57730333745223) (lf 7315742765) (lf 3383707)) (node (node (lf 4228128799) (lf 9150566957436944203852) (lf 4228128799) (lf 4228128799)) (lf 1728595) (lf 2089211) (lf 1144014369366392872)) (node (node (lf 26941055131685) (lf 134702523793446) (lf 26941055131685) (lf 26941055131685)) (lf 123709622493385) (lf 3227927) (lf 9371765739143089799212))) (node (node (node (lf 11074183301) (lf 8043735279319965663286) (lf 11074183301) (lf 11074183301)) (node (lf 175926222913568) (lf 972881985465417790) (lf 175926222913568) (lf 175926222913568)) (lf 13134568226422340206660) (lf 3539291)) (node (node (lf 1252017190627065862) (lf 1144019866924957760) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 118760746303684) (lf 2097328) (lf 1035933474257109003)) (node (node (lf 2885984291) (lf 9150566961834990714964) (lf 2885984291) (lf 2885984291)) (lf 51132995624981) (lf 140204310388927) (lf 1035937872303685672)) (node (node (lf 846773498580123788) (lf 972878683709308936) (lf 846773498580123788) (lf 846773498580123788)) (lf 9224371956933029675162) (lf 3457321) (lf 8486403088396713525292))) (node (node (node (lf 614411) (lf 1026920777712959542) (lf 614411) (lf 614411)) (node (lf 46734412161093) (lf 972881980096708670) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3391851)) (node (node (lf 14563844233) (lf 9371900862525073948744) (lf 14563844233) (lf 14563844233)) (lf 44535388921925) (lf 1728691) (lf 1035951066443415563)) (node (node (lf 125905692565667) (lf 8412724223781565628506) (lf 125905692565667) (lf 125905692565667)) (lf 14564352151) (lf 3195139) (lf 1117009263874179112)) (node (node (lf 1369121227708629008) (lf 7453178242589612261398) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 14832804045) (lf 3424567) (lf 954857686116761644)))) (node (node (node (node (lf 286731) (lf 1116987273641803820) (lf 286731) (lf 286731)) (node (lf 9076653868811560468630) (lf 792723701350400036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 3260743)) (node (node (lf 3288473613) (lf 8486421113790339317824) (lf 3288473613) (lf 3288473613)) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3506553)) (node (node (lf 12684894349) (lf 1144024264971468872) (lf 12684894349) (lf 12684894349)) (lf 6375989323) (lf 16577781943) (lf 1035922479140667432)) (node (node (lf 57727112241161) (lf 9372063005305799114848) (lf 57727112241161) (lf 57727112241161)) (lf 1549291054346960968) (lf 3211535) (lf 136347495776296))) (node (node (node (lf 1409392645) (lf 8486403093894271664182) (lf 1409392645) (lf 1409392645)) (node (lf 4362592287) (lf 855785095679164458) (lf 4362592287) (lf 4362592287)) (lf 7181475939) (lf 3342675)) (node (node (lf 12013723795) (lf 8486511185782886891584) (lf 12013723795) (lf 12013723795)) (lf 44535120437257) (lf 1957999) (lf 3539327)) (node (node (lf 6375596059) (lf 1008918473831350348) (lf 6375596059) (lf 6375596059)) (lf 1745107) (lf 2105595) (lf 981890277923356712)) (node (node (lf 59926403964941) (lf 138001460822078) (lf 59926403964941) (lf 59926403964941)) (lf 52233044189211) (lf 3244315) (lf 8043645201829859950636))) (node (node (node (lf 188423) (lf 954863183674900534) (lf 188423) (lf 188423)) (node (lf 1597507) (lf 972886383511928902) (lf 1597507) (lf 1597507)) (lf 13134568226422339960868) (lf 3408225)) (node (node (lf 12282159251) (lf 8265060189303468556360) (lf 12282159251) (lf 12282159251)) (lf 1663051) (lf 203417570787410) (lf 1117002666804314123)) (node (node (lf 12013838499) (lf 1008922871877861460) (lf 12013838499) (lf 12013838499)) (lf 48933972254741) (lf 9408965512754617893054) (lf 954875276826345512)) (node (node (lf 1450151) (lf 891787499989942280) (lf 1450151) (lf 1450151)) (lf 6241869909) (lf 3440941) (lf 7822338316140471222316))) (node (node (node (lf 81000834017446539126980612) (lf 9150620988537844842550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97926090784102505085681668) (lf 972888577166475338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 127008828350631) (lf 3539307)) (node (node (lf 14564139169) (lf 981894677043822664) (lf 14564139169) (lf 14564139169)) (lf 42336231399437) (lf 2007253) (lf 1117018059967332363)) (node (node (lf 125355399856260) (lf 1026940568922259546) (lf 125355399856260) (lf 125355399856260)) (lf 16577667271) (lf 3318163) (lf 1035947767908483112)) (node (node (lf 12282388643) (lf 6272640667264605274138) (lf 12282388643) (lf 12282388643)) (lf 69825498701915) (lf 3440955) (lf 8412697176895033917484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284278442500816950) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711688377) (lf 828755801064947750) (lf 16711688377) (lf 16711688377)) (lf 12986944728738600517712) (lf 3162443)) (node (node (lf 5435957257) (lf 8043735284817523802176) (lf 5435957257) (lf 5435957257)) (lf 15503777987) (lf 59930565173291) (lf 3375485)) (node (node (lf 846764701211852940) (lf 8412670172889455689804) (lf 846764701211852940) (lf 846764701211852940)) (lf 7449862223) (lf 1693419988264484952) (lf 864791188308672552)) (node (node (lf 57727649128457) (lf 1144039658134257764) (lf 57727649128457) (lf 57727649128457)) (lf 16711885013) (lf 3326223) (lf 7379517379178834346028))) (node (node (node (lf 4630814725) (lf 7822338321638029361206) (lf 4630814725) (lf 4630814725)) (node (lf 12953575607) (lf 972870984980430890) (lf 12953575607) (lf 12953575607)) (lf 15369789603) (lf 3490133)) (node (node (lf 1243039678052057092) (lf 8486529200181396406336) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 48933703852041) (lf 1958119) (lf 954857684640038919)) (node (node (lf 1318945) (lf 9150611993433217990732) (lf 1318945) (lf 1318945)) (lf 1794259) (lf 1810621) (lf 105560230330408)) (node (node (lf 11068532857727317475340) (lf 738665112659066888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 50033349713947) (lf 3277089) (lf 864785693569187884))) (node (node (node (lf 9740205138888510980100) (lf 8412697182392592056374) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 5033746499) (lf 111063023288394) (lf 5033746499) (lf 5033746499)) (lf 1099004218327990436) (lf 3375461)) (node (node (lf 14563860629) (lf 9150503904843137646664) (lf 14563860629) (lf 14563860629)) (lf 99740291233317385788735498) (lf 2007251) (lf 1144026463994478603)) (node (node (lf 3020202019) (lf 1026937270387376212) (lf 3020202019) (lf 3020202019)) (lf 12544200348022960848916) (lf 17249067201) (lf 112157300195368)) (node (node (lf 1564843) (lf 6272586616372495335436) (lf 1564843) (lf 1564843)) (lf 6241820749) (lf 3211569) (lf 8486421102795223040044))) (node (node (node (lf 13758472325) (lf 9372062982216054931510) (lf 13758472325) (lf 13758472325)) (lf 125908377182403) (lf 1071983720075411622) (lf 3482023)) (node (node (lf 972878684649324680) (lf 8486511190180933402696) (lf 972878684649324680) (lf 972878684649324680)) (lf 100344827939109294114897932) (lf 8121147447) (lf 1117019159478976523)) (node (node (lf 56628540153895) (lf 9371981937213971415130) (lf 56628540153895) (lf 56628540153895)) (lf 14966907031) (lf 3383707) (lf 1026943867054456872)) (node (node (lf 2523156) (lf 7231889373497756303386) (lf 2523156) (lf 2523156)) (lf 12913288357382577569822) (lf 3375425) (lf 9371927868729675431980)))) (node (node (node (node (lf 1335443) (lf 8486367065097252634678) (lf 1335443) (lf 1335443)) (node (lf 21072691226) (lf 882806693175001126) (lf 21072691226) (lf 21072691226)) (lf 1153045214564942040) (lf 3457357)) (node (node (lf 1543675923) (lf 954868681233039424) (lf 1543675923) (lf 1543675923)) (lf 48933166964805) (lf 13355929156955920744490) (lf 3473789)) (node (node (lf 990895282450497676) (lf 9371900864724097204300) (lf 990895282450497676) (lf 990895282450497676)) (lf 101553310987325458780586000) (lf 1153058410315284696) (lf 1026920777309929512)) (node (node (lf 7181017131) (lf 1144050653250650218) (lf 7181017131) (lf 7181017131)) (lf 1843417) (lf 3277077) (lf 8264961094718503436332))) (node (node (node (lf 13221568645) (lf 8486421108292781178934) (lf 13221568645) (lf 13221568645)) (node (lf 139650863194294) (lf 972874283515314224) (lf 139650863194294) (lf 139650863194294)) (lf 57731139264549) (lf 3277145)) (node (node (lf 1745045) (lf 1035933474525855808) (lf 1745045) (lf 1745045)) (lf 119310502125765) (lf 2097390) (lf 1144008871808172039)) (node (node (lf 1843361) (lf 1144026463994724428) (lf 1843361) (lf 1843361)) (lf 14698569875) (lf 1720444884563640414) (lf 954873077803057192)) (node (node (lf 95119232770189) (lf 828759097586614280) (lf 95119232770189) (lf 95119232770189)) (lf 12765561280206010400794) (lf 3227943) (lf 7822320301741961707564))) (node (node (node (lf 13422895236) (lf 8486511180285328752694) (lf 13422895236) (lf 13422895236)) (node (lf 15235326147) (lf 118759604682840) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 3506533)) (node (node (lf 14563860617) (lf 8412670170690432434248) (lf 14563860617) (lf 14563860617)) (lf 14631403723) (lf 2056419) (lf 1144030862041055243)) (node (node (lf 6778331173) (lf 9371981933915436531796) (lf 6778331173) (lf 6778331173)) (lf 9002984002601856041108) (lf 2105569) (lf 1008922871206674472)) (node (node (lf 1958079) (lf 855785093665898508) (lf 1958079) (lf 1958079)) (lf 1810651) (lf 3473717) (lf 8043735273822407524396))) (node (node (node (lf 253969) (lf 8412616123096857378880) (lf 253969) (lf 253969)) (lf 125907571875973) (lf 66527500755045) (lf 3473779)) (node (node (lf 10404368998033136959498) (lf 8486529204579442917448) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 120960038027404) (lf 17114800375) (lf 1144050653250650123)) (node (node (lf 127005875298467) (lf 8486529217773582450784) (lf 127005875298467) (lf 127005875298467)) (lf 1108004269683425430) (lf 3260681) (lf 1144037459110920232)) (node (node (lf 1396180759832092694) (lf 7453277323980437848090) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 17114587355) (lf 3547567) (lf 9150593961442522431532))))) (node (node (node (node (node (lf 155653) (lf 1035922479409578028) (lf 155653) (lf 155653)) (node (lf 9076653869361651925158) (lf 828753601907441700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690051105) (lf 3162439)) (node (node (lf 9961593097067841011718) (lf 8043699256020504772672) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 8412670172895966150788) (lf 57731273269289) (lf 3424633)) (node (node (lf 12684894363) (lf 9150620998433449492552) (lf 12684894363) (lf 12684894363)) (lf 6376005711) (lf 2089207) (lf 954857684640038952)) (node (node (lf 57727112241189) (lf 9371981940512506298464) (lf 57727112241189) (lf 57727112241189)) (lf 66526963769429) (lf 3260685) (lf 126450951569448))) (node (node (node (lf 872488965) (lf 8043681236124437119030) (lf 872488965) (lf 872488965)) (node (lf 1548461) (lf 999900283486847014) (lf 1548461) (lf 1548461)) (lf 1153045214430691488) (lf 3293521)) (node (node (lf 10403094675) (lf 981890278997311552) (lf 10403094675) (lf 10403094675)) (lf 48933166964745) (lf 7315693645) (lf 3408255)) (node (node (lf 6375612447) (lf 9371927886321861476428) (lf 6375612447) (lf 6375612447)) (lf 6107603027) (lf 2056411) (lf 900825483422728232)) (node (node (lf 26941055131661) (lf 138001058676774) (lf 26941055131661) (lf 26941055131661)) (lf 15101272277) (lf 3277079) (lf 7379562415175108132908))) (node (node (node (lf 13221666949) (lf 8265096208204882935862) (lf 13221666949) (lf 13221666949)) (node (lf 9445602264933595545760) (lf 999903583229689918) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13134568226422340206628) (lf 3277151)) (node (node (lf 12282159251) (lf 9372062987713613070400) (lf 12282159251) (lf 12282159251)) (lf 972888033719779464) (lf 974947) (lf 1116998268757737483)) (node (node (lf 2886000675) (lf 9371927890719907987540) (lf 2886000675) (lf 2886000675)) (lf 46734814781461) (lf 9445881521099734106334) (lf 109958276907048)) (node (node (lf 846771849111306380) (lf 101164197412872) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224362949183415074970) (lf 3195179) (lf 900814490588217388))) (node (node (node (lf 1155085) (lf 9150611981338590085174) (lf 1155085) (lf 1155085)) (node (lf 55530505183301) (lf 972886377069412422) (lf 55530505183301) (lf 55530505183301)) (lf 108203214782563847118798886) (lf 3441003)) (node (node (lf 14564139157) (lf 8265123239698251857992) (lf 14564139157) (lf 14564139157)) (lf 59928820162635) (lf 9224480056518695862450) (lf 123152416636939)) (node (node (lf 125905692565637) (lf 8486511200076538052698) (lf 125905692565637) (lf 125905692565637)) (lf 14967054535) (lf 3227907) (lf 1144030862041055272)) (node (node (lf 1450157) (lf 828753600967917590) (lf 1450157) (lf 1450157)) (lf 1810645) (lf 3522871) (lf 9150539918246993887276)))) (node (node (node (node (lf 548875) (lf 1144008871808679980) (lf 548875) (lf 548875)) (node (lf 12953526455) (lf 855785095276511268) (lf 12953526455) (lf 12953526455)) (lf 53332555800657) (lf 3293511)) (node (node (lf 5435957261) (lf 918839884214009920) (lf 5435957261) (lf 5435957261)) (lf 12027736546106405347334) (lf 66527500509225) (lf 3539321)) (node (node (lf 14832377997) (lf 9372062992111659581512) (lf 14832377997) (lf 14832377997)) (lf 7449731147) (lf 2023607) (lf 94565113888808)) (node (node (lf 26940786647049) (lf 9150621013826612281444) (lf 26940786647049) (lf 26940786647049)) (lf 1549304248486494280) (lf 3244303) (lf 139646433312808))) (node (node (node (lf 4630618117) (lf 900819988146356278) (lf 4630618117) (lf 4630618117)) (node (lf 8523358271) (lf 972878685991010346) (lf 8523358271) (lf 8523358271)) (lf 7181492323) (lf 3391829)) (node (node (lf 14161240211) (lf 1008911876761583680) (lf 14161240211) (lf 14161240211)) (lf 48933166948361) (lf 69826438324327) (lf 125351036780555)) (node (node (lf 4228112407) (lf 9150593979034708475980) (lf 4228112407) (lf 4228112407)) (lf 14698586323) (lf 2105589) (lf 1008911876090232872)) (node (node (lf 26941055082509) (lf 6125057697579801018376) (lf 26941055082509) (lf 26941055082509)) (lf 51133398278171) (lf 3178785) (lf 8265006130714777223212))) (node (node (node (lf 319495) (lf 9150539923744552026166) (lf 319495) (lf 319495)) (node (lf 4765294659) (lf 108864000032838) (lf 4765294659) (lf 4765294659)) (lf 125909316706469) (lf 3440993)) (node (node (lf 10805764245) (lf 8412634141893413404744) (lf 10805764245) (lf 10805764245)) (lf 58829979623499) (lf 2023669) (lf 1035940071326973963)) (node (node (lf 15235063971) (lf 9150593983432754987092) (lf 15235063971) (lf 15235063971)) (lf 51132995510293) (lf 17249067257) (lf 1008918473160097832)) (node (node (lf 1564849) (lf 972852292208951304) (lf 1564849) (lf 1564849)) (lf 6241869901) (lf 3457325) (lf 8043699245025388494892))) (node (node (node (lf 9887797121270329483274) (lf 9371981917422762115126) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97926681115943860034904068) (lf 118754235842640) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 131407143297191) (lf 3285391)) (node (node (lf 828750302433935496) (lf 9150566955237920948296) (lf 828750302433935496) (lf 828750302433935496)) (lf 59928820162629) (lf 2023543) (lf 1144039658134208519)) (node (node (lf 1026915284114751620) (lf 9150612001129799385178) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14564253847) (lf 3326211) (lf 119853881704488)) (node (node (lf 12282388627) (lf 828753601236353050) (lf 12282388627) (lf 12282388627)) (lf 69825498701903) (lf 3473723) (lf 8486484153190006341676)))) (node (node (node (node (lf 1204357) (lf 8043645207327418089526) (lf 1204357) (lf 1204357)) (node (lf 136352328261814) (lf 828759099599880230) (lf 136352328261814) (lf 136352328261814)) (lf 12986944728738600517664) (lf 3195211)) (node (node (lf 3288604689) (lf 8265096213702441074752) (lf 3288604689) (lf 3288604689)) (lf 126457260597442) (lf 61030076604459) (lf 3391869)) (node (node (lf 990879889287708812) (lf 8486457149184428113996) (lf 990879889287708812) (lf 990879889287708812)) (lf 53331750412365) (lf 206716307161192) (lf 900819985864507432)) (node (node (lf 10920940892388331929636) (lf 9372063007504822370404) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1777877) (lf 3178773) (lf 7527091331768779194412))) (node (node (node (lf 9463472261) (lf 8043699250522946633782) (lf 9463472261) (lf 9463472261)) (node (lf 140200686117047) (lf 855785096081817648) (lf 140200686117047) (lf 140200686117047)) (lf 15504007363) (lf 3539285)) (node (node (lf 1220755) (lf 1026926275271098432) (lf 1220755) (lf 1220755)) (lf 57729796874249) (lf 2089199) (lf 1026915279751708679)) (node (node (lf 53330676293649) (lf 9371972922318135263308) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 1153058959936684220) (lf 1116998268757737512)) (node (node (lf 11068532859376786243596) (lf 6494001586253917896712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12765570287955625001034) (lf 3326241) (lf 9150449846254446313516))) (node (node (node (lf 79791760605864921497911300) (lf 981884781439172662) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 13356277955) (lf 122058139484240) (lf 13356277955) (lf 13356277955)) (lf 134155788124324) (lf 3391845)) (node (node (lf 10805764233) (lf 9371864833728054919240) (lf 10805764233) (lf 10805764233)) (lf 120410282221763) (lf 2023651) (lf 1035944469373550603)) (node (node (lf 6778298403) (lf 9150611997831264501844) (lf 6778298403) (lf 6778298403)) (lf 12544200349672429617172) (lf 2105593) (lf 1117004865827602472)) (node (node (lf 1958059) (lf 7453178237092054122508) (lf 1958059) (lf 1958059)) (lf 15101305051) (lf 3375413) (lf 918828889097732140))) (node (node (node (lf 13758734477) (lf 7822320312737077985344) (lf 13758734477) (lf 13758734477)) (lf 117111747322053) (lf 1108012517094375590) (lf 3359091)) (node (node (lf 972878685320429704) (lf 1008916274808094792) (lf 972878685320429704) (lf 972878685320429704)) (lf 112713566560397) (lf 8523800679) (lf 1144040757645852683)) (node (node (lf 10847144904496058220550) (lf 1117012562409242714) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1108007568621060294) (lf 3178761) (lf 1035951066443415592)) (node (node (lf 20669825044) (lf 7305676349792728727578) (lf 20669825044) (lf 20669825044)) (lf 15101321435) (lf 3408193) (lf 8412724198492798189612)))) (node (node (node (node (lf 1597587) (lf 864791191127326774) (lf 1597587) (lf 1597587)) (node (lf 172627486654490) (lf 891813892429758502) (lf 172627486654490) (lf 172627486654490)) (lf 1013431976714764448) (lf 3178833)) (node (node (lf 1812111379) (lf 9150539929242110165056) (lf 1812111379) (lf 1812111379)) (lf 48933703852103) (lf 13355938164155175485482) (lf 3506557)) (node (node (lf 990895282853150860) (lf 8265123241897275113548) (lf 990895282853150860) (lf 990895282853150860)) (lf 12396576851988690042896) (lf 1153058410315284664) (lf 1035927976698888232)) (node (node (lf 10994736873683535806474) (lf 1103475377529241626) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16711885001) (lf 3326229) (lf 8412535047308448284716))) (node (node (node (lf 10000375941) (lf 918834386655871030) (lf 10000375941) (lf 10000375941)) (node (lf 1581121) (lf 891817192172601406) (lf 1581121) (lf 1581121)) (lf 59930430971941) (lf 3359067)) (node (node (lf 14295408773) (lf 9150620994035402981440) (lf 14295408773) (lf 14295408773)) (lf 110514274869385) (lf 17181819056) (lf 1144008871808172043)) (node (node (lf 15101075617) (lf 9372062994310682837068) (lf 15101075617) (lf 15101075617)) (lf 1744981) (lf 1720444884563640382) (lf 981894675969933352)) (node (node (lf 97318390243469) (lf 792708308187611144) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066907) (lf 3260711) (lf 8043681230626878980140))) (node (node (node (lf 106507) (lf 1008906379203444790) (lf 106507) (lf 106507)) (node (lf 13624729795) (lf 1071975470918910040) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 3539301)) (node (node (lf 10805747849) (lf 8486457146985404858440) (lf 10805747849) (lf 10805747849)) (lf 119860459299010) (lf 2056403) (lf 1035947767908483083)) (node (node (lf 3020201989) (lf 1117009263874359380) (lf 3020201989) (lf 3020201989)) (lf 9003002017000365523092) (lf 2105537) (lf 1026937269984591912)) (node (node (lf 1450033) (lf 972854492306014220) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3522869) (lf 8265096202707324796972))) (node (node (node (lf 647185) (lf 900825485704495168) (lf 647185) (lf 647185)) (lf 125908377247941) (lf 57731273498697) (lf 3506547)) (node (node (lf 14698111123) (lf 1026930673317609544) (lf 14698111123) (lf 14698111123)) (lf 990904631520952460) (lf 16712130791) (lf 819749693805658152)) (node (node (lf 15503646887) (lf 1026943867457142880) (lf 15503646887) (lf 15503646887)) (lf 1108007568620961942) (lf 3326217) (lf 1035953265466703912)) (node (node (lf 1396180759362191382) (lf 855785094605422618) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 139653010940122) (lf 3178821) (lf 9371954890327439704108))))) (node (node (node (node (node (lf 548869) (lf 9150620983040286703660) (lf 548869) (lf 548869)) (node (lf 9076626847213796245654) (lf 747687705076613156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018385) (lf 3211591)) (node (node (lf 1140957193) (lf 8265060184905422045248) (lf 1140957193) (lf 1140957193)) (lf 1630279) (lf 66527500738633) (lf 3449251)) (node (node (lf 10403094669) (lf 9371981927318366765128) (lf 10403094669) (lf 10403094669)) (lf 7449747535) (lf 17114783927) (lf 1008900880973791272)) (node (node (lf 26940786663433) (lf 1117015860944126048) (lf 26940786663433) (lf 26940786663433)) (lf 66526426865737) (lf 3326221) (lf 1117019159478976552))) (node (node (node (lf 1409359877) (lf 8265042165009354391606) (lf 1409359877) (lf 1409359877)) (node (lf 1564735) (lf 101166210678822) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3342673)) (node (node (lf 12013707411) (lf 9150566950839874437184) (lf 12013707411) (lf 12013707411)) (lf 57729259986953) (lf 7315693613) (lf 3441023)) (node (node (lf 2080595991) (lf 8412724216084984234060) (lf 2080595991) (lf 2080595991)) (lf 5704933443) (lf 893021) (lf 918839882200645672)) (node (node (lf 59926672416811) (lf 134702926594110) (lf 59926672416811) (lf 59926672416811)) (lf 16711950553) (lf 3326231) (lf 7527136367765052981292))) (node (node (node (lf 13221798021) (lf 8412670160794827784246) (lf 13221798021) (lf 13221798021)) (node (lf 9445602264933595480224) (lf 104465953521726) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13134550210374361710628) (lf 3318163)) (node (node (lf 1237139) (lf 7822338331533634011208) (lf 1237139) (lf 1237139)) (lf 118760746303624) (lf 974931) (lf 1035937872303685643)) (node (node (lf 11208532131) (lf 8412724220483030745172) (lf 11208532131) (lf 11208532131)) (lf 51133264076869) (lf 9445881521099734106302) (lf 1117002666804314152)) (node (node (lf 846773498580074636) (lf 891787498379329544) (lf 846773498580074636) (lf 846773498580074636)) (lf 1810525) (lf 3326251) (lf 9150485875051465343020))) (node (node (node (lf 9887652990688889487364) (lf 9371972910223507357750) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 55531042054213) (lf 108858631127110) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526599) (lf 3457387)) (node (node (lf 12416458889) (lf 8412697192288196706376) (lf 12416458889) (lf 12416458889)) (lf 44535388921869) (lf 2040053) (lf 1117015860944044043)) (node (node (lf 94569074278532) (lf 9150593986731289870426) (lf 94569074278532) (lf 94569074278532)) (lf 16577716441) (lf 3252619) (lf 1008926169741606952)) (node (node (lf 1581233) (lf 855785094336987158) (lf 1581233) (lf 1581233)) (lf 1810637) (lf 3359035) (lf 9371900847131911159852)))) (node (node (node (node (lf 548883) (lf 9372062976718496792620) (lf 548883) (lf 548883)) (node (lf 136902151184567) (lf 101166076461092) (lf 136902151184567) (lf 136902151184567)) (lf 53332555800609) (lf 3342663)) (node (node (lf 2214731785) (lf 9150503900445091135552) (lf 2214731785) (lf 2214731785)) (lf 12027736546106338197510) (lf 61030211084363) (lf 3187075)) (node (node (lf 12684796045) (lf 8043735291414593568844) (lf 12684796045) (lf 12684796045)) (lf 6375989319) (lf 2039929) (lf 1116987273641295912)) (node (node (lf 57727649128485) (lf 9371981942711529554020) (lf 57727649128485) (lf 57727649128485)) (lf 15101272277) (lf 3260687) (lf 1144050653250650152))) (node (node (node (lf 2483200005) (lf 9150485880549023481910) (lf 2483200005) (lf 2483200005)) (node (lf 69823350956087) (lf 101166479114282) (lf 69823350956087) (lf 69823350956087)) (lf 15504023779) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 9150593972437638709312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57729259970569) (lf 1648378493627318350) (lf 126450682626059)) (node (node (lf 6375596055) (lf 9371954907919625748556) (lf 6375596055) (lf 6375596055)) (lf 14295916739) (lf 2105565) (lf 1026926274868150312)) (node (node (lf 59926672416805) (lf 6493992579054663139336) (lf 59926672416805) (lf 59926672416805)) (lf 51133398212635) (lf 3211553) (lf 8412580083304722071596))) (node (node (node (lf 581639) (lf 9371900852629469298742) (lf 581639) (lf 581639)) (node (lf 5033730115) (lf 1071965575314260038) (lf 5033730115) (lf 5033730115)) (lf 134155788370116) (lf 3490145)) (node (node (lf 10134659209) (lf 8486421118188385828936) (lf 10134659209) (lf 10134659209)) (lf 99739700883462732043010058) (lf 2056437) (lf 112157300195339)) (node (node (lf 1351717) (lf 9371954912317672259668) (lf 1351717) (lf 1351717)) (lf 12544200349672429731908) (lf 2105599) (lf 1026932871938015272)) (node (node (lf 1958065) (lf 74773770665992) (lf 1958065) (lf 1958065)) (lf 6510321749) (lf 3522861) (lf 8265060173910305767468))) (node (node (node (lf 9887797121270128132100) (lf 1116992771199942710) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 125907571876035) (lf 999917871512141912) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846534) (lf 3309935)) (node (node (lf 972865490509791368) (lf 9371927884122838220872) (lf 972865490509791368) (lf 972865490509791368)) (lf 44535388872717) (lf 8523817079) (lf 1144039658134208523)) (node (node (lf 125355869642884) (lf 9371972930014716657754) (lf 125355869642884) (lf 125355869642884)) (lf 16577667223) (lf 3449251) (lf 1117012562409111592)) (node (node (lf 100067571941522) (lf 7453232287984164061210) (lf 100067571941522) (lf 100067571941522)) (lf 69825498701855) (lf 3522875) (lf 981879283881033772)))) (node (node (node (node (lf 1335429) (lf 8265006136212335362102) (lf 1335429) (lf 1335429)) (node (lf 4228210715) (lf 792724800862027814) (lf 4228210715) (lf 4228210715)) (lf 12986944727638820388896) (lf 3244363)) (node (node (lf 5436088337) (lf 8412670166292385923136) (lf 5436088337) (lf 5436088337)) (lf 1646665) (lf 13355938164705535475786) (lf 3416479)) (node (node (lf 990895282853200020) (lf 954875278302806092) (lf 990895282853200020) (lf 990895282853200020)) (lf 53331750395977) (lf 206716307161176) (lf 954863182198259752)) (node (node (lf 10920940892388331913224) (lf 1117019159479009382) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15101272265) (lf 3195157) (lf 7822239236948668891180))) (node (node (node (lf 10000343173) (lf 8265060179407863906358) (lf 10000343173) (lf 10000343173)) (node (lf 17114341567) (lf 972878686393663536) (lf 17114341567) (lf 17114341567)) (lf 15504007331) (lf 3178841)) (node (node (lf 14295408787) (lf 9150611986836148224064) (lf 14295408787) (lf 14295408787)) (lf 57730333745161) (lf 17114718439) (lf 1035922479140667403)) (node (node (lf 1297089471455674384) (lf 9150621000632472748108) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1728659) (lf 2089087) (lf 1144019866924613672)) (node (node (lf 97318390292645) (lf 828753600028393480) (lf 97318390292645) (lf 97318390292645)) (lf 12765570287955625000986) (lf 3260709) (lf 9371810775139363586092))) (node (node (node (lf 9740205152083120300038) (lf 9150566945342316298294) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 13624713411) (lf 12348883024) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3424613)) (node (node (lf 12416458903) (lf 8043735289215570313288) (lf 12416458903) (lf 12416458903)) (lf 119860459299010) (lf 2023635) (lf 116555346771979)) (node (node (lf 3020234789) (lf 9371972926716181774420) (lf 3020234789) (lf 3020234789)) (lf 9003002018649834406084) (lf 17249018081) (lf 1144026463994478632)) (node (node (lf 1564839) (lf 7010501415318493364236) (lf 1564839) (lf 1564839)) (lf 14832853205) (lf 3391797) (lf 9150503889449974857772))) (node (node (node (lf 112161729912964) (lf 8043681241621995257920) (lf 112161729912964) (lf 112161729912964)) (lf 125907840344261) (lf 1108016365720617126) (lf 3391859)) (node (node (lf 972878685320413320) (lf 9150593976835685220424) (lf 972878685320413320) (lf 972878685320413320)) (lf 120960038027460) (lf 8523800631) (lf 136347495776267)) (node (node (lf 10847144912192706764806) (lf 1144034160576118874) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 999917878626533526) (lf 3211529) (lf 123152416636968)) (node (node (lf 1499191) (lf 7453250302382673575962) (lf 1499191) (lf 1499191)) (lf 140202833862875) (lf 3440961) (lf 8486511174787770613804)))) (node (node (node (node (lf 1597603) (lf 9150449851752004452406) (lf 1597603) (lf 1597603)) (node (lf 21072527386) (lf 909828290939273254) (lf 21072527386) (lf 21072527386)) (lf 9445746397716005191840) (lf 3211601)) (node (node (lf 5570207763) (lf 9371900858127027437632) (lf 5570207763) (lf 5570207763)) (lf 57729796874311) (lf 7315742821) (lf 3539325)) (node (node (lf 2214846491) (lf 8412697194487219961932) (lf 2214846491) (lf 2214846491)) (lf 12396644407632502292496) (lf 9445854497302812229816) (lf 100062672109608)) (node (node (lf 11544125602) (lf 1130496975964553252) (lf 11544125602) (lf 11544125602)) (lf 1777865) (lf 3162391) (lf 8486322023603420708908))) (node (node (node (lf 11074117765) (lf 9150503894947532996662) (lf 11074117765) (lf 11074117765)) (node (lf 175926223028272) (lf 909831590682116158) (lf 175926223028272) (lf 175926223028272)) (lf 57731139018789) (lf 3391835)) (node (node (lf 1237015) (lf 9371981922920320254016) (lf 1237015) (lf 1237015)) (lf 119310502125705) (lf 1949872) (lf 954868679756480523)) (node (node (lf 15101075617) (lf 8265123246295321624660) (lf 15101075617) (lf 15101075617)) (lf 48933972369429) (lf 1720444884563509310) (lf 1008916274136809512)) (node (node (lf 103915460010125) (lf 855785093397463048) (lf 103915460010125) (lf 103915460010125)) (lf 122610245001371) (lf 3309863) (lf 8265042159511796252716))) (node (node (node (lf 221195) (lf 9150593966940080570422) (lf 221195) (lf 221195)) (node (lf 15235375299) (lf 122058139566174) (lf 15235375299) (lf 15235375299)) (lf 57731273252903) (lf 3424615)) (node (node (lf 14563942549) (lf 954873079279550536) (lf 14563942549) (lf 14563942549)) (lf 14631395522) (lf 1859795) (lf 1117012562409111559)) (node (node (lf 6778363941) (lf 1144030862041235540) (lf 6778363941) (lf 6778363941)) (lf 14967054547) (lf 17248821441) (lf 1035944469373550632)) (node (node (lf 35737416605737) (lf 828753600833699860) (lf 35737416605737) (lf 35737416605737)) (lf 15101305037) (lf 3359031) (lf 8412670155297269645356))) (node (node (node (lf 253963) (lf 9150485886046581620800) (lf 253963) (lf 253963)) (lf 125907840311429) (lf 57731273498665) (lf 3252619)) (node (node (lf 14631002258) (lf 9150611991234194735176) (lf 14631002258) (lf 14631002258)) (lf 120960037978252) (lf 2040055) (lf 864785690750451752)) (node (node (lf 126456052375714) (lf 9150612004428334268512) (lf 126456052375714) (lf 126456052375714)) (lf 1108007568218308758) (lf 3178765) (lf 125351439925288)) (node (node (lf 101717107859607) (lf 7453376403172240179226) (lf 101717107859607) (lf 101717107859607)) (lf 1843297) (lf 3227973) (lf 1026915280154820652))))) (node (node (node (node (node (lf 155659) (lf 9371981911925203976236) (lf 155659) (lf 155659)) (node (lf 9076653869361651826838) (lf 828759099465662500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3227975)) (node (node (lf 2214731789) (lf 8412634137495366893632) (lf 2214731789) (lf 2214731789)) (lf 12027628456416746422278) (lf 66527500738601) (lf 3473785)) (node (node (lf 10805747853) (lf 1117002666804592712) (lf 10805747853) (lf 10805747853)) (lf 5302214727) (lf 2023655) (lf 1026915279751708712)) (node (node (lf 57727649128487) (lf 1144037459111002208) (lf 57727649128487) (lf 57727649128487)) (lf 66526963769417) (lf 3162383) (lf 1144040757645852712))) (node (node (node (lf 4630585349) (lf 8412616117599299239990) (lf 4630585349) (lf 4630585349)) (node (lf 4362592311) (lf 1071957877524906022) (lf 4362592311) (lf 4362592311)) (lf 6913040483) (lf 3277139)) (node (node (lf 10403111059) (lf 8412724209487914467392) (lf 10403111059) (lf 10403111059)) (lf 48933703852101) (lf 7315497005) (lf 3506559)) (node (node (lf 4228112411) (lf 8486511192379956658252) (lf 4228112411) (lf 4228112411)) (lf 12470404363979179180050) (lf 25502253148) (lf 954868679756480552)) (node (node (lf 59926403964965) (lf 138001461477438) (lf 59926403964965) (lf 59926403964965)) (lf 1794139) (lf 3162395) (lf 7822284272944942678060))) (node (node (node (lf 73735) (lf 8486457137089800208438) (lf 73735) (lf 73735)) (node (lf 9445602263833815416992) (lf 1071961177267748926) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13134568224772871192612) (lf 3342687)) (node (node (lf 1499287) (lf 8043699260418551283784) (lf 1499287) (lf 1499287)) (lf 118760746287240) (lf 811091) (lf 1117002666804314119)) (node (node (lf 11476967587) (lf 8486511196778003169364) (lf 11476967587) (lf 11476967587)) (lf 51133264076821) (lf 9445881521099733975230) (lf 1144024264971190312)) (node (node (lf 1450155) (lf 7969885227341442498568) (lf 1450155) (lf 1450155)) (lf 6510321755) (lf 3391789) (lf 9371846803936382615596))) (node (node (node (lf 9887797105876965343236) (lf 1035927976967716918) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 55531042086981) (lf 972886378143219782) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 3506539)) (node (node (lf 14563942537) (lf 8486484168583169130568) (lf 14563942537) (lf 14563942537)) (lf 59928551710789) (lf 2007269) (lf 1035953265466703883)) (node (node (lf 125355869642914) (lf 9371954915616207143002) (lf 125355869642914) (lf 125355869642914)) (lf 14967054487) (lf 3260675) (lf 1026940568519524392)) (node (node (lf 12953460909) (lf 7453223280784909303834) (lf 12953460909) (lf 12953460909)) (lf 1826911) (lf 3391803) (lf 8265123224305089069100)))) (node (node (node (node (lf 548899) (lf 7379562420672666271798) (lf 548899) (lf 548899)) (node (lf 16711622839) (lf 972867686445547556) (lf 16711622839) (lf 16711622839)) (lf 53332287299617) (lf 3457353)) (node (node (lf 3288473609) (lf 9371864829330008408128) (lf 3288473609) (lf 3288473609)) (lf 15503794375) (lf 61030211084331) (lf 3219847)) (node (node (lf 14832279693) (lf 8265096220299510841420) (lf 14832279693) (lf 14832279693)) (lf 7449731143) (lf 66528440295513) (lf 1144008871808172072)) (node (node (lf 57727112224777) (lf 1117018059967381604) (lf 57727112224777) (lf 57727112224777)) (lf 14564368585) (lf 3293455) (lf 7084369473998944649260))) (node (node (node (lf 4630683653) (lf 9371846809433940754486) (lf 4630683653) (lf 4630683653)) (node (lf 8523341879) (lf 909820590197129258) (lf 8523341879) (lf 8523341879)) (lf 15369789635) (lf 3473749)) (node (node (lf 1220629) (lf 9371954901322555981888) (lf 1220629) (lf 1220629)) (lf 57730333810761) (lf 17114718439) (lf 136347495235595)) (node (node (lf 6375858207) (lf 1026932872340865100) (lf 6375858207) (lf 6375858207)) (lf 14295916691) (lf 2105533) (lf 1035933474257109032)) (node (node (lf 11068532859376786292772) (lf 828752500516749320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 52232909840411) (lf 3244321) (lf 8486367059599694495788))) (node (node (node (lf 9740061023700435124228) (lf 8265123229802647207990) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 5570601027) (lf 972888582535184458) (lf 5570601027) (lf 5570601027)) (lf 134155788370084) (lf 3514795)) (node (node (lf 12416376981) (lf 918844282260521032) (lf 12416376981) (lf 12416376981)) (lf 99740291179273090748661770) (lf 2007267) (lf 1117004865827602443)) (node (node (lf 55528088969251) (lf 8486529211176512684116) (lf 55528088969251) (lf 55528088969251)) (lf 12544200349672429731860) (lf 17249067233) (lf 1035940071326973992)) (node (node (lf 1400999) (lf 972852293282758664) (lf 1400999) (lf 1400999)) (lf 6510321741) (lf 3178801) (lf 8412634126500250615852))) (node (node (node (lf 11610988677) (lf 1144014369366818870) (lf 11610988677) (lf 11610988677)) (node (lf 125907840311491) (lf 1071975465952804952) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720846502) (lf 3342703)) (node (node (lf 972878685320429716) (lf 8412724213885960978504) (lf 972878685320429716) (lf 972878685320429716)) (lf 100344827939109294114947140) (lf 8121147495) (lf 126450951569419)) (node (node (lf 1368103) (lf 9150621008329054142554) (lf 1368103) (lf 1368103)) (lf 14161600663) (lf 3547567) (lf 1144034160575987752)) (node (node (lf 2523172) (lf 828755800259641370) (lf 2523172) (lf 2523172)) (lf 12913153249393756454942) (lf 3350935) (lf 9150566939844758159404)))) (node (node (node (node (lf 1597573) (lf 8412580088802280210486) (lf 1597573) (lf 1597573)) (node (lf 21072691242) (lf 855785095410728998) (lf 21072691242) (lf 21072691242)) (lf 141302345490593) (lf 3293515)) (node (node (lf 5436219409) (lf 8486457142587358347328) (lf 5436219409) (lf 5436219409)) (lf 44535120453701) (lf 13355938164705535475754) (lf 3441021)) (node (node (lf 990895282853200012) (lf 9150539935839179931724) (lf 990895282853200012) (lf 990895282853200012)) (lf 53331750363153) (lf 206716307046488) (lf 1008906378532012072)) (node (node (lf 1400875) (lf 9372063008604333998182) (lf 1400875) (lf 1400875)) (lf 16711950553) (lf 3227925) (lf 8043600165833586163756))) (node (node (node (lf 11074084997) (lf 8412634131997808754742) (lf 11074084997) (lf 11074084997)) (node (lf 17114325175) (lf 101166881767472) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3227993)) (node (node (lf 14295408787) (lf 9371972915721065496640) (lf 14295408787) (lf 14295408787)) (lf 99135754527523827993837576) (lf 17248936113) (lf 1116987273641295883)) (node (node (lf 1581217) (lf 1117004865827848268) (lf 1581217) (lf 1581217)) (lf 14698569923) (lf 69826438225983) (lf 918844280247222312)) (node (node (lf 97318390292621) (lf 747672311913824264) (lf 97318390292621) (lf 97318390292621)) (lf 12765570287955624935450) (lf 3211559) (lf 7527172396562072010796))) (node (node (node (lf 13490004101) (lf 8412724203990356328502) (lf 13490004101) (lf 13490004101)) (node (lf 14161584323) (lf 130854232637520) (lf 14161584323) (lf 14161584323)) (lf 65428391796839) (lf 3457381)) (node (node (lf 12416376969) (lf 8265096218100487585864) (lf 12416376969) (lf 12416376969)) (lf 13691871426) (lf 2023603) (lf 1117009263874179083)) (node (node (lf 55528357437477) (lf 9150621005030519259220) (lf 55528357437477) (lf 55528357437477)) (lf 9003002018649834406036) (lf 17249018049) (lf 981901273039798312)) (node (node (lf 1958055) (lf 828753600296828940) (lf 1958055) (lf 1958055)) (lf 14832853197) (lf 3424565) (lf 9371864818334892130348))) (node (node (node (lf 139275) (lf 8265042170506912530496) (lf 139275) (lf 139275)) (lf 125908377215173) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 1269787) (lf 9371954905720602493000) (lf 1269787) (lf 1269787)) (lf 112713499443340) (lf 7986798647) (lf 139646433312779)) (node (node (lf 10847144912192639614982) (lf 9372063002007264231514) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1108007568621060246) (lf 3227913) (lf 1117015860944044072)) (node (node (lf 1396180759832092710) (lf 765696604417376282) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 17114603743) (lf 3522881) (lf 1008900881645305900)))) (node (node (node (node (lf 106663500726404) (lf 7527172402059630149686) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953559213) (lf 101166210482214) (lf 12953559213) (lf 12953559213)) (lf 1153045214564941984) (lf 3244369)) (node (node (lf 1812127763) (lf 8265123235300205346880) (lf 1812127763) (lf 1812127763)) (lf 44535120453641) (lf 7315742797) (lf 3359103)) (node (node (lf 2214846487) (lf 981896876067078220) (lf 2214846487) (lf 2214846487)) (lf 12396644407632502259728) (lf 1121531563521802424) (lf 1116992771199516712)) (node (node (lf 1417261) (lf 138001058660388) (lf 1417261) (lf 1417261)) (lf 2040025) (lf 3211543) (lf 819749697295401004))) (node (node (node (lf 13221601413) (lf 9371864823832450269238) (lf 13221601413) (lf 13221601413)) (node (lf 175926223028256) (lf 104465953325118) (lf 175926223028256) (lf 175926223028256)) (lf 59930162274341) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 1116998268758081600) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 119310502109321) (lf 17181819056) (lf 1008911876090232843)) (node (node (lf 2617548835) (lf 8412697198885266473044) (lf 2617548835) (lf 2617548835)) (lf 51132995625029) (lf 1720444884026638398) (lf 1026930672914726952)) (node (node (lf 846773498580123812) (lf 891813890416492552) (lf 846773498580123812) (lf 846773498580123812)) (lf 9224371956933029675210) (lf 3326247) (lf 8412616112101741101100))) (node (node (node (lf 352267) (lf 9371954895824997842998) (lf 352267) (lf 352267)) (node (lf 1613893) (lf 130854232637544) (lf 1613893) (lf 1613893)) (lf 65428391780423) (lf 3359083)) (node (node (lf 12416360585) (lf 9150539933640156676168) (lf 12416360585) (lf 12416360585)) (lf 1679437) (lf 1859763) (lf 1117012562409111563)) (node (node (lf 88255274378863047984037892) (lf 9372062998708729348180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14564352199) (lf 3187075) (lf 116555346772008)) (node (node (lf 35737416572945) (lf 6272586621870053474326) (lf 35737416572945) (lf 35737416572945)) (lf 1843421) (lf 3408183) (lf 8486457131592242069548))) (node (node (node (lf 647179) (lf 9371846814931498893376) (lf 647179) (lf 647179)) (lf 7822338331541218279556) (lf 66527500755017) (lf 3375481)) (node (node (lf 10805797013) (lf 9371972920119112007752) (lf 10805797013) (lf 10805797013)) (lf 5436465227) (lf 16712130743) (lf 900814488306286632)) (node (node (lf 26940786663461) (lf 9371972933313251541088) (lf 26940786663461) (lf 26940786663461)) (lf 1777753) (lf 3195149) (lf 1117018059967332392)) (node (node (lf 100617327796375) (lf 828753601639006240) (lf 100617327796375) (lf 100617327796375)) (lf 53332690051161) (lf 3260741) (lf 9150611975841031946284))))))
set_option maxRecDepth 524288 in
private def p20840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ee349864d082102fe2dd85a3017d081e28582088403080426b820680cb008c032467b82522b520b6c04b02d905d602581748cef0244591458b8606162a338c05b162119be2728a988a3f139428f40c1823e0302186c301061901a602d80688cdb0ac44e44051808e014202ac04700a901b602d806c8337017c0cd40f980ba03e2144c04d0511019602d8064859f01841674287809a0a1a146c04d05190a2e026828a82ef012c0bb4173809605ca05fc049017d0b3603082cc80cf016c033406b80b601aa168c06105a10e6e272839a8ccb1a1433b465d8d0a19722f0c6850bc1195634286548c9f1a5433d45c78d2a171a2b1c67d0ac518de33e86368b2f19f42cb46118d1a2c622fcc68d0c2117de2fc85f68bdb17e42f645db8bf2176a2e6c5f90b991936327864c8c7f193c31f46318c9e18c232fc6710cc9186633886188c1f19c430746578ce2195a313c6a10c4d17be350865e864f17bc193466b8bde19ba323c5ef0c8d18962f786248c0317bc30046458c8a19b22b5c66b0ad5190e33586428c7319ac31c45b18cd616c22b0c68f0ac1149e34e85268d271a6c293467b8d26149a33cc6990a4d19ce34b8526899319ec26446298cf21322313c67309910c9e31483268ad7189c19340118ad600422b3c5670021158e2b180108ac315840084ac589fa2b122f1c5210bc5113e273844e8a9314842a445458a4215122a1c5210a85151e290854686af13a41ab43c18a460f021e1c52307850efe29183be88a7139c229445189ce11421acc4e906b10d56274835486b713a41ad451b89ca146a28ec4e50a392cde27d8518966b153c2994b338bb2172e33885ca966315642604113843e06fa088c1130a6204421cdc39b15312cbe1fd83310785169e34685a68b1b0a3c1bc408381061634335864307dd2cb601b805887630ec41d68a829657163404145998cd6166258fc6030ae5161e0418b1f0b0d05d60ba808296531814309c68f0c252b1e5638aea964f148c16e4ac7839a2b1a592c61b063d2c8e154831896430b7c18d4069804601a2186c047053e0a22029c08f061a11740294b1f8d1a186c18d45918b22020a060c04701812c762bb861e80a70644152804700a52c6e03181169633161c041416d82da05ca33ac6950cea13222c5c409063d070e03981c282eb162c0ba45a98b4216a22c4c011010616242b041b5828e06d22fec67d0bf92c5e0b38169028e0702306c5ef0c192c560e684b896272c0c12041b5836a0672588c047010a01940288b0f8aee1602586caf716171a042eac6950ba92c26115823c899b1364266844e8bcf1a542f34b078b4216ba582c6250bde1612581c6830be92c062898aff8a4e1a0434a86928b8319c42e04afd851e0df257dc13704852be609c842295ef13b4289463d8d2a18f257ac1db156712a425d45e595661792579c23f15e617ca341c6850d0518ae34a862a95e71a542f3821895e30e6420e4ab7847a2adc2f24aef845e086234fc6a10d3e2afa2cac5950d1e15d2576c14502c92bae29484c08b87066c04185890b852ba62d785778cfa15da573c04901812b960f78aab04312b8635085e495bb07bc2e8cabd0a2507862e185d103c117562ea81ee8aff1a3c2bf45cf8b9e0782541c4c90a4e2a0c33946078ae214f22dcc571157d162e57085b88acb020c03385870d1a15f22afc58b0105014e04185870b16157c2b285730c0e2b740294ae38cfa181a2e8c68f0ba1168633e85a095c319f42c54add800a0a222cec68d0b392b560248adc809f013c0418ad50ae5180e34686028b131a3c2c44adf8b5604d256ec09f15b7020c2c585650b42030256cc5ad0b7b1a3c2ca45698ad216f2330c6a30b1f1a54330416d8b7a020c2b4858e82cf059c00a816c95af029c07e45cf8106173c56ac68d0b0d2b4e276853b15a329dc2884acf802e2b3600e8164959713cc564c53b0ae31a7c2b886918d22149a53dc4ed14f52b1e29484b88bc71534257854484e713a413983e106a915be2b785e295572aac2f24ac589d20e4428e4ac384be0bf2560c4ef08fe144255fc4ed0a792a9e55385e4957b1a0455dc6950ba915b6341856d0bea08f228cc4e50aa6146255cc4e5041e154c28e4ab78ae217c255ac4f50a792ace2b885f1047d177635085dc9563104431586950c912abe274832907260f8c05c83568baf175c11f856d0be92ab634f8aab8d42174a554c1f11537149c54d85d68cef19dc264462d8d0a18b231dc6a10c752a9e350867e954b139428c4a8b8d0a175a267c4d9099e2a2a551c2210a65192e34186850c951136273844c954313d411681f69397004c00d827e938f096c16a49c584b60b72150c2a113960a744e342a19392273415089c48a3f13f428f49c9855e0a6c4e44001800a000c000830105360a1c0608a9f8c12168e33585a2953b149c32a8a9b8d0a1a5a0a5c1490296138a54cc4fd0a312a5e25c8a95839a1302549c3dd05f12a4626984dd06ed0dee1ee82fc86eb0dec26a8374951f149c11e86930d2a17ca546c3e5044614ca545c22115130f942994a8787960b2c24f8a858766149c31d8a838d421a42540c6810ca71a543294a7f8796129c0d785270b9619c434c4a7d87ba14ca53dc51314f314ec53bc67f14eb1a8434f4a7388e6075c236432f89e21452196c32d065e007a538c227042d) (ReplayFast.packedGroup 6 0x157c0038ae6989f10a424e8442989b10b422749bb89ba134c1bc49b7937626da23acabb03e511c623a84d308e1312e2768538989301cc17e4abf84562afa166c25105992b560928ad4988f05640f74c4597e6145a621c15d094a1122620c55b154530fe1e68412979708445e54c3d878e181a61dc5730c060a1a5b5cb6b00cd147627f820d0a3930e65f781ee986f0e7c28cc4fd0a3102fe05f8176986b08b455a823d186717dc35449bb82fe26ea5dbc223176d26b60c389ac98630f642994a07830a06045034c2f885a11ca14cc5790c120a7c143800500a1092e1258299050d30b61798c2b84aa0b52614c5050a890eee1dd80fc8c2f0b3c25686450c2d19ae1de89c68b8b049404f85a88337066c2e2866b0959309e5bd8516984b19e432f84948bdf17bc2e94c2381ee0862610c4af0a02150a60fc50b09c5098e2518262983b099460dc4290881305e063850b17ea305a5eec4c517b930661ef841e982f0cc41df8bb106f9098e13184850881305624a86610a71304e2768510982310b42264b97889e11340228b9685e319e430c82f0981f142c1b94c0d844601cc0e04c0b84da09e400f4c0987461ab2603ca11143a124c5134c0582e22892601c42d051e11ca600c42b1505178e28085e297ff08942a24bfd879a08bc5944bfb8ab612ea5fcc4271505132626486318c620d325fbc3e505f12fd61ce837697e71a0455d81f097e307c42ed868b0a292fbe32b85d897db02bc08c4beb8a0e1632365c3db0d952fa654581ee97cf08bc53d4be582aa2f8e54d81ee97c310a42214bdf871a108a1a7c323069d2f761a78bdb83e22f662ed863297af197c2f54bd58cf2195c22046db8db6125a2b7c4f103f214542b7868a961f0fdc20e406980460144587806897a717542f94bd1815e07c25e7c6650d492f3610f81e7048d1b9e373834c979713f428ec39f0aae14725e4c03f00e92f1e3ad874904c61ce2565c4a109562b2a594c4a103321a44570821685a30c1c128828d16520b425e2c4f30a751a7e34f867e95032a0428944478852111a5e1caff065d2c7e58f82869783008c1728066977f0ebc1664b658afe019a588c02f1621165e2cb80b095b7042c5b2459585560d24028859501610c3e0248ada85130c3c22c8288977b0e341ca827e97772a2c2fa4bb9845e0cbc53b853c976f0f94039811a976b04c42094bb3884e110a1d2c3a507be1072379c3db0a651bc61ed83548a832ecc2a086f10aa61bca5d9c541073e1bc25d5c4e517552ec612d8292975f19543314bad80e607125d5c5530a652ea601f82f3172f095413f46f38a8219bc37846ef8bb607ba373c6310d251b161f483c708251ab61ea832b06ad150637786810a821bcc57b86c50d5a1b9a377c6c50dce163c3778b73893a2dca370c62b0ca61104263834c8d970ca41c68356843708ac10d46c5973a1b2c36285410de613b45d486e1070e1452369c0c70a160df2365c5410de613b43658ba90dc22e5c2a086f309da14541c186d304ee0d66194835897530f7c5d48139174d2ea62a086f309da1b2a5d3c55908452e9611681f8974719e432f849884af1374227844d008a095c13f4ba186520d5a5cfc0c515211ab624386ac973b1a045cdc5e716fd2e6613d8450972f02bc5cacb7f172717a454581f0972315642994b8f87ce0f025c6c431003d2e2e29784b8876f0fa41db4b8989da14525c3c6810a2915062a68540970b10c4217801e97070cc41e045418a8219063208b818bda2dfe02e805f04391ad625985428a831ad437083f70a822de22b4c3c90ad1150611286b50dc20fdc02e805f0966150c265854104352df628a8b7b960608fa365c37f0a291b0605c83568a831ad437086cb0a42179c2f982250a8214cc25d822103b608f43604b798a06151a36dc65f0cf11b2e02e8061078a0f4c1ed86da8d6b1ad45bc83e50d96127c37746db8db615a436946b596f21ad4373849d0ddd1ad65bc852109ce14cc11186b509421bba5bcc52100ba016c02f8b7b078a0f3436984e90a66088c35a821d16f217aa5bdc05d00be2dda5bcc5cb036205543564b778d222b8410e4b7595fe14425b9c06100be182a5b8caff0a292dbe34185148c1710a424c456986460ee22a4c5030a9105ce025860b15c615a42af800902e52db6009816486f70b6416e825506f52dae2bf860496cf16742be4b1f963e0142210c331077d106e210852d08350d865b380f506c20efa5b4c4e30296007c217816a96cf0d9c07a41e1834207825b2c1090a652d8e1fb841896c30ca41aa4b5f8a06153c1fb854696bb008c15482ed00a22d6e587806696b30ac4028857b0c4a0c7a5abc3c70ce52d562a8854496a70f842994273871e0ca41394b51881e0c625a7c24b050d2d3622a82929697169c07c4b4983de2d1e5558216968b0bb40334b43826204425a0c59d0d392cfe0f78abb0be608f259ec40f02692cee57385a30acd06f60de85329673094c13f4b238b6204d2583c407026a2c1c5734a99812a2a6258cc1d909752c461a480b095bf14bc2604a99881e184456f45a995ce16a407c49c984960a22350c5030a851a76092809f15cd1a6e2fb85268d3309d4226469784ea133c22646958c760eca347c253050107860a081e103351a3629385f7047d096612c825709c51a162a7850307ee150a33ec59d15cd)) (q (ReplayFast.packedGroup 6 0xe1c470485d90ba0e044164da789e207da6d2c3cd079225926cfcd9f1125368e0ee823c9b432594191894a9b3f0e1c4394c05902a1cac60288a89b3b210c1c288249b370f3444fc3c9113d366601980ea86a70f341a94d9789da13c4277886a9b2b018c1784d9387c602e45e481189b2302c456c81349b1f139c63b4d8d8bb60f3c2934d8b84f6362612a82d69b0f361c24f84a10fad361e40584a7127136166c2849f09421f526c2c809094e24da6c1c7ed094e247a1adc32106b532d60578cb486b72f441ad4d81829a2b726bfc14b02c90ee607b83b89afb05540f7454b89de13c443344f98a9613e26bdc4ed09e221ba6bcc4ef16e9334e66985169aef0dfc0578ba09aeb0f3c1e3891c9ae705740ac87049ae3072425d4d6f8856262a6b6cd6d07960f1c4954d6d92ca0f3c4904d6b90aa229411689769ad305745f14d678a1210d42714d6582ba05643864c9b8ab6326a6b1cd63110a0f2c44f4d63878e0f3c4414d61924a0f2c4b04d5f890a1c8a3f4c4a10fd135763fd81550ef1356e27789829ab30e4c1ab4d3582aa1dc2649c507192530ce24e8d34827f024c09f440d845a356420683ff047e30cc55a4d59845a0cbc67b867f080629d455a492f92fe0f3c4994661895624bc3308bc49aaf250c1e589189aab127c24e89109aa721041e388429aa31f641e387da9a9f05540d7456d8ada144a540c49d1502306a68fc1db1a3d1966252864e8c6318c432c46fd82ba056437e4d4d87920f4448e4d4b953a306a6a4c38104ca0d326a3c3c907a2248a6a2c3df0831350e2778b709a8312ac27985389a7f0c8c3734b878cea2e1a69ec2670dc134ee1e483d1079a246a69cc3c9079a259a69bc38310ad34d625087ac9a6705543ad4d3182b21c3a697c3d10cf134b624a86630cbe2a2c3328679068207c262ac37f18a934ae27b8626971b114c227827d171934662548d189a5310940a6844e8cdf0e7c3374d2797620dca692cb0b065d348e198850b018e0dda690c50b018e2fd268fc131048134762428c1c89f313e42a14c258952309268dc01705ad342e2778d0a9a33076c25e4d1782ba07ba68ac471039212f263fc14d1899097624e8c7e802f007400b825c925f10ac25584948fa724bc25284a30fa524be3fe84a7125d31fe250849f0f9d097612e825518fd344e0ed81be97e3127c24e888697bb2f745f84d1182fe08f2687c49f093a2492686c49f093a24c255ecabd0a21342e23c85129a13096c16b4d07893a193a682c3231909340e27684f313153406214849d184933ee2908cfa99ff122c23f877a99fb2af428b4cfb8a06138a67cc0ff08392de62a68b78997b089c65e4cf7845a32f267ac01b05b92fb607e8bec99e703dc10e4cf184ea3122677c37309ba322a305c49d0c1533b60638c9899d713d4116853a99d302bc07b811899cf097416e4ce58ab212e223bc50708ed321621584ef190932e621584f31971338e1158af719c32a9c10b4cbb99761a9266fc335003d3376063837491e70e0c1c288f299b709d46084cd99616145a66bc6810a2d335621684fb08d9334e23a868099a30cd4271466d818a0df2150c2a10cd9333e1f48c58999b26141f489729997025c2c34cc9917e22e440d8c050e61331e2ac841e86a70e0c1a9464b8c96145a662c21d155607ba661c1e3038932e665c849a8d3f1a7c28a449b885612ac24d4cc1808a0bf265fc5db03e12dbe5b785f497e72fcc1974cbd96f60cba65dc68315ed32e6332866297f7079c5fd4cb784fa0bf265ac14d03e532ce327868115ed32c61158ae4995f193c3408c12995b0e041c188fc99570e041c1890699531a042884ca786a62f640f94ba3893a10a45d14ca589da2dc2651caff0a2d31e60988c788c2f0c2c30b4bb989ea2ee2583c123160d0a660488298982f0cc460b4c0589023012650c08d02690a9624e82a4983b127460e43a582720e925a2c08b16892c3e2a78b0e876f0f1c1db4b5d81162d722c5c0950b1519c6011867098930f946244bcd8ab62f32223c49d088d327e1168ab498ab152c62a4c218a9a3082019c03300b10e3e1c78b60993b05740d84c9b8276306264cc39d06e92ece23e8157094a2eca0b4c019002605a25aac50316a9325e0a2817c840b13841024143828605da531c3f9170528b62a78546939b294452f849314590a96133844685430a94150466d854a273433689ce854b0a9453143bb84ce099439b40ab81560eea64ac32b0781324e2718259192310d400f4ad189da2b4429c4c8f877a0fea646c3df04462e42645c50708d9090e09b82210aa2090a644c4a30881321e2138479190b144c33a868099070f9408d4c8187920c8c1a64c7b87920c8c63d4c578a7229dc28a413f827e315a268c0af0d95132e26884cb06f931fe0b2845098fb0f9417d4c7b8c560d3263cc0af022131de2a6853298eb0b7c13f4c738b5e04d2638c11f18df02645734c6d824604d2635c12d15cd31a6356827e98bf0f8c62f4c6787ae0be2632c22b18b1318e014808700cd318626e835a98bf0ca41ad4c5d8d0e145a62dc19914e10a9615182a498b31a7c57b4c5782fe05b2378c3290de1315627c8aa48ba317440f8434f87920d3a152c29f054a29aa533c3e116c129965f98af694c7298c15882b314cd298e53182b514c9314e340862b06a531463048ae30b46) (q (ReplayFast.packedGroup 6 0x96610982591a8e1bec692870c81d700645978101020a03f41b080ea93cb0a4c26085590a5a14a44e0c44f171a137426984c994a219b2055c4a9007e097c2738a55089e05340b2801d02920a4c05589b90a16138c1908a3513ca384426484ed1b62145462b86810c56270464087e693cb27944de40ab965e02ac285814a94ab00fc26e842f08620a4c00f86d314a32cbc07d83fa9483365c5b8436d83d20db251bc7c50ff20e043f142e3900e0b8c51b8c65101212ac4024a379b961ec2171cad110121f5440285390ff2361421584f305c63052403c7fb101a201c6c38e271af128d61bf8cdc93cb13242768c570a2229ec340862b138208ac3d549c19b9e0fa41a687d88993202440287f90fc610ac2798dcf099126f6406880b190a201a4dcc331077d1bbe3fc83e90fdd18ee71089b880a7014c6c58ba88a7f29bc530853714d90db60f5801e80a72abc02942599386292c51b8a5d14aa289412c829f030a08943a28ad30e8d09664e18a51146e29145128047011e0184184812f1c39014e27382231c5a06ec12c81b902c201cc12b805284b32b1c5c840ed89da18ea029c03f04fe094c0a68033097a130425485290a5a096415080531b3e36a40768b2f06e613ac178caad065903b6080810501da03d4063821280a7053401982f10a7e0f9c6078239192e084c5108a2b1382296451a8a491482017c097805285e3238447b89090dde234a12cc4a9007e09fc12989cb029a00cc1bf82f11c060efc3698239192e084c0f6825909d60db47038b0b0a2a304c1158a451466285c51e89bd13ca28ec030812d00a5381e5218c570456304a701c37f09520f9c29fcc57155a14e629c853f09e608ac45d4c5789da315a377c3cd0d4f07bc24f8a9a85c71a9c3268a75079e1044171869085e3018c178837f04be018c37788f71306120c3bc46ef9c4e38a47138db10dde0d342628b0b0a290bc61bf825f05e2381a447c88f1c06230a178ce191c4e33641784e37898a0d32178c99905e2242a71ac431089d38ce117881c9c6322ac25588a8911f230c44788af11820f3c24f8b709c5b2abc7164e2f893e2212716c03f00e638ae13f842f089d35065688c59045e206c25588188ae3389445f88ad117622346a083cf093e15c2712ce2515ed295e52b8537147d38a64cc890b12760bc624f831505e1389e1e683cf1231389634085e704390bbe24f82ee9c47040405380ea9c43062c0bf89b49c3f2abc5d44e1d830a173a70dc21314b1384e4e18a37030a28921abc735117a120c43f432d845614ea05bc3e3065a007c05b83569827186460988ac9c2338443c6890b0906265a708cdb10dde32043b7848112e1314e28a8c531b6136a67098e111b51386666c893a90bb01cc5fb484b90ba212a6cfcd9f10fa226c1c088ac9b3f367c1c2838310ed384e485895f07022622708c385070623da704c22b15a5304e7088e0897cf384c60986810c5632045f388129c2f08ac10b49b99426281c4dc4e15845e2042709cbe71021384645283e91159383e0f582029a8f351c50981891371383608b80dd02310efe1ec83be968f07bc1158b469c172ab46754e09911a229444d8ab110f9381e66c8988815302a41bc4e0587063362701c4ef11792e461ef8b909aaf0ce41e04d47830e06444da4cbb9976312a549cd471aad0dee1bd8a92876b0c8c1e483b49c03141c23742638852098a6ffc15d161937f60cb82c9093137ee21484949bf30f241e888329bef04e46f74df5845a08f26f6c2671bd937ce1fb8c209be30e645b14def872a2e9a5b1c54f16c50ed61da8690998f0f9c6634ded84ca23426f5c26704ca231a6f4c54f0d69379e2ad8244909f0f244274c39887e3202221cc390885379628384e3192310cc6484de3890e1de26f0c6250b651a7e276869e98bb31742214757879a1d5a223cc39088d377e14782c09bbb171c2f94ddb894a12744044dd9960a0c6266bc383079a2f8c3278d3f087a335a2a3c54d0a8d375e2a684af097137562a6854498bb195c62e4c298a9a30a25ecc479090e1dca5c3c4f1170d1a56252849d0fc10d465ec83508ca31a5432843918aa60e426e9c28f08e134e669c894c9a6305746984dd1879a0f1c4a14ab981ee045253fc15503ba29fa552c39f1571083e107851a872313f41c88aa49b9f0f346a84dcd993e2ab655681ee9b9712ac3d74dc98852125a6e3c159177537161e683c7127d370e1e683c711a92f860ae8bbb98722f8206acbbb03e1033e06780d502292a7654581ef0fa7055439f425d84ba1f4a152ca9d054937061fd837694f3113402281648c7729e428a439b8aa60e6a1dac63b07692ac6130831507022ac46404dbf87b22eaa6decc0b08992b360228acd04fd360e1f28baa9a770f3c659462f885a18ba645c28f058924366c18ca48c5f0a3c64546199a762432177c32305960e041308315069a0bbc30c862e9b7736ec253849f0f3d36ee41d84a10f2536e66dc84a7093e1f826dcc91509421f22103c0c7040d36de3e3847f100d24f600a801d04fd243649e83cf078e243249ec90f079624f263dcc7b1b07360c24f84a10f9536d66da849f09421f326dac929094e1fda6d8cdb108fe120439c4db387d21ea2377c6ef0c6536c646d848b0eb936be27884ef108d36b621881649b57010408c4cb787ca01c465b4da9929a) (ReplayFast.packedGroup 6 0x14b42604a3d946627640d58a0a946b36c41c18385145723c4240873c945314b458a4a07802e0b720cec02b1689051e0a3819c92cb074c5fd490d89be052453c481381fa1c9600c8b6c8ddf36d465945298a5236d465789850dde1fe2294c90d0a521c9440946ef9b4224ac4c0896503321bba4fdc3831b7232ca486cc5907d224324e7c55b03ca1302409cb2912e51ca63ac8171128d07160f381c48ddf0b2c65c405380a6156c27382210dde0f8c39447259b0a14a41f4860709e62ca44ca46ef80a61c9440983e508a600fc71545298faa1fbc3f186ef0a5127063fc81550eed1c96029855b10260f94392887183ce130240ec1d917f5204e2ad822109ce1ca656385328e4b00f403a45d78fde052c4b945719b3a0e1c085452995621f1218ac5d703dd09661718571062a066445f40cf84b21e8a037c0cf1019014e294803d00de014c0b28431089907b60f687e28cdb13d45d24617844e21c22e3cda90b8d043e6cf86191826043c276827105c605545ba84a70e4909c613881551b661eaa2e3c9cd100e361c6518a52899308ac11f441197a6368a1aec8c10f6a230c45e84a11af101be02984e7044601bc5c884d9089901be208843106ba01bc03984c90b0f0d9400f44c980e610441ae843100de014c608852903761304296829305b6134c26c84dd0992007a294c05308a50d961ec83648823014c2264365867203ec16b83c286bb014c217844c821f2c34609410b904220941c1882c81eb043c08580f4865b2e2462b86890c9a104c3b984ab0ee909c639583e90e5107b644d895b029706645a340b789da2e2433f8a750a760894104808f0295014e19680b700a6313401f8165189a051421684b11c0102de0298c4d007e05840f68271016d07b60298c4d037601cc0b084c10a5210b401f84e704fe272c12b82530a0e324c1bc847303fe07b2196caaf06590d361158e32865b014c2168507065a12c40e4846e865b014c283842d189a00fc273832d02ca130400c8149028a14a45b4835f08e50cb60298507085a00fc039827f04a629ca029c0530543156454b414b89da145462b86810cfe0f9c3158a75137214ec5038e15190221d42458728811f13b428a867f14ea0cb2029c053033e023c13d8bc8814f0094028408f80a6067c01f825f09ce2ea404781db00ea0b7c13781c7039a07240e5829317162b1c053814d02ca05240a5829317520a846cf8da905a308ac59f42a1869a081c109414b829200640a6837f14ae081c0a580fd04260d9440e82a105a219b46b58da5064618ca168ca2913f628f450b8a3b1486291c1d7849308b60b42150c4ed1b621454340868b0c5617dc6408b09180a33245fe8812814f0f94019844f171a137426f84d3014e084c150434d94b629645158a49149e094422c84930c2d0a8606280b31c4602b2047c053033e12f401f8ba900ea09bc14984c10a5a00cc53689c1029a023c1bf82a1069a23d446f8a4b079a29421a6cd9f146a36c45a3819911e5023e0cf803f029a01d4137829305be12a45d4825f00660d74150808f11ea241c46f887d0822240a047c03300c613b462b851507ce1a0433f85c70c5629d429d812f011e36c464085870c9e0d342508321077e23a22c3c525079a06cc43b81dd0e79023e53489cf14d628e403082ff008e023c2c3435d833e00fc0b2814502922ea456384a904be00cc2738a5706ba29bc11c8213103a351c52a481d842620745224a6f83b2081a1aecba904be00cc27685150d0219fc3158a750a760894103835d04260cb46d88d4719021ca2536c19f007e2ea403a826f05262b1c12f803309ce36a44e0814d02ca0d9452b82a114c32384484890511ee0f342508d431215295e0a589b886cb36a4708836493830a4c56389c086bb097c1ae881c86cb36a44e68365098a295c4af832312ed295e28b8b710d021284315895d190225d252ac7610eee1c7c5fe878890df089c0cc886e8e2308bc1158710903b2954115866d103a22b45fe88be94ab28d452a83e70a6e26e45034a5598ca350251aca351b3d281e7048be68c7718ec4d78a071405294e067893b11861e3453f897686570cac1df419382aa064a528c38119562b2c4814a4b8456367a51ac4ed15ee1a0455d822b19c607bc0d0856c8c671b9c1a684a10c661e242ed8d7c8cdb08ac44d4365939a19b44cc836512bd19b628b866d0d0127366e88d388cdb18ac1a6864f09422572230c76d19021d82208c3cd04562b2a1b2c4a10dcd0d7601f820706ba09bc1b6435d833e2f2218acaf7197631943408e311c4a2aec0f781a702aa32bc1e78724819f06644cc40ab833e145c344864d1aba05547138411062a1d52029c03f09ce014c05581db00ea0bcc13781c7039a07240e58ac717162e44067425984b2122c51a40cf852600cc27380cf02ca052433682a1040e084c23080eb02960d7452b8a5286bb0a7415989be82970d741b2814a88c327345258a2514be1184401466d8f461f1c3e086ff0f8a13cc240822b0ad9033e14983e50066113c5c684dd09be134c05382130166388c597866c814f383c10480a7019d02ae70f80aa946b11fc38449e58f8a096640284830e1903ae6db880c8157014c26085590a5a14a425e84a9007e00cc03a827b04de02ac149821313ca05340b28c9701d609641bf8a3705420d863de83830f71)))) (q (q (ReplayFast.packedGroup 6 0x2de0f580fc80a7185c461401780a6005c1118cc3016e078c0e040b7836a074c25e4017816e304400b8c4d008a139c392890d158e173200bc0b7182231342168017139e01140a68165028a0a846cf8da908c2292c0f68a3705f20e0413e44619b3e36a470084ed09520bc2217c199035d09661f98b82816f02dc2ac801706fe28a457c41a987920f2c44040b7802e0dfc51481a9016e09646d440b78352005c1bf8a2904b2273c0298a29002e06a405b8d9f149628dc17c827d070210bc0f642f9877e1d1205bc37f016e096613d8b608353005c0d48aaf1b5106a612c89cf002e0dfc2eb81a908c2171c17c45d784b2273c00b837f00a602dc2e3c0b90d5902de6cf8a3515ee1a0434585e70bee02da12cc9cf002e0dfc51485c716c209622e3c5d70a5e171a2ebc9cf002e28a412c837f1b26175c26e86c08baf204c22742599b3e1864377825908c1005e15080168b9b0ca464945c7952a2e2a29fc1991afa14e62f7849685f308ac1df87610ea60f4417c452995ea08f205bca65099202dc1ab4411817230221dfc15508210dbe1e88be28683068411e42e387320fcc20e42599b0a35b412c427d93820b8a12cc69b0456368c17c4017955e005a12bc1a1042d06ae25384a1111506a63d988ad111a095c0f784a71b1902ae0cb821680df141c6684017802e01bc4cc880d12be26243c684a1079a2f92037c06f002e273c02984e703523044626825f04fa0534392890d03da096405581aa84b31fe43d9822b15ca0f3465380b7062906a60378017139e28a402984610352114c17d814d059209620d4c1a91382095c21783cd068106a6137827d04be139c0f681ab04b20dbc16482e303520f34225863306420efc17c83e703ba30d44378be3094221b2230c9e508c109660f6825905c60f3429484a117c514a63c4846384561042230c7b30e1a2014404822b09e610ac255853b0d461a943548abb0cba17dc0f78d1108c510be0aa8760835307b41b782e3079a06a40f7436f917e22b425081ef079a2a6a1a0c15505f31e241158b288353176c55d85270be612840d48789044a368a171c14b130906a65a3822b0352275212cc8bf11761284279842b095634b212bc1550e6506ae0f68da50c660c8c2eb88a480df005c4e78d85019e149c2e681ab118620343c6806f03ba353a0d5c0171b0a033c3398a8b03560d7422941ab84ae346c4e780171b0a033c32786a3149228a4029825f159a113c217827f008606ac1df83e70a7212a46c280cf0c9e19245f18b8b13822ed408d41ab9b0a033c339862d0c9e17cc2948c1308c22794075c22b1b45033e067894b079e245a067c3cd07a224aa05bc0f718f1028e713894d07a224b200bca2900a6005c52480cf05f1005e4e780171452014c07580a305f203ac12b85c7100e0efc53083e704b1028e0518a071762273c00b8a2900a6145c34086891576179c3268341035602dc6478adf1c1902de3408abb0a7e179c2fa814d1615005e4e784e7002e3044626842d149209f4392890d02ca05140678e0109522b1c12f8507192611cc1b780b6819f31341718a488157148c06740178146005c1f38c57095212f200bc905137228a44828a53002e02ac5c6814d137b2c2c5c4490589da28a40298a0705f2241225dc52f097506ae51c89db0356068c50781471461241605189cf1452014c26086190a5e14a44828453089a1c9421880fd1b560592482c25f13962fb4629488f879a1d8a437c52314a917d61988b830da603dc11c8213043a21bc51e453f9afa1cd21a0c7e50ff61ed44de81f1068202bc29f83e7191e2d0c209453f9706305c07b87a10a6f089c10c43578456086212cc5170d022aec12c432d8f4e0f343d542d7879a1052087c3cd079e2202055c2d7085e2e5a051ca2900a6139c05180ab18223134137827d0e4a243408782f88157028c514805305f20d5c05585150a2e13bc482848b0f0d02ae00b82dd039a02ac05181db1452014c340868b157617dc1208131065a0d760a681ee86af005c16e81cd0156028c0ed8a2900a62e2434585f7048204c4196814d17121a0455d8b8b190602bc0f9432d971a03ec5c581168157028c514805301560be462682e3982209f4486872504de139c087c2dd164e033e1988c928157273c05588af06ae22741e6835c815702ac051805318ce273c5c486810b1e2aec0e680a303960b2400b810f0392033c1718013171a053466c40cf819e07bc0aa87310e5e066424d42e385c60f9c6a0836d040d0b8e29f80e914ba297c29b8a44821f07340518b8b17121a0455d805317a2320a055ca4f0147273c0ed8a2900a6292468d81cd021e095c5c580a3026202ac6c382410bea17dc34185270a2a389c6ad40ab96262e22051c1170236028c05780fd077e0f9c13880ab01d703ac530848b08fe1e1a055c2e314c202ac6694271971213b433f8a75045614f212cc0ab03dd043e4e78a49039a346c5148053111e2e24344864d04ae2e2c52b8131021e0efc1e183e701ee315c12c8e31187e36c2087c88f17121a0455d8619021e033c0f7827102aa0cb252bc88f17121a0455d8bd1023529561b68a5094a703ec6ab4a518662307a527ca2900a6281c17c49fb8332085a377cda9146a27ec3774a4998222b346264a4380720162294c5c70a52043a514ca29148514a611585289487) (ReplayFast.packedGroup 6 0x75c6174c2b8b9606ca52ac2210ab629520b9c60d02e502061108080975b088c5d64c058aba301255cc0af1571309e283828f19dd307e1e88d3c983304e460c46a18ab212cc3504c1b81ee096260ac5591a891bce27486f298272c0c264441f8ab20f7420f42fb84f63042169c3d705a609bc17d43798a0e0de2607c49d094a1ec22e1c05f0b8530262918c30980b0f7c2114bff860a332a5fec4f116012fb61fc8d2297d305645f14be78c9e16e465285f3080e08fa5e3cc5907fe100c61347d5805609a43ea806695f708ac6528b890d3e1a2c20185f709912b76061820883cb07942ad89c88cdf19bc10940c18602030249ec11f026907ae26f81eb03d236f231bc27508a518d623c84ef15b90eee1dd86350e990a0600c801d127a2e341404635978e0eec130873e87770eec5e343899c6e1452040c20b15f501ee1c486350c6e180c2d78287010201ec09a45bb844e08bc43f42e785c20b9c2dd4bd785562ba64798ae916d52b660fd8ad916212efe1848bbe97a7045c01d811497a3125c5eb8216979f128c24f8990976b1d1c24388fe97632b1c271458d873a16325d3c5031ba92e9649084a70fdd2e861c18b74972f056456e49718ab229f2379c5590de519861338c88886710cc330868488db088c08a44338cc213b46728966852310cc148846c8cc3198427684ef096225c25c9c49d090e371a330c4af0cc1258e12a82dc8cc313bc4b183f709d637a21e1c0f7042a0f0c1648660971f0ca448d4b7d87262e825bdc19914912bbe577822f01ee2e3c34f4b6d9bc625fa308c303025e18424e4c22104890bde17b89c507ae0bf20b9c301052e2722007c173001e0a325b5c08d00a102fe14b8b4e800f001c00480be96d3017c2af4b618576290a5acc3bd13892d465c98218968b129425187d69687229c1c18894967b08ac45a486b8456225240cc819044e21aa59ac865044e22da3c7c22b045e205a1b4c22b10310d7e1b4835f09c50d361a6878f045e1ed21a6c22b044e1e82029c34d00a52cbe1978864964f08ac70a8383045e205258fc80d0ff60e0c3f24b15880a009418189aa96271e9c3d583830f6528361f282f483c3024c0f049c38b021684638461d8602103c14d831e8b6b076425c45998b3216d2034c08500d1124e17087b70926187430982ce8f6f0b843db49af8e720e0c39e49ab81222d620c7c5b118d90626582831a8307095414041818306283451281811385060e0c78189030626ba0c7ca03031e26d2486cd471c2513fe486816683231e640ae8856830b061427f8191135526ce37e872c89ff06140c6818f030626ca107c4ff041d2bb65768c4c95a70f7c6fb443988722a0a553c32f154e29c21d0c3a1174d28061ef8ad2871f09dc1c7439587be0e520c8c1890322063c50045c9894210bc5f485c8954b13fc5524aed829a2f8a4d6c54d097126ae4d689aa95bf0f8413d8c611731196e3198cbf0cb52b5629289b1890e26c2569c52116692b461fc86a0872b0e545b142c386e20b0a566c4f115b92ade0e881be955b35cc69a87f294132bfc6854327894a2822008c24f064e004254ac4ef190d29fe045890505ca2daa53cc12b18dd29ce2138bd4855302441544a6f893a352a536c4b30d0929ae4a98cad12f929861c28a6094d323bc65688d894c30e1c4a2452b8a562a5a52fc199043929760ac8b0c94b7075c6b84a59844e29c411e81971a25292e05781f106fe33f250ac4a917fd28260ae84428dc31b846544a0594962e824dbc1d506c611c24d8c1590885246e1f0827b06a9062e1f283df07b2246a0c2c185136e26c20c2c18b030a0604504418b940a062c50a4a578652142c063837894ab13a429183d50a65294e1f48c4a949f026408f8d908ca30f24191842904ce322416586509497010c1aa4a49845e085a45eca3b08ba285a40cc8bd045e2062377c4f702e21bba51eca71044e2ada51cc15902aa1e6a518c0371afd28b6110811694530ef4615494f804601423eac6010b0915562aa842283f7025459e416d92f2253c1c1898a801f002c007816c80970a6c5a840498092012c0fd47d1818e03ca221cadd0986110a1c8c3910e011ede17f831a87230e443ea8481090e122c3e887cf0f6e11ce1478507085a30442398c4c87231c041c8839b145111ce13c8aed08e528a63db848309121f4452487ce941f10cc1488472940f2f3c29e49e58a4636fa4edc33506f1275610f81e71bcd272e686898f094624da4e0c12d18dd092e180824a920b0c1c128828691e7101c0918ca08b2b00942ca48dd869209a2461c3d51929212e04b824090370f8c55148138ab621c2403cabb0c4e193c1e2835a8ddf089c0fb429986020a62360c07318f91a6e24e8dfa8cf712746e4465d8a42363a324c553098118ce24e8c1a874b15541d2425987a6096230bc3d914a517d602e867a8bdf012462842a98552009c02840c185320a7c2d180c1001a000c58f45d780ba2b5220cc3df0832153a2a2c3cb0ce5140628084b50a89153e1cc8b0e8a97010c13f441987ee140c1ef81310a9e28b46108225046a206c20c837f0a960e5c436454b8a962df22e6cb7b0a25035606a84c88b8f23cc46e8387129115c61f48ab488c312c425e41a98352220c1e8889087030f2469f42f98d0231ec6dc427d8a1211ca0f6c571109506d62188161089d)) (q (ReplayFast.packedGroup 6 0x2bc22fac32f177229dc609856f0d021a2c18885e70bee0d5c2fa8b0885c713c410788ff11c221fc1718da911ee0cbc65e83cd0d0204c45b885e70cb2128c10c87c711a603dc111843980e60f9408b42e38ab20b8c24e890885c704e41ef843905c623b221cc4f106460f2421c8bfc8d5b083c4178827155e203c40f83df0272206c2ac82e3104213b441186ad064632cc21cc43917c5207e085882515f6206e24e882a8f7708bc53a8ae1156a0f9c3dd82188f870fa461e47bb81ee230a2fac0930be91ee62ae813b13911e8e107890b09ea23f446f832307922a0c21489068ddf318438946b5827630121dcc3e507711ab641083c9104516ee35685bb101d1ab6113822b105d12fe11384be8d431534274881a8d0b0f3c4684665890223e21d6c3ad0c1519460ac87448c6b21f4113882c8c631784572435984be0d62314c14d0bc517c605785e3976e347c5d6420f955e083a0e1c223038517860ae87c48aab0f8c1d18af889ef1cfc1df87be89c7128c24e88ce841f153410784c58a060fe435a43f587ea1a8225fc19917a1120e11e819703b630321cbc3d104ce120c26184c50c6232221c0cc1f1951083e1c084e3041e14841c4c2211b05083e2718381041e23646eb88db09ca15342908a8d0f72178c39c437b8a9a078c25984be841f138c27283810a9a1484546837b072e0e242f083c9064615343d18dd70f8213dc107879089ef109c11384f71a562fe433285d30be212742f48c4703de08f411f81e1042d0e5e47287bf07921cfc0aa862917c50dee1cb83e50a421534272855515b60dea2f1cc4717de2eca2f0c15d094a0f245f144eb844a0862271c4e311b2237c2f087b902ba18d464e44e38bc213ac27188e507131eec47184a50711138e2f084eb0792178c271862d094a35a2316ccad11dd178e2f18457079218b46b487c48c5b0f2466b86ac8bc70f2447e87bf0bc618a625088fa8bc7350c6eb88f88bc30e04287c54d0a4213e62958a8c8773088c03986c102320b241dc44eb87020f746f84457894a12743e1438982ba370c5f14381846a0e0446388c51196233c39b849d07922fa21c0c3890702235446c845711b62cdc2578c21136e178a22bc4a3079615341078873104219cc2f086ef0e710e061c48457070213ac6eb88e689d70e04474826707a21cec23e8a6e8703099c251838088af2394191845718420f9c54388fa88af239419183d111f223ec215845716fa13e222bc2cb093e30921c4c389118a231c1e488cb11a2115c25785e3119e127427584f1046e207a275c685090e1cda22bc8d106460f2446588cd09de233c24e8bf88767121c23c874087130ecc47288d511d637ac25183d10ce61a0c31688e914de11e44738df311c60e0c1c443b38796232425183b311be282464e43b39bae0c8c2a684eb0766241c48184290596128c1e58d0108ae2a0a1d9c4a30a1e0eca275c32304ce128c1e58a73085219443198baf07ce195c254854309d618a2539ca7312012ebe1658bae91930f2c46c88fd064623ec24f8a8707ce308447c84ef18011b9e1c18ca28a1f10a4191826707a21b9c537850f15051a165d0868511910e0662a83808f7b237c6f688fc8d5b35a43de424387261ab2119c2330485346e1fc83769a27078c5d64d11894615125efc55d027a2f7a686c0f70a6d33fe18082868683089c1a08a70974f127c580469380f20142241c4a30d250e861ed83a088f711ec241898b0912240a241c48308fa23f223dc7450efe11ec3c24145886205142274235896608d45d34cfd957607bc6948674975f18cc5d7869a806b00d402c4cf9844606fa4e9c52d0971138e6648a368673016c03089d2866f148c2718339066d337e2c6833319bd33be09c83df08d90cde19b801e99bb0dd466ac33107f5075e0e481d70979334e182831e99a30ce40564ccb961614425a9c4e916a529de1978a7719d533261c283830f790a0e01c828299870cc41bb4cbf953e1a7265cc7170e3e0e0c38a4c93992606d46054cb189ae137c2374caf9bb61ffc250898e96fb0f9c5434501846e140248dc91b09ba2e62579c0f715e52ac61f48ab08bcb13cc1f4853c86ab089c2f28536816b0ca45be839314ae02d41298354995713bc2408512994f08ac581427187d209c264ecdd711b5325e10980ee960708fc5818af69927324c2264c95992a121c2458878992b357c3964c93970a058c2294c8f8b5e168434e4bdb97b60d3a636c38d18da1b2a643c72702b2225263ec945093a252263dc8970956226263cc86b12a9304e6098b88966b0534658478f8f1e2cd2636c25907e633e2633c22f156902d605a80bb003d312e08e8c4a983f128c60f458d8a0e16325ebc02717ad187604a861c98cb0f346a4442f894210ba630c48714b90b3618382cc817f0c0405f443387fa10ca148c5070521253e042894e8227079c0894a578726295a507c507141d0a9625182a497c312845f04bbb893a2eea62bc4a519392ac61e68ab094a3148c52841c5843e0712629c3fd1b9d0bbe1e482ee83d307a46b34c51890a33fa625c087026901960d18064987f380414944d5877a0b72102c4d504090bd613a82f48dc307542f14693879e099c1c186e0876711e448042e78d260e0431f82e7076530d61e78c318946193a506c3b305922832617c1e7162e071227dc4fb19aa) (q (ReplayFast.packedGroup 6 0x1a2c55d85f7090a08b409f81ef031a08f209fcb890cfe29d464f8a77062208b434585f70bba1a0455d86ab03de19b46d38cf7047a047c09f4485811e1c64245882682171434047848502151a161e4885089b3090c286808f09b216ee2dd810a89b3023c286810b0916121426c877d0e0e08bc0cc8ce1171113660478713090a1c6205bc0b704110e466298d5107921f9a08dc1cf09b1010601e8041023506ae0d58391093e1ec21c7c3e3071d023e0478665846e12cc614442187f210822aac0b30aa919461ef855d1545181e2698adc89b307240df44658ee60f343ae408f8542023a163c90109421f0206bcc0b170a1132047c08f08ca035c28580c7073a1944047846503d6181c1ce8725058d0f4e26c83d3079a0f3c24087488ca3324c00d8365066a3702163c2c71816051410385f5839617d2163c44d058e015c5c244d989b20dcc1e88481124d18c64c184810ef1181e047846508a609b406b850906ca113c26e83fb1a4114262298e35181513664a384810eb111be4ac84810ec50bde28484b102f611ba160cdb5070636e206bc69909a6136426e82750c6e07ac273839d058e0b040eb80d714620bdc0dd85f583b212f22f0c45304de2e322e7c393171d13a6286801689c7122c23f877288cb143400b808e886b2e2434585f70d02179c11589bd04ae2c221e9c3cd079e244a118c3d30a65023e118808f15a60de2118c4e9011e08c425983b2846313a42548231011e143421a8465090222c411580ed155e05b2232c08f086a0ddc11884e909521cb43bd822b178a1a943418b8907062abc3ad443589da08c427484a9011e0de423c84870e5e08ac29d86a514ea1a0c21a84e3171110d621a84650d2113a667289ad097a076c118808f06f20ecc21d8aaf08d70ddc276850d08d61204458816d16de2c22235c4ed0e5a1d6c584838316dd10ee23c848717b21cbc168822b087611ac57d84e384e611a2235c479090e2f6421a846517ce1cba1eac38307aa05b2234c479090e2f641c1875c88cb11e424384a30e9d0f56240875a87670f54232413d827a37ba1bbc3b30ee108c6118837688cf0f444a244658f0212044c6443588f2121c5ec83cf0e9d0f5623c84870f0d0ece240897886f331441d98c510cca1cfa047c08f04620de2079c0ef006a03ca1bcc08f06ef156c0404373879a0f443a5427d843e30ba101cb09114d023e13e808e81af080c06b820886532f3c49941ff8ec6121c4aa40bb8e6a121c45b40b58176138c47d408f811e375c121408f816a07fc254808e84872ed42458242811f023c64a41ff82f6031c2848cb103fe0822121c4850f0107fe0e584bc8177138c24f88ca816b0dfc2e785e109d20ca41b980b5095e07fc5078a5708ca0fec2748243017621ba0ffc46b08ce0de40ff8a5107f502d60bd80c7065214247008435016a0f546eb8dc086e7173c2f0832909d20dfc284837706e6032423484b10be911a628481ff08d22ec22fac3291c0232444e98a048bc314342dd8a69090e26ba2e7c4b119c916ee2458485070a1d6a119c20b046509f6063858d051e13740bd827c8aab03ec6684333879e0f344884183895203b2022cbad10ba3124022818282d30ccc6f240e381c6156c08588fd105a083c485822f09ea08840b488f50aaa241c24e87c311d6148c3dd8b530d0a1a422aac8fd11be0f342aa87c50bc212945f1455583ce083c485822f0aaa30345d68197029a2d222aac8fd06a32344251865117c505a6071855b0216083c47e83510aaa05a21a8c90b105a08bc18a8c1b0c610c5609d881d13a905a608588df01c604ec475816917b60c541bf82e30f7905a6085820f121623f4071813b07be0884416822f015e045407b863113aa03f40e8816902250c561e4832306a207c2071c10b01c623d4107890b10fa20b447e8315155e237a18ac3cd062a08bc27a87c30d22181c4758ae107ce0f646868b8281c7042c47e83150ab215540714315893a241a071c10b11be083c485887d047220b411788fd0d8e1b243d188eb0a4616ec1e888d101c6269451f8c8d0bc218c459f8e0b062a04745ff40e38ab221f4416813918320b8c1f380e31b9a2edc2f045bb8d222f8c5548ae10bc202bc29b80f719dd0f6e1ed8c6c871b0e34378442387e6330a1eec3110b9d0b8e2ac83dd0845042e55785bb02160b8c2fa8a69103e31841c187388beb16ec08582e3171219fc53a822f0bea207c2b886ef07b22e2433f8a75045e207c2b886ef0d02179c1988aee8ddf318439d45f597720f9c1178b890cfe29d434085e711de15c42fa88e485c7083c47f8da91a4a05643a3410b8b760b8c107882f104e2084085882517120f3434086ef044a19643c8813713a91bbe107882f02162e2434085e7104a1a7c1f383e90bea208a35ac37f0d6918b61ef8bde8b770b8c2dd862d02760f7c2ad881b17721ab61f38c9a8c5b13c410788ff02760f7c2ad87471036121c0ac8cca8b77083c41786ef104d0b8e55782e286ab15642aa42e38d5a13c410785bb05c6203c31683551b3e21dc5dc851507ce0fa434088750bce17d61ec8c2317050d5643988d70bea0d5462c84870e710d561f3840707d20d5446a80f707b22e0a439c5f50706207e630873c8c5b236443c862d0be9203e10785bb0d5a0b8c2ac83df0272203c40dc37f0845203e2ac8bb907ce) (ReplayFast.packedGroup 6 0x114a0afcacd09e2144c3408abb03e200b433f85dd0bce06341138537154e0ccc0fc809f0282057c2cc80b0868b0d1458046859696164a32dc4f10d5632144444631815e097c32d460b95262ff22ddc1ef00d616ec11383328b770d04385456b84460f942b545b984460f140ff856b99e21c4a199c4f103de15b40bf8da685930ccc4a2424f89e214443408653189e18cc2c7849d0cfe17742f38abb16e20b241274191879a06422b3c915079e2522210c4a1093e1e921d5cb750502227a164c49d065e19fc278833f16e103b62c785e70f4e03b40cc86590c160f1410e82c90841093e0188b73085213c40f88153170e0124127809d0ace15ac1d585368b0b211419387948a2b128424f879288df053412f846e88f70f3c5fe439787060e5a1bcc37908f5142604b8cd280cb0214032404b812a012a060c08d01810d9600d836489c7083c47f433980ba0ce2258c3c71419013e023804e89270bfc24944af890e2e5a140c3cd1741005600a8280800f01f4003404b8602012a242c361146d0a961e882a488ff01ac43083270f3d11be0e18dfd0d810d861b08cc9070e1f6a235cd751ac111a60358619194510ee0358b00867f10a4540833f0c4d10064c383cd12b90ee64aa83cd12fd0ece42283cd10ad0eb63f983cd0fb9087662d8199043a0eb444843739aa60f3442743699b8a251218dc25f077109de4248a5f0f2909b61b98759079e1d22085c95d113a316c3f240ed8e96227205dc27708a501ae557826d0176042c678806b0a1e0ecc047881304721c84286821301da269c4d281db191a10ec235406b84da042c05d8cf100e60b7c04788131bae08e4390819f052a14341098a3f13b2022c03585850c4a0c6c180828f147509b605d837b017611a4136810b1926006c1b281e30176204c08582a10a1a023c6cb8c93036a05f41098223097a12a40e981bf07f605341b4840106fe02cc0628a91193203c415d844c86d3023c11c848106d2285c0c38a3284db11a405d81e301db02ec4098b31098212f4136854d095203b41d941c988c207243844469896202ec233c1e30979100628a867f14ea12142dd434d9a1e25ea076c34d01d90da61b4881887a7353448883cb127d0a0e3428844845b229c1e68894817702ec0d5c54d152d02ee150810b045a0e3c0d584011b0e028c05d808f050629020d5c2a10802273c0d582c1045a023c593837f0176042c1e984670b7205341f3844f173e14220d5c40101760f4c0d5446787a60b045f14401845a042c1eac637196e36b434c422d955e02ec11683b286ef0ccc2338924869b023c3c7847906d108b60858ad3011e02ec6cb826d139e1c9411c840104590bbe4ac838313050b1e42c8383108d06ae05d808f194a06ac1a682c709020bbc41c42c7858e1c4438e8acb0df50a0e318838308dd09b6234850d07aa2f641bb40bb955e02ea0c1c7d7079e1fea05dcdd70542060c0858c1104da336c05d861906ca0a0c605440b89ce31020c1c10b15a6060c05d8167011e14344e7821304721c8451f8a0b08162ab20c1c10b15a6060a0ffc1ff106a0f44421447190b60f3442441ff879e0f3441841d5915e0f3444e4183817607fc0ea872102160a3c0c18d1483ff2db41e681fe8803023c2868167042628fc5058aad079a100434f81fe83ab042c14784b108e2075409b81e4817702ec569810a88e7217c1c1884c852312bc3708dd28177042c6eb847301750a0e0a28708817702ec12e810b09c60dfc6ef8c8b050612c4148422d96e21da439a40bb811e375c4e7810b19b61c8423f86ef017608b45b646ef811e375c4e7810b19b61cbc39a87190ed20e0c38d84a1094a25ea23fc47f16521bba116c1ff070608b23b4c34d0eba32923a5c74b0f4d0d36197868b0bee29dc68c8df4845b13c45b8832f0d0219fc53a834d03b612f42548ceb045a196424e880a869b0cbc34585f70d0237d411e822d0cb20d323aec75d0f3612743cf475d89421294430474b96f62262397c7210e5e32942dc84a906fe0f9c6134735981e30cc4594721811e1e3c39284870176089c390472f89da2b24392c08f0e22121c3c7471b8e0a121c3f947198d2a1f7425089508e13141c60146ef811e1e6c24386fa89c7023c6528b7109e21c840478a3917c511fe0478861090e1c72177c4a7093e200a085caaf02150b1e3c1871b0e120634397410b85de0b1c08584e308fe36c2271c223021614341ef871306f111fe111810b011e143438c8713078a0f941ec847f146a120408586ef0e861cec2158323170d11fe414890111e223341c1849f17850bbe163850d05de088c1ef87130e310bbe163810b1b62088c085850d0e32139c00b85210a9a197454683d908fe122c27187830e9e0bbc3b4471982160de2389c65d002d1b2645c84a10f5d0b1e08582c706f214341ef8df1002d0b1e0858db1146a1b243778a2b079a2f0c16384810de31d0c25086fe8ddf023c389848110511b26047848b08fe138c38d87090f060f342508bc28d8f0f2c472410b955e042a355c5150d022aec1ae8c4c8d4b03dc0318a2c8cdb174c2ee8aa08b77349439044d990820f2c41844858e2214ea085c10b0a1a375c00b424383b612a425d422d916e2644400818d83322a9a085cdd70486042c047850d0b7504fe41383851089042e26c84550216204c64a8b890d02))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec22041658022042c42d8aaf10920e0c035850d072e21840ad882b002e09842a68dd710ce2b04340862b19021314429415b955e0044085885b10920e0c370410b82b6042c286813f873204e41ef8ad3161e005a085c10b078a056c008806b027e0e645b1886515ee1a042f38aaf050609643c78c22827f056c197806b0022056c085813f073204e40b28df909b105961e283f30ab2107209fc6cb0c620e32085c06b0022056c0b2832f02160f7c09f8cb3160219e42618657072a213441f866110c904fe0858cb31602328c33c84c306fe04fc32b8b63109a198441f41658022056c0c88165093a1d741d182e30262004440b806b06f621943c78b028323042c0b2c4d11551056e0c88281002214340ad8aaf02ca07b2114c795079a1e620adc06b0a2e1a0455d81ef049e00441408191063601ac1a28373074e145c34085e71576056c1e6879902aa1c5a0adc795102209dc0ad81f10332085c04d8228868b14342dc431b80d6145c3408abb01720d7456f4191849e1494008806b06362abc1d985850322110a114c0b104521a1218dc24f0a4a0a04008806b0a1a0c6c55783b3136232e218dcaaf0a2e1a042c786530a4a0ecc2148c5d08de18ca127c31b155e0a04008806b0a1a0d1412787990942328c58081ed09de336c1634345955e0c6c140801100d614341a2834719462c040f6838319b636ba1a3c281002201ac28684a10f2a17140b2852f002e375c262879d1a0a1e5a1a2c22306360a0428685c486372abc008850d06360a4424e8be919710c6e5578281002201ac28b86810d162aec32785f7093a1d7440b884517ba02bc31481ee850300441a28011155e0a0418d849f002201ac5808cb309de11cc6eb82c6850301ac0088281155e1434651849f0a2a20c4111865b002e1c4c6eb83d910723414419428180220a041a2caaf03fd0c6e418838310690a4669b884485030044085806b0a1a2abc33986830a26328c65984ef03da11cc14882c68217127424f883681db03b433a40118022042c278806b0a261a0455d868b0bee19fc2ee85e70b761ec46be873083f3159c1e883cd1251057e19885031a35042e08584f100d60d1a085c011044613c4035850d155e2264085832f0e222b4c44588b310f60e141c0410b80222abc44c84f100d622ac1c185110d02179c085888b0a1e23040f18c0d045e02aa085c4f1002214340358aaf113222ac1c185110d0218ac11183811166196c43d871304c20f6464088a281db109422840a1869e3204057831a8023153c008810b0b9e13c4076806b0a2619fc2ee86810bce143419785c502ca057c2978017098a07e458084a106c2179c1138537197a0474050415f8a9e004408585cf065e13c4076806b0a261a042f384370a1a17140b2852f002e13140fc8b0109420d840af41f998b60e42050c5e709e214dc36081f901420c8c2d4424f8a1a15aa10ec0331369042e008832f155e03b42a784f100d6144c33f85dd0d02179c085849d09421c643f98383044e14dc360842103f1042e00880ed0a9e0cbc278806b0a261a042f38bfd02160a0410e8c5b0fe50876278806b068a093a085c011065e2abc076854f09e201ac28986810b1e179c2b7840d078e042c2a684c50fb2087449f43ab88522a042378c4e81db004407685cf0a9e14340b2832f0b8a005c6cf852f1bae1314278806b0c160eac03584a10d9234143d4460b8f4e224c44884a1078e2ff2076c54f0e6a0044278806b155e0cbc2898b010d0219fc116833f01d917161f281650e25153e008806b09e211060f18d8117590cbe1cc869e802300442ac8441073213c4035850d02720f7c5578ad30a9e107400b83e707e6097419785130cfe29d464f860a865f2abc19744418b8a11040358011155e156427885130cfe29d434086530d060e6409c83df15a62d8c20e83e707e6327c38d86ab12663474469471b928635542a289188e23139c50086ef95a6005a220c4410b8b088c008850d07be1c4c569801088830044557806b17e20cbe1ef81390732156420e83f303522ff20c6c49f110d0046220801109e201ac557818d0a261a042f3832f0ade1aac62d87cc8adf316c3ed432f89e2144c34085e707060cbc62d87c8888301ac0c684f1068f1c44289432f893e11ea164c347128906360088aaf09e201ac28984410d020e0c71786ee80232abc38d801100d614341648acd029a0cbc5fe8469078a38d40c68713002e14bc262432f865e1a042f38db9044e14dc360856f08430c8c2e242c980d6097421082c88e4308945bc47118d1617dc34085e704461c4238dc22300220cbc34585f70d02179c0358711959a053452c44218d5613c4140824f12490b266aa8bfd049e0b22008caaf00221084278806b0a22110434086ef8c9e0a041e888848dc301ac286865b873a386a220c8931102127c024c3cf16010046278806b155e004428680491ac62dd424f888111060c8c32d404986ca088c1ec803199261c4a008c06b155e13c4008822d174e221a008c4f10a221a043298c4f0852127422080310b1e2dcc33f85dd16ea358c1d38bf302a62e1c024833f013a00421a2c49d068a2a02360c4f10d810da61b48dc507922582360caa7092219d2355c49f07a22ff234fc13905c516661e887cc8667024402841658d3218dc2188cb70ad605920c6c3651816) (ReplayFast.packedGroup 6 0x19da1c6c1dd07191256023804d137d124e0428b650b6d11fe0478a7a838307440e581c082c706d400f81630bc111ee46f83d111a111d612f84b088e7138c1f488e488df256c1e6898488bb1ddc1e6876088b311643ac83c90ec911661e3875688a3225c1e688a888931c9c1e6872a872b05740ac8394888317642e985cb15c206cc3528218887726241e6895e884726041e7893486e7226c1e688ac840b0dcc2cc87da82f3031c2c68cdf02f2081220cc88f0ef110363fd83cd0fc90d666cd835887e722641e688aa87b7031c3e8803501dd0dde1bb826c87670f4444943a180e6088c5d68071162d0e064e7801086df2aec2f382f880e30f940388cc086b322441e38892866f33d407e43158ab6133a17cc1f11572086214fc16700910a06132840c84cf19fc3458a750bee14a429d423399660a020ffc4a304ce2c042618bd483631484350413d849a124a024c0490466012409e84b317f504f602484b303fe03b417c829f00d62abc30c825d062a04f45f081b0862b09744d8429f81da01ac0ff82f904ba2abc30c829f19450be6024855115a107fe5368048827b2ff437d404980d603b409e804905f207fc18a8755172624e218acbcf13621de43c583cf1552328c53780af06fe0d620ffc3e3126624bc5e781fe85f3012409e82f9027a012405180ed126625fc4aa8bcf0dcd012618a804885f3028c19b82f917d21d5217cc2f90ec60e5c3bc433789461d54496891902b2381217cc4a31361098e1e88c30827b01242ad81e7026e04f44ea41b18eea1d441cb875e83072acc529413d844a2acc53d404981da012409e81830636023c19389b10e1d060e09e8049011e060c6ff826301da06c40478dff05f2108c38242f981da09740478af70d02194c0ac8475089202bc12f8c5e8363023c6ff81b104c7318438041b18276023c6ff8af70d02194c0d883a10dfe098c38541b195ee1a040ac84d108e9060e09e8049011e03b420c8337136104f6076813d06361e044008155030624bc5f1418381da04f418d893310021e040aa818302760f8c110880102aa0c6c4c88d7d0332176466285cb01ee2c6c0d8418386de255209ec049011e03b457b868115760be412e813d1afa10ea09ec0ed027a023c57b868115761a0c2ae80ed03061d342a283db0ecd04f60478af70d022aec09e42f985f21f7412e87cf011e0e0469d87f28703023c57b86810bce2aec09d822107c607c4057811501ee13ac0f242f98f9e023c22c418382aa13440f9413d9afa0eca024c06b027a03b4024818305f211046ff87050e0211ec37d418381da04f4024838106360564193818317c50e06076813d14ba0126024843b088101261c08af70d022aec0248d7d0f9d012657b8681157613b41f984a70092107655681ee87e71fcc1e78450827b04f4076862d08321d8c38787810eaa099c1f98bef1885106617c8af70d020ecc6ff87010e060f4432743b38e9a1d6c1e883b2827b0d5409e438190ca1064400413d88ba03b420e83df064e1e843eb87e509e20e041c2813d0f8d107643288010d6a107222ec62d01da117457b84698d022aec6be445d95ee1a0455d8c470fba1f3c22cc3d108a3097465944418e1e0c9c3c0443b8ee21d34211c3cf07650fce3878d170f010e8e6f0858a86ef2b541bb433781da097217cc3f307450b061108c0881db3134076413f87b20b02076c423027e324c22780ed09a6137c111811b018608240e58ab6827f108c1c7845301da1994150842304f2097c035844f1c6a137c26983370c3204fc17c433789ce0d9419b442389d2199407642f98a2e0be423442c187f2305a09fc13f05822c02210c221041604dc12340b795ae02da1a3c4ab085605921a1c0c701dd0b1e09b820b0fa103b628680ed0022088421141ff955235dc65140ed8022204c0768c4d084207fc0358dbb058d03b60088813002203b4110850d084503b6626843b08421864278806b0a260b1c2e886811b720b04315834704be0d0c076443b87b20044291840a88431084110801088470f8c05d87128843139c2668b90883b13c455e8d7c81530cd428180a919f510660aa8acc88231c0c2538748846315641184347868e36e464087cb093e1fb2206c38519010fce25184a50e010ece2768af716021a041d1865909461c021d1c707094e1d321cac705079a1c0a19bcb85066d0b1606d82c48723148463b42cb926225ac165898e871b06bc6ee8da286e70f3c1e687c886c306645948a150db50d3e2548b54858f328c1638b00828b05140be43479b72129c2508c81123d0d161918a84865f2cf44c942e385c6263a18dcb4506350b1e27784f1058d0c6e49984a710010b8e0cc87fe853f2ff4148428394d22984535428197fa2192118c523046109de34d8d6f092905a626b84e115f901be0378169003d093e12789b484c3098422d845d1499098650d8459144d093e50d829f143d06463a982cb0ed905960cc86da82b7142c1cc80c7084504fe27784ed05dd03ee07d801e821714142a340118022042c286815b08321bbc0c8815b0216004441d813f07960f444298411109104fe085801102b614340b2813f10c1059608580111076056c251810b002210646bd843a82b70044085885b00d6143455788490706059441d815b0322005c287879f19b2055438e41918022042c035847f0a1e)) (q (ReplayFast.packedGroup 6 0x93c53f41898116062403341f9860a073451341f385da1f520eecb230c4107561768dd9033906ce07f89fe835f2dac2bc85b1194106561b181951435068e4f58a29143906561b380c113c5064e6848a1c82af0dac510414b855e28920a1ca1f14360a74512413f855a2892087c2b5144901a603481a303a62842051c10f0146052c0ab85210286043c0fa89cf0022028c1e2813f06e608b40cc8bab02ba345c2ec85cb0cbe10bc121867a82af050c08789cf0146055c0ea813f045a2dec5558d1682af043c051814b844e0efc0f98143021e028c62d85e9151608140f741438286028c08789cf0296075409f8b7b0bd22a2c6be84488297028c0878227077e050c22c81f302ae09f40a58c7f08c9050e4e780a3078a19740c9813f0892375c275814303b610ac25d84a90a51064e1e2865d0146043c11383bf021e028c0f98dd708ca06642158a3d048611e2087c193021e028c23884af048d064e08789cf04dd050e4e78450827f273c1f9410f827e043c0a14157939e028c20081d5095e1062087c10f13ca19240e68b8a821f043c051819f032a023c21d8193036611740ab819908dd065608780a3033e06cc0d7819483670f5400b41af835e028c0d98be108dd06ce19380a2835f273c051822d045208ac5328bc7059210d20cac0a308760c9c1dc4193939e08ac1b94157939e028c29283730452055c1c64143827e27344e78359014611640aa8462827f04fc0478142827f04fc0a1caa5139e028c1b9846f095e117209fc13f08b2050c23283f91841050e27785130d02179c55d80a3027e11644e7844903de14bc11283f9021504fe286810f05be273c0518525136205540a18359045a07bc2ed868b0a2e367c66d813e8287055429281dd08d232ac6be85d90b82172c0c98195035e06cc0a180230925043e05189cf021e09b425781f8840b028c0cf8395155a0f3426241f38eea0f343af4163811e0c9a051c9cf0145033e0a68510814730dc0b1820503e60b4405183210d01028e30c80cf15ee145c16980a2823304640cb8cf286432aec06781ef029a03b41bb42d183e630dc00880ce83e730dc168816303e60dca168cc3702c60b441028321029a344a190c52508850b4607d8205045a08a416880fb06d2088c1e28439077208f4169c37f17d908f628b8c4519b208f434542d181f60044114c953079a25f2102c06b06e6033c0f9c223078a10e4287843a82c730dc16880110cca30dc1688205065a103411584ed05a60c84114847f011e2bdc581867f0806058c3ed84ab03e60cdc19f83ac866f336c00b432183ea0042169cc3705a20cb41158011011e3162168c7e3079a1fe213ec22b078a149427984ab08562f145e886a30bce19d41ab8321078509be40883cd1029091e38a83cd0e2d043e08783b3110907ce3fa83cd0fbd058e3fb83cd0fc105861f28223175615aa07dc07307ca088c65b8bf702c60464689816101f5058e624826f0166058a07dc33705a603ea0d2c96503ce303208bc68d151e149c09881db0bb62edc65a8bac80c706940f983fd00c622ec0d2811710d2089c0d38423126a09f410c423d829a17dc2f84117822e19944cb42198a4e17b45f1814d151e085c0ed819719f1069e0d380af03e2174c55d8ae10be6120c10b41a787ca01cc1118bb7023204c457941a5900a018c45d8785095e26520cdc3eb0335045e08b81db034e07bc2ed8abb0349069e08b81db00c622ec11581a7042e17b42f381a58be60694598898083e707cc4c041a7829a045c0ed8197034233e4402411780c622ec115823d0bee018c45d822b047a0b442f9814d1576179c0f88217015e065c08b8527034e20140e18218822f065c0a68117038620140cc8994822f24d421183d1022d069603188bb16122abc4ab83cd0a4e06945a381ad100a088c1bc821984fa24d20d2c06311762c240ed8197034a20141118379037e0d7449a8063117608ac2e985db15762a2c57085f3042e086458480f7048e108c13e8526848f129c2a28246894f06940f98804887308ac03983790be62aec2f381f119d208621bcc4c9161204c40ed8439175a03dc59a41f383e6089403188bb04562d7c4cb41f383e60764672424784b225ba0f9c22307be07cc569871283e72b4c2958c8d06f226a2031c81300c5045627a822f0f85018e08a80631009045640281f3126a129c2118a9b022907ce0f98805132a091c43484a10ce62ca4545822f132e14dc68b898a83e726041e383cd03e625ba123c55b026e082c110824703b6079c402878509d6265213ec49f132907ce52a8956822f1b2c4ab4063932a018c2f48a8b022b35f43c240638332297c10b80f7044a018a020c13b07be08840e2804104f9018e3dc813b07be088408a80af022e018c5e981db0aba079c3c2880500ea055425981f3131617642528c2a89672b1c2594547804a26aa29fc3bd05a914ee6b285398efe05543ff45378442139c2908551151114be12b856c8a53128429f44bf8942066429c81f0895f07742754479894212fa1eec22b095e11e4653832714f631642b6809302460f7228ac08f1bfd14460358acc89d705542178b331af91386485822b10f913662ad82c089a31ccc115878c899f013403083070abd133637e89b302aa1eb2262cd330fb9130e0358cb284eb09d400b44b389ce29f2258c2ff05c2) (q (ReplayFast.packedGroup 6 0x2ce2043c2ed052e0622042ca1f0006277401489b516ba2864042801505ca00d450e4085943e26d45ae8a190116093c0118363143a288c5e085810b42019600189dd06d6015202cc2f31b1100d612a805b006a0a5415c82bf143626d424a8a1f144a02444a78301000a15cc30f8603050e0a2c006826100ca278c1b38087144500d612a800313ba00d4011836306d6288c4f1812d18de167c2d1857f0af2253c4da803901ce27fc1c98c7518c500d650f8059136a0e4c01a405984aa286c02c808b0006277401480510af6189418085730c060a1c006806513c60d9c511804d00b60214043c1d90c22285a042ca1b0602000c4ee8029011601442b986030516098451240658532168c180869d18d627ac5118b210a7d00d65d489d70116016412a8a1b0602000c4ee803904fe0b7c01a8a2100ca034c4ff8c63160a012a032c9e306ea175c26a89ea806b000c4ee80e701b227fc4f18c63023e00d42be405984aa286c00189dd052a0a6c1278a210072387c073839304fe275c4ff80d905be318c4e189e280470a5403280590045019651180651a1101a608089d680cb0a541798a1f13ae022c181806513c6290c034406580b6000c4ee8099025a0c3a02cc363021e2882021c00313ba026c2b985750b4e15fc07c8127142e07440e5804280ab27044f1403b85be0b9413f803f13ad00ae1548b1d0961008e52189b48007268c4d080030046275c01d802b0046275c001810d1342268c4b8402b991a01d2013cb611369008e00183fd004e286401589b5004627fc50f805505620e645104055810a253c02c8579031e288a021ca1100ca284a011c02b136a008c0138a190086000c07f89eb00aa278c12c8a1f040a01a400a82df05ca0b6c50e4069943e26d41588157049d015604f81250cfa287c4da8023010a15f42b98bc100ce253c50e82df056209545de8a20805708a450f8003004e286401580e114420ff4098841b00aa286c14d830100d203344f14069823e24f401a85aa80ab0aec1b880f28057022c50f4027804e021404382291369009e0138a2101c201544da4027804e278c015805596ba287a015c0cd1369009e01580550c12160c013806714360b7c174819280ab000c1fe85a30b621a7449e81b313d5009e1258a1e802b253c0428b5a8007287c02a8a210006103c4ff80cb13c601545108027002a287c001840f058a27fa013c015143e009c50c800300aa288420789ff01720a541828301062607e45138a1b14260aec4da80690485000e0138a1900aa287c00a80030196278c046830114360aec51281f9121a147c0358776811b000c05c8a1b011a049413740b9804e286450f8015057626d4048827c811b01545108a1f002a0a5400080350ae6023419989b4811b036c001c027143201545108a1f002a0a544ff80030576033450d89e30602047c01a861b0c3900d6301859d050e00345734003936a287c4ff80031446009c50c80551442005414a805913ae04144f5811d03f616bc2d0803504d9016604a8023129e15d42bc857f0b62019c5e08c4b05be068a01ac9b50006288c02a8a21143e04144f5811d03f616c41b882991435000e02a8a21143e005400189e3019a26d402c803513fd016600180cb13c500d614a83a311e5000e50f80551442005414a812d006a26d402c859d01722b9c4ff800315d100d602a80bd07ce009c50c80350029016614a809106061014592403585760dd2013c0551442287c00a829500b2288c01389ff006a278c0668bd7136900d604a8303080a00d44f5809f160d00d608281d513ad009e1378059144601545108a1f004e278c181840502521a7401a85a51436191c1f783a7075e271450e4027819a009c4da405980b227fc06d801500aa097c02c89ff011a278c50f89b501820aa205cc59d0539016612f8055002a01644f1808d819a0b0a02cc11f143e015451081fb0b5a15fc0ce89d7020a323c4f54055873a0052002ca25050a26d4571857700a20154002890d061a07341304035997e02fa013c10716ba275a00ac03501c226d406e89ff002a286409f8027011a01442bd8625143e06542c58a22806b288405c851f002a286401a89b5055601641078da9015e03446cf80d503da19b40f840d58172147c51080d11b3e005450c8035136a0aac02c820f1b5202bc1ed813101a9034600a8a19144200d44da82ab00b2147c16380e280b302bc05c80150a3e00d450c8a21136a0aac02c80d1090a12842e3890681a3005450c8a21006a26d4155851f033e088c4da87130ce203d44eb40c181fe15cc5a089ea80b3028c5544015802a286c02c80e1136a037406889ff0182278a02cc0151436288402c89b5054608b416f8a1f06020ab404889ff055e183412342af85be005450d80b9120a0a1c50e8005175201445ad89d6855b0c04151804b0c3e2b8c2bb8287000a2daa116c01514360a8c05c854b04aa2874116890513ae182408381050b6227fc4f5811d03f6287a02cc04300b103060608a1e802b02cc05c80430d1e094c00f8b85002a28841298a25148626d415a82ad121a1ce439e83830a3e1d12156c1cd187d005605c89a1134600540a4835e853b1a74137427d8bae09be07f89ea84db1a744f142478af6253c121c10713ad08b61518251060e30ec4a7422981b627fa102c9b5004609541298a1d1436) (ReplayFast.packedGroup 6 0x2a5c2ad80df192d0006000802714450006006803500060a5400689b50002005450e82b9143e286404882a90af618943db4003801a26d40118a19027e009c5118023143200344da8001000601942d185790552287a001c0231432005450e80430006008c4ee8a1914420d240068015143a009c511824d136a009400289ff04d217ec30085f90af62efc4a7806913d5009e006800100060dc41b180f08047287c512800313ba00344da80250002005450e82ff01220acc028857b0c4a008c4f1837106d60c7c51184051441008e00689b5144a0acc00189dd004a024402885770002094c02c8292801b00045b0800d1442287c00a8a1d0006277450c802f049a0a9c170834904d217fc31c8a2500d60e2a006c00501ce27fa000c143000a27fc50f8001001a0244025400d802a287450d89050c1a15ec00289ff0002000c4ee80a70095000600080270b3e15fc0068029004627aa014c00513fe000c4ee8101039a275c50980290112019a011c1d3142208540ec8a16801b286c00a8a1d04a20c1c4f1800100460a34013859f0c260b3c21582cd120a0a540068a2708be12345968a0300560ec44f5402b809a005450e80610006277404c8251005a158400189dd005a15fc00289ff0202275c0a8806c804f005450e8a1b13c600040118905052a0944183800d0006277404c804d00c229e450b8b2d140600b403d82cf0c2a158c0a081d11421008e00189dd002a287412883070c0a182430985a3059e29e403c8a16801b278c50d8015143a000c4ee89b5004a093c00689048003278c0008a1e801b182430685a30af61a4c637400185be000c4ee8099002a287450d8251009a00144ff806105ca0b844eb8a19179204044f58125001a024404b89b51426039c0db81bb14422844501800102822cea006c1251436005450e800d0b42133a006c125000631bc4ee4005800627740118123143e025420481350b5e1684002802b00a900160118a1f0812025400689d7004e286401c82df007e01d400283e70262005450e800313ba094c01d833b07c60cac2368ad713c6293c012821c8073008c50f8409012a005450e83090246077418e402b943e286c015824f053600e2015c015143a09445718cff143d009e002800d13ae008c50f8409002a2874015821c800b008c50f8409012a005450e83090006277414a80051436009c50c802f049a0b840158319136a187c15e85fd11ba2882013c00514360a540118a1f0812048c00189dd0576009c4da4005852a008c50f8123002a28741288085143200145108cff0c1216c40fd4085802a28741288023143e102404a830905c20c6430f8ae319fd001614a8023143e102404a8123057e0014639403981b22882013c025035d008e00a8a1d00460bfc50f40238072285c0118a21144604c400180271436013450f8121002a28740308a9880870b8450f40398046288400189dd143e103c01c8547136900e60118a21143e288c0ec8a27026200e404a840f0086286c00a8a1d04a228941448ae30c3e1872021c1d9144e005450e807b03a2072c5088a130a12188c09e8645143212b412982bb169900e651080030536009c50d402394460d8c01c8023001a010c127407b802a01e60ec81d1180d010e01989d68047288c1b18a1b002a2874001802313b900e61b18a1b002a287400189dd052a008e1b3890500f2278a00aca1f008627fc01c8a190046000c4ee801506c60d9c50d89e306020a5c5a78079953e31c200ac04313fe287c04a8a230246102409a80150b55010e0218a1e80b3287c4da8091008e17d450b812b08c207e40e38b691421010e01c8a19004600542b982a901ce26d200ac0391432008c301859d017e005450d4023801a275c021807300062774510800d13ae010c1798a19069200bc50f82a705be008c4f5809b1622166c300826b086e059c001800d13ae010c1798a1913ba008c4f5809b05be287c5108b11005e0a9c1a4859b0c0209ac501843d1449010e01c8a190006277401189eb0136288458885930b4e010c4ff82d9074e03e403c81250b2a278c025c0d31369010e00189dd1442008c4f5809b023a2b6450f4039801a01644eb4023801a275c0118a23020227fc1de8c2d1432287c510803905be1354153800313ba0d24017824904b609a450d85fd0c3e012a01cc00d13ae288450f8023144604044ff840f077a30b450c82a7000627741a482d50cd6092403d8a1a8047287c00689d71442101408089ff0246025409a85b30c4a00e450c80230b1500e604a8405024604d42d98625054e162a01ac9b51442287c0018b1513b9008e14d8023143500561b180651445003650f808b0006277401480351442005450c82a7069206740f98581001a165a00ac0351442287c00189dd0052005450e82e505fe052c0c44015810a094c01a8a21143e000c4ee8029004600545118405060606244d582df136a271c01c82bb18d1009e1b880ee802b02140118253004e000c4ee8029129e005416f89c70a7e0e9c02189ea810b00d45108a1f000627740148a1b05360c040c482df05ca362450e4035943e022c00189dd005202140468a1b010e2864073803513fe036450e89e305ca31c45b38066810f0c04043408d8116000c4ee8029057a0d8c1b58a2313c6019404c859f0afe16f40ce80670162286416f833b0072)))) (q (q (ReplayFast.packedGroup 6 0x1f402e8061046e071c25a85490142279c4fc89ed000e05fc4f0800f06e227f204ac089011a08ec008806f09de15042828095013e073c0a381d303a206e405b8339014327146738476813f1534290805d00c2016c02f809b133627444fa81bd159e0b7204dc089011a08ec008806b0a2e0dfc282806100be2b5c07e89db0133271451740958112023411d801100de13bc2a0852d0a010056044806b0a2e0dfc00a408d939e0a8435f8b9d011201ac28b8383155e1af2044c2a1011a30dc36180950d6e1b9402e805f16fe2e5466285e7015e05342f985e30111025661b805d00be33140aa86ae80630d9401840898d9e0f3c0448b7681232dcc5c08668811b0a84030805d011a2f2c36f80910dae19042b4409197960254046809117961b7c02e80610c820eda04ac1b10df102465e586e4811b0234110855709ca3022046c52307b21bd45bf85eb0cbe2dcc20586e881172abc0514089893e1bd2043cafb07fe2afa042c9cf02c6004203dc86312fa25ac08a899280f30d3468784a3125101d61ae8d1280df023c289406d951e2f8c29381db029a17b405581be80d312742614067923603b2032c22b034d011607d804480b330dc01dc065029a00ec39b8743093e01645f1406580761cdc3a1849f0e8a01ac032801101da083c0148747085213b40198a810d0219fc12f8807077501661e7805880cb1d1401d8049029a07bc54587370e8601ac24f8b0d17c615143a383cf0e760fd439e403b80ca00ec02cc2a10e7900ee1fe874500d6019c1f0805905f609ec3a084ef0a261a0433f8abb06b600ea02cc06b041e1d1c57b86810b1e194c02c802880cf1d1403587230e7a1ce405183831946019c0148327047a1bfa033c0fb0de101963a2806b00ca1d1c29b820e80cb14d40328017005101963a28af70d02163c329805989da0c9c37f8743008312741d5403b83de189c0a68425007500ce0478af68053019401488270066147443c40338e7e0104271822b077e1efc0d380b5043100a6271822f005221e402c85d303de053401985df0bce085c0cb811300d900ce02c85d303de0534014887909c608bc27a81f702de1cfc0aa87bf03ce0714019818480b32b84014887903ea019c032855310e2059a014c0650052138c35186a91576179c2fb81ef14e22c240a6834100b100a62718c9f07ce0e944778473073e00a2033c4e3104e29240cb811300d21efa032c4e311fa038c0478b0d029a019443c806700db1f4c3df406783ce2eb4024406589c623f427680e3011e144c34585f70d02179c586814d0456338c584852f00b3065c0ed80648083138c02088790456016447e80e309da023c5868ce30ada05340cb81db0342019667c87be80b3138c0208879045613dc271804110f208ac0d38223119627943634041878a016410f80651756148c47283c7079623bc46580730081019602c84e311fa038c276808f0a262c340328681029a179c055811280b3138c3df80590f7e019c413806991f6138c5bd8a9d0bd1019e3df855b041a1cfc0b38155133e019c56288d880cf0f441c488ca80cb138c117882709da023c2898b0d14ca1a040a680af0bce008c024405991fa038c04787d31619015625582f0804f18ac31e802680a30e3c00b404d815e082c026402f82ba10a4250819903de331422385d90ba600bc2e5865f15c2315c21784970932085c04482e90616049c2b2404d826e012e1ce834280870dfc28c403f82b21db201dcb9901d900e625084c2806f34c43c08155100100d6147850706fa132c0b484db09ba01ba016c13310960b5a015c171000100a659b833109fa0e6c69389b8804f0c8c0504025937a2e240a686810bce008e1f2822300e604640e1401d986e252c00683808037123c00cc22b08fd00364a5808f014619944a68cb3001a1f6c4a48c7d093e03ec487400d8eb200344a284a501462f92006c00d033e0064563801a80330064449800d0a3a210c2ad872914b60844000401b89ce2cdc2168c4d09f613fc1af400d80362534051894b003a023c0068cb2803b252c421801d019e313200ec7591296251c2348caa8037252400c88930eb205540f785d315c2375c4fd8947044a10ac1a78528803325242578758801b12844a44005800631341cd8005089e10c4006817d03022a5c2ad8212801b114c22782790c6e06ac5c282a109ba34841b283fa800b0e6c31b80ed000a1c341118a9708ce12dc0e981be800b18dc076839b0ea602ec3b083d1089e1e246268063084a0014006878c800b114c13c844f073618dc0768b8501761d843c484d309ba001200ac3f7182900362558753093e0592002c75307a2127c1ce80c502be2fd43b6819107ce0d12001c00308a6113c15d8279057e26ec0628b848007273c0018037170a113415d80d7003a00340eb87090736139c0e68b3109821534002886f07f633b2002c54d042608e40088004801b000c0eb8709006e0e6c5c280d7089a052415d84bd097215342ad81cb040e0044109800580c6014c006400389ce000c15f82bb089602a40628c9913b6135c002400d917a2912002c0c5152e15642aa83fa800700dc001839d018a113426f89bb1522001405980ee800b0cd400d801901b62a5c056852d082e15345ac82f50b0e0fea001c39d0036075c01b80030a1603241b685f50411000e06280e50736) (q (ReplayFast.packedGroup 6 0x24e57b868b0bee19fc53a86810bce0d5c6718ca7157e2c2400c812901260c442e14043805e01ac4b48af714ca2c3434080af029a179c011891d08d600fe24f864e805f010c4b5803f12e6010c4b5802f12420a945578940808700bc4908043093e25ca021c043005e0a844098089010635b44528219044a08ac0858032808700bc1508d6d174a010c576806280871fbc01782a11ada2e940218033068e25ca021c0a7114a156c3f7802f054235b42818042814f029c0548032814f1fbc01782a11ada08ac5658972805f02ac29a802f12d60a8400b80fb071e0cdc4b987ef0146018c2508346805f029c01781a50fdd00be05389730dba10a42ad815d005e172457a84be814f02ac452822b014e069c3f740a78156229411580a6815714ac01983e50722143c11088a5015319943f78855044e029e1df876c814b1a2c2fb86810bce132458481e11c2d019e035806714962b7a034c52500d21fa2021c04312e502565e78933189e24e202cc523002900a61f48323140d002661b82a1014a00a402c80090052025400b40a580120e040378683014a022c339845700eb0e040378681157601d2052c009070201bc3408437016a022c327403b994e04c401d400789da01bc33f8a750d022aec04781ef157e338c00c800702a6066a022c32307d211d4640403b84560be2004c03b0f8a002404180e28013002401d87c506f6005a004c00911d600a415088f5078e0d4401d87c5041e242c11183e5087221f42ad81e7084100ee00488eb0076156c02280e3054223d41e380171bae018c48385030085011602280598cca005a022c00911d600a4252815d17c60f241e388df06aa23d201dc03b10fa199427083bf00b100ee00488eb0c6a0a8447a83c71652241a004c0450f8a0294014815d094a083c48581ef157617cc5f1803b01462954004403b808a1f14052802902ba07bc55d85f30ba62b84107890b014e0026004803a814f01143e2813b120e079411289fa814b01143e282a1002e375c2a68aaf00c6241c28180a30085011602288d10a460f641118713014e00a425180a517c5029e468847b079e1bcc47a4045955e078c02240a582b200ea038c07102d50286332809480fb0e1403e409f80f2193a04dc18d116502660d4864e812b08d40084091884e10ac4c7408d8c96104a041c813011206d40468083035608e2041c21302fa0004008806304462de40298a4508b6291c0e981e3037e28cc0a68187010502360448c210392005a044c37b0542204c044808d00620fea046c55309fa146428d8a5b06ce19bc2da820881130dec4098c370112084c0f58016811330dc00b839d1926000c06280a501e1020e38f87331c161e3202ac4f300a900c629183d902c2088c018402b986e0234408872701122254041889704260514015408d8cca02343d38c371136227415080a300722262046cc37113622740418897011a0534393848116190236150801d113a02341f488910a4630dc44d8091112a058407640918106226461b889b0542028c44b8d0b1a0e1a02046cc371136227404188970e4e120463d8cba811305640418897011211f4393408997762262041c2a11132028c04187a701122f8c24f849d110203ec44a4089829a3134643408389422f8c0a6815d189a2252021c42b008501fe57f806e80fb0e1c00e406f85421994557808f0a2e0dfc03784ef15ee14346d482ef018e0a3c5f58cd519d9001e00383dc809f001c0274077800e020a030c0070b11017e003859080bb001c595405b800e05d2021c4a106c100ce019897700860e6c476403380d6016c4b680330fe21434150805112ce028c4a18383194612844ba405b806602143f84033806625b407d803312da03b40a68aaf1526248c3538974806700cc02d404380861dbc61b89770916145c340865300be25b40ac805c80bf30dc14a801680bb313c4ba4043808625dc1c2805b955e250a019c76f006605644bb848700b62b4c702896680b723b41c28cd880670e6c476876f091205645dd8974805f001c01740159892258c42e400b815e008a004c0eb10f9001e5ce800700660224046823b00160042003c007002a00cc366808900d61b8c1cb8008806702440034015800e0224046823b002201ac02e806100b62dcc33186670d06195431f803300de145c319837f04be299c02f80150db215a40ad843280bf018402f80a31745016e044805b0dc601ac03b8b9d0a2d01de04483830011016e044808d047600445cd8681001700cc00a86f680132abc36a40078112023411d80110012017402f800700161bda004c0070112023411d80110012198c341803300de1bb4277805b0a810026044808d0476004400380090a82017402f805b0dda002e019800b0d01016e044808d04760044007c42d05ed002e2f3821a8013018402f842b0936126437684a1093e1aec07d86d0800f2e74044808d04760044035851705a60224046823b002201bc2778077001601fc03e805d00be001c004800f013627bc4f981fd051a17bc4ef400f811201ac030805f01310026044808d0476004403784ef01360224046823b002207d4004805d00c2016c02f89d113ea27a461689c502ee27c44f989f702e616fa003c089011a08ec0088505039e001c11b80b6800f073c04a8089011a08ec008806f09de15040fa807700fe) (ReplayFast.packedGroup 6 0x13c65989b10ec607fc3aa404f814212742518021008f24e46308750805b00840248027829a008e585806e804301d4005401f80de1a2c2fb8b0915ea0062005c9cf001500761ab8abf01ee0f9c1d488c3005d002e00e8abb0702023c037867f01422abc042801f0016127440581ef188e0292005caaf003a0284042864f01460e04047806f0cfe007c55d8653001607c440587e5069618ca00fcc0f0f6a1ec4015864f09da0cfa005c08f00150076340806f0701002e1158b031966316409883c5198d001e017806f0d06151403f83d307922b543a44001826e004409b8139155e0284051813100de1a0434586830bee002c0008383005619cc11f824118f2076c0428c35093a001c557801c800f00ac05086b1000e1f9200ec3a11229002e0638aaf0272002c00f80a106fe01f40048beb051e3372005c139155e007403786810bce2aec09b813103de07c400f807b067a02c40ac8263152a002c3a7401f82722abc00e805100de1a0431585e71576023c09b80a1014604c400f8085183e008405f8c810016062c442803b1259008655d81ef087e193a00fc139000204c409b80a1012100060988139155e04dc028809300de1a2c2fb86890c9a1a0431585e715761a0c04780a1014610540468303003e000437588b717ba090411f80af012e04bc02f864707e22d5c64081ef05d605340d6893300462002000c051026204e4557806f0d1219340518415011e023418183e7018e142c0fa86c507da00bc2918cc3066226e41ec8b83182e0e7407480e70da6040422a809900120c5c0bd80010402342402d81cb038201c431d401f80de1a243268131155e04e40518415011e023418183e70d0e183c340862b0ca6031c28580270d8a0fb401785230c2e330c19889b907b2305c1ce86d304b602640048285003e0c5c1328c65056e00841a984c7064a0274023804f088a053c0304027826e2abc09c80a30142023c03786810262023404286890c9a1054181868b0bee18ac55d80270d721ed4016823f025e017432183f103de30e43274027955e04e4051808f026202341f380c70a16009c661833107b203a41e08c17020205ec0e08200804f2abc09c80a30142023c0378681072e00bc03f8027093a24e2049c08f0a1a00ac0068093013e023c03786810142304c11e8c351231027e01580a112aa21ac581409380de1a2c2fb80a1013e028c05080850fca1a54652405180de1a0c047813702722abc05080a3026214c41118109020601440428673093a02c405f80ad0f4e1ac43f289bd02a6024a05fc7fb18261eaa056c06f0d0218ac04780ac8163021404780a10a1a2c7c6538b1280a301bc34585f70d022aec34180a1014619cc04f805100de1a04315808f012202b604683e7170600bc1f48c8115860c6a04fc02b18f208fa048c8a7182625fa03dc50d02da13bc5a1808f0142173463c8383194e25fa032cccf013e1a0202bcacd10c9012e0f38aea8087010c1ef8065116a04ec05f8993015a218c117822106de1a8c633804300ca1ab445a4043808602c40178065116a082c063804b001202fc4be899304422abc09b895305062ac45ed8931015e3664641404b80ca22d41ce80430416012c0bc8057058d012e05f89931a06018c03288b50086082c058802f155e04dc4a9804b064602bc0f885d30122189a021c0bf1326218c11784f512fa019445a8043155e00bc03d8953005215c435185e7042e12444c74065817e0a8411d832f1326019406487fe817f2abc4a980b1005e0c8c2a68503017e24c44c789cb05962a1c69783e70cbe375c2a184a904ed02fe11a88b5131e143c06087fe81630f6402188b50162032c49880cd065e02fc55783d112a503360588331008622d41ec80cc819702c41988043116a0f6406580cd87ea0fe453180f70e4202fc5a880a3015e3562065c043116a264c19781a70ffe010c45a822b01930efc3bf40b1995e010c45a8523044602c42a6899301560192060c4af0efd02fe5478be30d22149c3468ae10bb604c410b82f90342088c3ff40bd844201a62ad8068815b22d405e88b50ffe02b44c782e30a72059c3bf84eb133a076c0e887b8817b04ec1058bcc80cb08ac1118aaf014601944e5806c81770c8c1e682e6817321b41178998801707bc0f8814d001502de29582c0816b14ac11840b18a563022056c52b0ca102ae2958c8c813314ac0f440698a5614ca028c3830839010e29584d880832e2459740338a5608842ad81e703063024017cc37008200cc050802e8083273c0178011005e010428a8099008214d4017803900860a8402880a28087010404c8199005e023c4e78ce3114101060208069044600bc03786810bce2aec04789cf03de053468980ed1142010c1ef803a8083026424e802f09da01bc340858f0ca6023c0348041139e01fc05581a906aa358a055c02f00fe0f14034822300de1a042f38abb011e00ea034c9cf0f520264017806f0cfe29d40478535194e006455f84a909561fac055840715f601a4317801681570a843f34099813200bc037868b0bee273c45187ed01d61daa04ccaaf0156088c017806f0d02179c55d808f139e07bc0a68d13015a01fc04c83c5007502b64e7802f015a22842518882815b01bc34085e71576023c276822b007614b413340ab805e02a6037868101f6029e076814d0ba9))) (q (ReplayFast.packedGroup 6 0x149c2ed8007000200240f740078006028c00e4003800e00e4003800d008a02240018c93001500364098007035600340108018801b001c007800d03ea0054022400f800e008401b400d800e003401082a1004d00360068045001e08ac010802a801f0c8c021800f009500360108032800f0034000849d000d00360068011062a1132006c01f002603ec0d5800d0035007e07d800d003d004e0088013000e114c025814d00a9008624f8006803b2f8c0a68005800a002a00bc1590001005661b8082802706ac19b4011835609d2006c4a1000d002e0d58016801305640064007955e06ac0058025002200240178013002a0074020803907ae08ac00b833704ea1a6431b804b05fa10c401e84f301ae185c1f3853d0d5217dc003401580260024017800b004a06ac00883d9044600c421c8044800f03ac003401380260074005802503560044115800b004a0efc0034013804606ac008800b004a08ac0d3802d07a20862004c0230542004c1e481ab001600940088009003a1a44570822b17c6095c5474009835600441d3803b0792002c01283b501ee08ac00580250042045c3468aa9005a04c405780090222103c1a48d9480270e9c0098041002a0112009c029036a06ac00882a10042008c191800b004a020c044822b002e324c0618013008600d4025404389e6179467e86a2805306ac00882a10042008c00580250072005c19b8699009608ac21284f3005100060008042809700040314049800214ea023c00109a1011600089ca80830004657403f8002014a01dc001199900e60008d84806f000448b4033800220f2016c001126d00ae000888c804f00044954025800222fa011c00112b500860008984803f00043d9401d8002202200dc00110190066000893a802300044cc400d80021cca005c81300022024006804302ba32bc2ad800b130a02dc01783c717c5002e000800b10120034021815d195e0f7c09d81ef0882076c3dc855b1631002e00081ab0172156c005400d854200040d5800d0116156c00b86971b0a0134554400d800226144368001035626642ad8017016e1a5c0178d850229002600081ab130a26640178ccd0175001e00087888007185c01740018702000400180a10ab601bc3408abb0a1a005c34b802080070284000850d002e004403786811576000c1ea80208007000405480108003001c409829f000e0004409813b07021564050806b0006107c1f3800918b2002e1128080801301bc3408abb001635f44004007870200040508003001a02ac02c800b014200041c0800900060034111806f0d02179c55d83df00d6001c194803b0135001e00580a1005e01bc33f8a750d02179c341864f0a8a001c443801d12650036005806f0d022aec00f800d0035002600580030142000429180ab0012088400f83a7070201bc34585f70cfe29d43408abb07fa002c00d8b090032132455f80eb03be0c4409186b300ed007e4c88801095e22da00dc00b1afa1eb2004c0b5000300240008d130036000400480a100920044037867f14ea007c340800b004622cc01f8886804701bc340800b0c9e0ca403786810bce2aec111806b0456333c01783d90075007e0058525003d006e0008009014201ac005897f15ee1a0433f868b0bce29d42fb80230092006c453801d0145008e0058073175a07140ed820280370284005897f09da01ac03c8b00800302840048027029a088c005806b0022156c55781e7009613e405b80a3005e006c148800109e2091402b8513044a019200dc011155e028c0a6800b00d60104340867f0ca629d4119804b0ab613e40358095006601e2004c0a1000600240518023002201bc340801b0c9d008e00480a301420a7c2ad80b7005e0e04037807f0d021c6455d862b0c7a07bc20e803707060112004c38107c600241108ac700d1002603786811576107433f8a750142000c011827300120e1c012801b8e6a01bc34085e71576002c6be88010ffa006c70b4025801602840358003004a22dc2668b0c804b002c57d8991095e2002011c00b04ba193c00fc3cf125e021c4434003803e0ff40058003155e0284051875b0f020e0c5ee8b89015e1a04315863d00460f9401280450e0e00bc21a8523017a1cb2011c00300162abc0508781003e1d6c1c189bd029a0ff40518ca517121d34024849f014a1cb2001c00301f60f5405084e880070284286801701da053400f83fd155e028c050850d00460dfc1c1876317c62c34208808f1026000c1098c9301660314078402381da05340358cd8803f0a841c0806f0d022aec0058771003e1cac0118705005607bc0a680670142028c3bc8039014900ae0058771070201bc05386808047002c3b880a9070100861ae80ec803f204c3ba82350ef2002c3b8838100de1a0455d870503de00e40a680a300ce03b2006c559003d002e5578381005a01bc340862b01420084286804f0012008c01782810056002c03e800d008e09c448c404780de30d4340400b805a01bc340862b009e0024011802f050200ac050800b0042088c2f38abb0d06023c1ef8d1100762462011c04f004210dc02383bb02b2008a023c021008e01bc3408653011e18cc286800b044602d4006806f0d0230d448a40478016008411180b5009e002403e806f0d02194c04780a1183a307c023404f95a60284051808f0042) (q (ReplayFast.packedGroup 1 0x4051800317c600160a680050091000600180010542028c0d5822317c601b40a68225007e011c00b800b089e07ac08d86071925000615080030146) (ReplayFast.packedGroup 0 0x186e2abc001800110260012001c2a10146000c5f140018542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20840 : (runProg 6 (evenMask 217) (s20840,get4 s20840 0) p20840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h84 h87 h90 h93 h104 h107 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s20840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1388,Z7490,Z1388,Z1388⟩,Z2456,Z3641⟩,⟨⟨(R u7 Z315 7),Z5598,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1762,Z2675,Z3859⟩,⟨⟨(R u78 Z680 78),(R Z5698 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u7 Z1984 7),(R u121 Z3055 121),(R Z5062 u84 84)⟩,⟨⟨Z973,Z5845,Z973,Z973⟩,Z2253,Z3375,(R Z5182 u84 84)⟩⟩,⟨⟨⟨Z35,Z5444,Z35,Z35⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z7593 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2505 u104 104),Z3692⟩,⟨⟨(R u1 Z405 1),Z5626,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1826,(R u62 Z2781 62),Z3881⟩,⟨⟨(R u7 Z713 7),Z5730,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2083,(R u126 (R u121 Z3151 121) 126),(R Z5101 u84 84)⟩,⟨⟨Z1077,(R Z6410 u28 28),Z1077,Z1077⟩,Z2279,Z3425,Z5221⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7737 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2581 u58 58),Z3741⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5649 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R (R Z1865 u104 104) u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z4451⟩,⟨⟨(R u1 Z817 1),Z5766,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2143,Z3255,(R Z5133 u84 84)⟩,⟨⟨(R Z1126 u118 118),(R Z6844 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2344,Z3512,Z5253⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5495 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1723,(R Z7792 u116 116),Z1723,Z1723⟩,Z2632,Z3803⟩,⟨⟨(R u76 Z587 76),Z5671,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1925,(R u121 Z2963 121),Z4655⟩,⟨⟨Z897,Z5817,Z897,Z897⟩,(R u107 Z2219 107),Z3319,(R Z5155 u84 84)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),Z7182,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,(R u126 Z2391 126),Z3575,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5308 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1393,(R Z7520 u116 116),Z1393,Z1393⟩,Z2463,Z3647⟩,⟨⟨(R u7 Z337 7),Z5603,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1788,Z2682,Z3863⟩,⟨⟨(R u78 Z692 78),(R Z5704 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u7 Z1992 7),(R u121 Z3059 121),(R Z5068 u84 84)⟩,⟨⟨Z980,Z5852,Z980,Z980⟩,(R (R Z2264 u12 12) u43 43),Z3384,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5449,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1556 29),(R Z7643 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u57 Z2512 57),Z3706⟩,⟨⟨(R u65 Z427 65),Z5633,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1831,Z2825,Z3886⟩,⟨⟨(R u7 Z720 7),(R Z5734 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3195 126),(R Z5119 u84 84)⟩,⟨⟨Z1086,(R Z6596 u116 116),Z1086,Z1086⟩,Z2299,Z3445,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5469 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1659,(R Z7750 u28 28),Z1659,Z1659⟩,(R Z2586 u58 58),Z3759⟩,⟨⟨(R u107 Z535 107),Z5656,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1871,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4507⟩,⟨⟨(R u65 Z845 65),(R Z5770 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2151,Z3263,(R Z5138 u84 84)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z6867 u116 116),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u62 Z2354 62),Z3530,Z5258⟩⟩,⟨⟨⟨Z270,Z5501,Z270,Z270⟩,⟨Z1734,(R Z7838 u116 116),Z1734,Z1734⟩,Z2655,Z3809⟩,⟨⟨(R u76 Z591 76),(R Z5683 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1931,(R u126 (R u121 Z2997 121) 126),Z4687⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5824 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u107 Z2223 107),Z3326,(R Z5167 u84 84)⟩,⟨⟨(R u121 Z1276 121),Z7320,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2404,Z3593,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z1439 76),(R Z7568 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2475 u64 64),Z3661⟩,⟨⟨(R u7 Z341 7),Z5609,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u107 Z1805 107),Z2726,Z3873⟩,⟨⟨(R u78 Z699 78),Z5711,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u7 Z1997 7),(R (R Z3092 u58 58) u64 64),(R Z5089 u84 84)⟩,⟨⟨Z989,(R Z5859 u117 117),Z989,Z989⟩,(R u107 Z2271 107),Z3390,Z5210⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1584 87),(R Z7683 u116 116),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z5638,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,Z1836,(R u120 (R u87 Z2858 87) 120),Z4213⟩,⟨⟨Z758,Z5741,Z758,Z758⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3209 126),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z6804 u116 116),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2313,Z3472,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5482,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z7757 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2611 u118 118),Z3775⟩,⟨⟨(R u76 Z576 76),Z5661,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1897,(R u121 Z2952 121),Z4551⟩,⟨⟨(R u26 Z869 26),(R Z5775 u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z2161 u58 58),(R u126 Z3294 126),(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6920,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u62 Z2365 62),Z3546,Z5263⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5508,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1746,(R Z2662 u116 116),Z3830⟩,⟨⟨(R u76 Z596 76),Z5688,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1950,(R u57 Z3022 57),Z4703⟩,⟨⟨Z926,Z5831,Z926,Z926⟩,(R u107 Z2233 107),Z3341,(R Z5172 u84 84)⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7335,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2427 u43 43),Z3614,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5438,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z7589 u28 28),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R Z2501 u104 104),Z3675⟩,⟨⟨(R u1 Z389 1),(R Z5613 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1820,(R Z2744 u61 61),Z3877⟩,⟨⟨(R u78 Z703 78),Z5716,(R u78 Z703 78),(R u78 Z703 78)⟩,Z2052,(R Z3118 u116 116),(R Z5096 u84 84)⟩,⟨⟨(R u29 Z1032 29),(R Z5871 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u107 (R u76 Z2275 76) 107),Z3417,Z5215⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5459,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z7728 u116 116),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2564,Z3729⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5643 u117 117),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,Z1846,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z4249⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5749 u117 117),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,(R u121 Z2128 121),(R (R Z3232 u61 61) u64 64),(R Z5128 u84 84)⟩,⟨⟨Z1108,(R Z6829 u28 28),Z1108,Z1108⟩,(R Z2320 u61 61),Z3501,Z5248⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5489,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u65 Z1695 65),(R (R Z7764 u28 28) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,Z3782⟩,⟨⟨(R u76 Z581 76),Z5666,(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u121 Z2958 121),Z4587⟩,⟨⟨(R u26 Z879 26),Z5782,(R u26 Z879 26),(R u26 Z879 26)⟩,Z2186,(R u126 (R u120 Z3304 120) 126),(R Z5150 u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z6992 u28 28),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u126 (R u78 Z2384 78) 126),Z3568,Z5269⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5592,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1754,Z2668,Z3839⟩,⟨⟨(R Z621 u14 14),Z5693,(R Z621 u14 14),(R Z621 u14 14)⟩,(R (R Z1974 u104 104) u118 118),(R u121 Z3045 121),Z4731⟩,⟨⟨Z958,Z5838,Z958,Z958⟩,(R u107 Z2239 107),Z3355,(R Z5177 u84 84)⟩,⟨⟨(R (R Z1364 u25 25) u28 28),Z7347,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u107 Z2439 107),Z3620,Z5296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5303 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1389,(R Z7491 u28 28),Z1389,Z1389⟩,Z2458,Z3642⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5600,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1763,Z2676,Z3860⟩,⟨⟨(R u78 Z681 78),Z5700,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u7 Z1986 7),(R u121 (R u107 Z3056 107) 121),(R Z5063 u84 84)⟩,⟨⟨Z974,Z5846,Z974,Z974⟩,Z2254,Z3376,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5446,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z7594 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2506 u104 104),Z3694⟩,⟨⟨(R u65 Z418 65),(R Z5628 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1827,(R u62 Z2789 62),Z3882⟩,⟨⟨(R u7 Z714 7),Z5731,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u57 Z2089 57),(R u126 (R u121 Z3156 121) 126),(R Z5115 u84 84)⟩,⟨⟨Z1079,(R Z6412 u28 28),Z1079,Z1079⟩,(R u76 Z2281 76),Z3427,Z5235⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1655,(R Z7738 u28 28),Z1655,Z1655⟩,(R Z2582 u58 58),Z3754⟩,⟨⟨(R u76 Z522 76),Z5652,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1866 u104 104),(R u57 Z2939 57),Z4463⟩,⟨⟨(R u1 Z823 1),Z5767,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2145,Z3258,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R Z1127 u118 118),(R (R Z6846 u28 28) u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2346,Z3519,(R Z5254 u117 117)⟩⟩,⟨⟨⟨Z247,Z5497,Z247,Z247⟩,⟨Z1724,(R Z7823 u104 104),Z1724,Z1724⟩,Z2635,Z3805⟩,⟨⟨(R u76 Z588 76),Z5680,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1927,(R u121 Z2964 121),(R Z4659 u117 117)⟩,⟨⟨Z909,Z5818,Z909,Z909⟩,(R u107 Z2220 107),Z3321,(R Z5156 u84 84)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R Z7217 u28 28),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,(R u126 (R u78 Z2393 78) 126),Z3579,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5309 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z1426 76),(R Z7522 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2465,Z3649⟩,⟨⟨(R u7 Z338 7),(R Z5604 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1790 u43 43),Z2686,Z3864⟩,⟨⟨(R u78 Z693 78),Z5707,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u7 Z1993 7),(R u121 (R u107 Z3060 107) 121),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z982,Z5855,Z982,Z982⟩,(R (R Z2266 u12 12) u43 43),Z3385,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5450 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1557 29),(R Z7648 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u57 Z2518 57),Z3708⟩,⟨⟨(R u65 Z431 65),(R Z5634 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1833,Z2836,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5736,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2115 121),(R u126 Z3200 126),(R Z5120 u84 84)⟩,⟨⟨Z1088,Z6793,Z1088,Z1088⟩,Z2302,Z3469,Z5240⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5471,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z7752 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2596,Z3760⟩,⟨⟨(R u76 Z573 76),Z5657,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1879,(R u121 Z2949 121),Z4535⟩,⟨⟨(R u65 Z847 65),Z5772,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2154,(R u126 Z3291 126),(R Z5141 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z6874 u104 104),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u62 Z2356 62),Z3531,Z5260⟩⟩,⟨⟨⟨(R Z271 u14 14),Z5502,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1738,(R (R Z7844 u104 104) u116 116),Z1738,Z1738⟩,Z2658,Z3823⟩,⟨⟨(R u76 Z593 76),Z5685,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1936,Z3018,Z4689⟩,⟨⟨(R Z915 u90 90),Z5826,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u107 Z2224 107),Z3327,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u121 Z1277 121),(R Z7322 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2409,Z3594,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5435,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7578 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2477 u64 64),Z3663⟩,⟨⟨(R u7 Z342 7),Z5610,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1814 u67 67) u103 103),Z2735,Z3874⟩,⟨⟨(R u78 Z700 78),Z5712,(R u78 Z700 78),(R u78 Z700 78)⟩,Z2032,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5090 u84 84)⟩,⟨⟨(R Z992 u28 28),Z5862,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u107 (R u76 Z2272 76) 107),Z3412,Z5211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5456,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1586,(R Z7688 u28 28),Z1586,Z1586⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5639 u117 117),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,Z1837,(R u120 (R u87 Z2860 87) 120),Z4229⟩,⟨⟨Z778,Z5742,Z778,Z778⟩,(R u121 (R u107 Z2123 107) 121),(R u126 (R Z3210 u118 118) 126),(R Z5125 u84 84)⟩,⟨⟨(R Z1102 u30 30),Z6807,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2316 u61 61),Z3475,Z5245⟩⟩,⟨⟨⟨Z164,(R Z5484 u117 117),Z164,Z164⟩,⟨(R u65 Z1689 65),(R (R Z7760 u28 28) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2612 u116 116) u118 118),Z3776⟩,⟨⟨(R u76 Z577 76),Z5662,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1902,(R u121 Z2955 121),Z4571⟩,⟨⟨(R u26 Z873 26),Z5777,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z2162 u58 58),(R u126 (R u120 Z3301 120) 126),(R Z5146 u84 84)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6926,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u126 Z2377 126),Z3563,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5588,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1749,(R Z2663 u116 116),Z3833⟩,⟨⟨(R u76 Z597 76),(R Z5689 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1957,(R u57 Z3029 57),Z4707⟩,⟨⟨(R Z940 u23 23),(R Z5833 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,(R u107 Z2236 107),Z3351,(R Z5173 u84 84)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7336,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u107 Z2428 107),Z3615,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5439 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z7590 u28 28),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2502 u104 104),Z3689⟩,⟨⟨(R u1 Z392 1),Z5615,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1823,(R Z2745 u61 61),Z3878⟩,⟨⟨(R u78 Z704 78),Z5725,(R u78 Z704 78),(R u78 Z704 78)⟩,(R Z2053 u56 56),(R Z3119 u116 116),(R Z5097 u84 84)⟩,⟨⟨(R Z1046 u23 23),Z6246,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u107 Z2276 107),Z3420,Z5216⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5460 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1606,(R Z7734 u28 28),Z1606,Z1606⟩,Z2573,Z3733⟩,⟨⟨(R u76 Z481 76),Z5645,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1848,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4251⟩,⟨⟨(R u78 Z800 78),Z5752,(R u78 Z800 78),(R u78 Z800 78)⟩,Z2136,(R (R Z3233 u61 61) u64 64),(R Z5130 u84 84)⟩,⟨⟨Z1114,(R Z6837 u116 116),Z1114,Z1114⟩,Z2334,Z3503,Z5250⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5490 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1698 65),(R Z7765 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,Z3783⟩,⟨⟨(R u76 Z583 76),Z5667,(R u76 Z583 76),(R u76 Z583 76)⟩,(R (R Z1922 u69 69) u117 117),(R u121 Z2959 121),Z4631⟩,⟨⟨(R u26 Z881 26),(R Z5784 u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,Z2187,(R u126 (R u120 Z3305 120) 126),(R Z5151 u84 84)⟩,⟨⟨Z1182,(R Z7032 u116 116),Z1182,Z1182⟩,(R u126 Z2386 126),Z3570,Z5270⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5594 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1755,Z2669,Z3840⟩,⟨⟨(R u78 Z632 78),(R Z5694 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1975 u118 118),(R u121 Z3046 121),(R Z5058 u84 84)⟩,⟨⟨(R u87 Z961 87),(R Z5839 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,(R u107 Z2240 107),Z3359,(R Z5178 u84 84)⟩,⟨⟨(R (R Z1365 u25 25) u28 28),(R Z7353 u28 28),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R (R Z2451 u79 79) u103 103),Z3632,Z5297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5305,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1391,(R Z7499 u116 116),Z1391,Z1391⟩,Z2459,Z3644⟩,⟨⟨(R u7 Z335 7),Z5601,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1765,Z2680,Z3861⟩,⟨⟨(R u78 Z683 78),Z5701,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u7 Z1987 7),(R u121 Z3057 121),(R Z5066 u84 84)⟩,⟨⟨Z976,(R Z5848 u117 117),Z976,Z976⟩,Z2256,Z3380,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5447,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1553,(R (R Z7595 u28 28) u116 116),Z1553,Z1553⟩,Z2507,Z3696⟩,⟨⟨(R u65 Z421 65),Z5630,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1828,(R u62 Z2790 62),Z3883⟩,⟨⟨(R u7 Z716 7),Z5732,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 Z2091 57),(R u62 Z3191 62),(R Z5116 u84 84)⟩,⟨⟨Z1080,(R Z6534 u28 28),Z1080,Z1080⟩,(R u76 Z2287 76),Z3430,Z5236⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1656,(R (R Z7739 u28 28) u116 116),Z1656,Z1656⟩,(R Z2584 u58 58),Z3756⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5653,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,(R (R Z1869 u104 104) u116 116),(R u57 Z2940 57),Z4495⟩,⟨⟨(R u65 Z840 65),Z5768,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2147,Z3259,(R Z5136 u84 84)⟩,⟨⟨(R Z1128 u118 118),(R Z6864 u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2348,Z3525,Z5256⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5498,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1726,(R (R Z7825 u104 104) u116 116),Z1726,Z1726⟩,Z2651,Z3806⟩,⟨⟨(R u76 Z589 76),Z5681,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1928,(R u126 (R u121 Z2992 121) 126),Z4667⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5821,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u107 Z2221 107),Z3322,(R Z5165 u84 84)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R Z7248 u28 28),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,(R u126 (R u78 Z2394 78) 126),Z3589,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5312,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1427,(R (R Z7529 u28 28) u116 116),Z1427,Z1427⟩,Z2467,Z3651⟩,⟨⟨(R u7 Z339 7),Z5606,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1791 u43 43),Z2722,Z3866⟩,⟨⟨(R u78 Z695 78),Z5709,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u7 Z1995 7),Z3071,(R Z5071 u84 84)⟩,⟨⟨Z983,Z5856,Z983,Z983⟩,(R u107 Z2269 107),Z3386,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1560,(R (R Z7650 u28 28) u116 116),Z1560,Z1560⟩,(R u121 Z2535 121),Z3710⟩,⟨⟨Z436,Z5636,Z436,Z436⟩,Z1834,(R (R Z2848 u23 23) u56 56),(R Z4171 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5737,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2117 121),(R u126 Z3202 126),(R Z5121 u84 84)⟩,⟨⟨Z1089,Z6795,Z1089,Z1089⟩,Z2304,Z3470,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z1666 1),(R Z7753 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2607 u116 116) u118 118),Z3762⟩,⟨⟨(R u76 Z574 76),Z5658,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1893,(R u121 Z2950 121),(R Z4539 u117 117)⟩,⟨⟨Z864,Z5773,Z864,Z864⟩,(R Z2157 u58 58),(R u126 (R u120 Z3292 120) 126),(R Z5142 u84 84)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z6876 u104 104) u116 116),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u62 Z2360 62),Z3534,Z5261⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z5504 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1741,(R Z7849 u116 116),Z1741,Z1741⟩,(R Z2660 u116 116),Z3824⟩,⟨⟨(R u76 Z594 76),Z5686,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1937,(R u57 Z3019 57),Z4691⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5827,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u107 Z2225 107),Z3333,(R Z5170 u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z7326,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2411,Z3596,(R Z5288 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1461 29),(R Z7586 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2480 u64 64),Z3665⟩,⟨⟨(R u7 Z343 7),Z5611,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1818,(R Z2740 u61 61),Z3875⟩,⟨⟨(R u78 Z701 78),(R Z5713 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,Z2041,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5092 u84 84)⟩,⟨⟨(R Z996 u28 28),(R Z5864 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u107 Z2273 107),Z3413,Z5212⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5457,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1588 87),(R Z7693 u28 28),(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R u121 Z2548 121),Z3725⟩,⟨⟨(R u76 Z470 76),Z5641,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1838,(R u87 Z2869 87),Z4235⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5745,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,(R u121 (R u107 Z2125 107) 121),Z3211,(R Z5126 u84 84)⟩,⟨⟨Z1103,(R Z6808 u28 28),Z1103,Z1103⟩,(R Z2318 u61 61),Z3493,Z5246⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5486,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u65 Z1692 65),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3778⟩,⟨⟨(R u76 Z578 76),Z5664,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1919 u69 69) u103 103),(R u121 Z2956 121),(R Z4575 u117 117)⟩,⟨⟨(R u26 Z875 26),Z5778,(R u26 Z875 26),(R u26 Z875 26)⟩,Z2183,(R u126 Z3302 126),(R Z5147 u84 84)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6950,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u126 Z2380 126),Z3564,Z5266⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5590,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1750,(R Z2664 u116 116),Z3835⟩,⟨⟨(R u76 Z598 76),Z5691,(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R Z1971 u104 104) u118 118),(R u57 Z3031 57),(R Z4715 u117 117)⟩,⟨⟨(R Z942 u23 23),(R Z5834 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,(R u107 Z2237 107),Z3352,(R (R Z5174 u84 84) u117 117)⟩,⟨⟨Z1341,Z7337,Z1341,Z1341⟩,Z2430,Z3616,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5441,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7591 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2503,Z3690⟩,⟨⟨(R u1 Z396 1),Z5616,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1824,(R u62 Z2777 62),Z3879⟩,⟨⟨(R u7 Z707 7),Z5726,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2054 u56 56),Z3120,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6356,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u107 (R u76 Z2277 76) 107),Z3422,Z5217⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7735 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2576,Z3735⟩,⟨⟨Z493,Z5646,Z493,Z493⟩,Z1853,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z4431⟩,⟨⟨(R u76 Z803 76),Z5761,(R u76 Z803 76),(R u76 Z803 76)⟩,Z2140,(R (R Z3234 u61 61) u64 64),(R Z5131 u84 84)⟩,⟨⟨Z1119,(R Z6839 u28 28),Z1119,Z1119⟩,Z2336,Z3505,Z5251⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1704 65),(R (R Z7766 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2623,Z3787⟩,⟨⟨(R u76 Z585 76),(R Z5668 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R u121 Z2961 121),Z4641⟩,⟨⟨(R u26 Z882 26),(R Z5785 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u107 Z2216 107),(R u126 Z3306 126),(R Z5152 u84 84)⟩,⟨⟨Z1193,(R Z7097 u28 28),Z1193,Z1193⟩,(R u126 Z2388 126),Z3572,Z5271⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5596,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1757,Z2670,Z3854⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5696,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,(R (R Z1976 u104 104) u118 118),(R u121 (R u107 Z3047 107) 121),(R Z5060 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5841,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u107 Z2241 107),Z3372,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨Z1375,Z7377,Z1375,Z1375⟩,Z2454,Z3635,(R Z5299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5306,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1392,(R Z7512 u28 28),Z1392,Z1392⟩,Z2461,Z3645⟩,⟨⟨(R u7 Z336 7),Z5602,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1787 u43 43),Z2681,Z3862⟩,⟨⟨(R u78 Z689 78),(R Z5703 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u7 Z1990 7),(R u121 (R u107 Z3058 107) 121),(R Z5067 u84 84)⟩,⟨⟨Z977,(R Z5849 u117 117),Z977,Z977⟩,Z2259,Z3382,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1554 29),(R Z7596 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u57 Z2509 57),Z3703⟩,⟨⟨(R u65 Z424 65),Z5632,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1829,(R u62 Z2792 62),Z3885⟩,⟨⟨(R u7 Z719 7),Z5733,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2105 u43 43),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z5117 u84 84)⟩,⟨⟨Z1083,(R Z6536 u28 28),Z1083,Z1083⟩,Z2295,Z3441,Z5237⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5468,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1658,(R Z7740 u28 28),Z1658,Z1658⟩,(R Z2585 u58 58),Z3757⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5655,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R (R Z1870 u104 104) u116 116),(R u57 Z2945 57),Z4505⟩,⟨⟨(R u65 Z843 65),Z5769,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2149,Z3260,(R Z5137 u84 84)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6865,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u62 Z2351 62),Z3528,Z5257⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5499 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1729,(R Z7828 u116 116),Z1729,Z1729⟩,Z2652,Z3808⟩,⟨⟨(R u76 Z590 76),Z5682,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1930,(R u126 (R u121 Z2996 121) 126),Z4675⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5822,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u107 Z2222 107),Z3323,(R Z5166 u84 84)⟩,⟨⟨(R u120 Z1223 120),Z7314,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2401,Z3591,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5431,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z1430 76),(R Z7562 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2472,Z3656⟩,⟨⟨(R u7 Z340 7),Z5607,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u107 Z1799 107),Z2723,Z3868⟩,⟨⟨(R u78 Z696 78),Z5710,(R u78 Z696 78),(R u78 Z696 78)⟩,(R u7 Z1996 7),Z3079,(R Z5072 u84 84)⟩,⟨⟨Z986,(R Z5858 u117 117),Z986,Z986⟩,(R u107 Z2270 107),Z3388,Z5209⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5453,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1566 29),(R Z7676 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u121 Z2541 121),Z3712⟩,⟨⟨Z440,Z5637,Z440,Z440⟩,Z1835,(R u120 Z2856 120),(R Z4183 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5739 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2119 121),(R u126 Z3203 126),(R Z5122 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z6796 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2310,Z3471,Z5242⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5481,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u1 Z1668 1),(R Z7755 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2608 u116 116) u118 118),Z3763⟩,⟨⟨(R u76 Z575 76),(R Z5659 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1894,(R u121 Z2951 121),Z4547⟩,⟨⟨Z868,Z5774,Z868,Z868⟩,(R Z2159 u58 58),(R u126 Z3293 126),(R Z5143 u84 84)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z6879 u116 116),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u62 Z2362 62),Z3545,Z5262⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5505 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1744,(R Z7851 u116 116),Z1744,Z1744⟩,(R Z2661 u116 116),Z3825⟩,⟨⟨(R u76 Z595 76),Z5687,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1945,(R u57 Z3020 57),(R Z4695 u117 117)⟩,⟨⟨Z917,Z5830,Z917,Z917⟩,(R u107 Z2230 107),Z3339,(R Z5171 u84 84)⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7333 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2423 u43 43),Z3613,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7588 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,Z2490,Z3668⟩,⟨⟨(R u7 Z344 7),Z5612,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1819,(R Z2741 u61 61),Z3876⟩,⟨⟨(R u78 Z702 78),Z5715,(R u78 Z702 78),(R u78 Z702 78)⟩,Z2048,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5095 u84 84)⟩,⟨⟨Z1023,Z5868,Z1023,Z1023⟩,(R u107 Z2274 107),Z3415,Z5214⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1597 87),(R (R Z7695 u28 28) u116 116),(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2560,Z3727⟩,⟨⟨(R u78 Z473 78),Z5642,(R u78 Z473 78),(R u78 Z473 78)⟩,Z1842,(R u120 Z2913 120),Z4247⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5748 u117 117),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,(R u121 Z2126 121),Z3231,(R Z5127 u84 84)⟩,⟨⟨Z1105,(R Z6816 u116 116),Z1105,Z1105⟩,(R Z2319 u61 61),Z3500,Z5247⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5488,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u65 Z1694 65),(R (R Z7762 u28 28) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2618,Z3780⟩,⟨⟨(R u76 Z580 76),Z5665,(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u121 Z2957 121),Z4583⟩,⟨⟨Z877,Z5781,Z877,Z877⟩,Z2185,(R u126 Z3303 126),(R Z5149 u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z6961 u28 28),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u126 Z2382 126),Z3566,Z5267⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5591,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1752,Z2665,Z3837⟩,⟨⟨Z599,Z5692,Z599,Z599⟩,(R (R Z1973 u104 104) u118 118),(R u57 Z3033 57),(R Z4719 u117 117)⟩,⟨⟨(R Z943 u23 23),Z5837,(R Z943 u23 23),(R Z943 u23 23)⟩,(R u107 Z2238 107),Z3353,(R Z5176 u84 84)⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z7338 u104 104),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u107 Z2433 107),Z3619,(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5443,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u126 Z1541 126),(R (R Z7592 u28 28) u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2504 u104 104),Z3691⟩,⟨⟨(R u1 Z398 1),Z5625,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1825,(R u62 Z2780 62),Z3880⟩,⟨⟨(R u7 Z710 7),(R Z5728 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2055 u56 56),(R Z3121 u116 116),(R Z5100 u84 84)⟩,⟨⟨Z1076,(R Z6364 u28 28),Z1076,Z1076⟩,(R u107 (R u76 Z2278 76) 107),Z3424,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5463,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7736 u28 28) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2579,Z3739⟩,⟨⟨(R Z514 u12 12),(R Z5648 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1859,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4443⟩,⟨⟨(R u1 Z814 1),Z5762,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2141,(R (R Z3235 u61 61) u64 64),(R Z5132 u84 84)⟩,⟨⟨(R Z1124 u118 118),(R Z6841 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2342,Z3506,Z5252⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5493,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1712,(R (R Z7768 u28 28) u116 116),Z1712,Z1712⟩,Z2630,Z3801⟩,⟨⟨(R u76 Z586 76),Z5670,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1924,(R u121 Z2962 121),Z4643⟩,⟨⟨Z887,Z5788,Z887,Z887⟩,(R u107 Z2217 107),Z3318,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨Z1199,Z7176,Z1199,Z1199⟩,(R u126 (R u78 Z2390 78) 126),Z3574,Z5272⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5597,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1760,Z2674,Z3858⟩,⟨⟨(R u78 Z679 78),Z5697,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u7 Z1981 7),(R u121 Z3048 121),(R Z5061 u84 84)⟩,⟨⟨Z971,Z5842,Z971,Z971⟩,Z2242,Z3373,(R Z5181 u84 84)⟩,⟨⟨Z1381,(R Z7413 u28 28),Z1381,Z1381⟩,Z2455,Z3637,Z5301⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20840 ok20840)
