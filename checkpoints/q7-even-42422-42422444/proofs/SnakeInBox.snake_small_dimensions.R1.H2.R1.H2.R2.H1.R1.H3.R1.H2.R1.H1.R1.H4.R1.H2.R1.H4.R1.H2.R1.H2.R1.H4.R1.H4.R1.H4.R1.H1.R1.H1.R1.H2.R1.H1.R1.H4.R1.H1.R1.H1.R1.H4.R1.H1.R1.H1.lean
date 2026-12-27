import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s39811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 936853186433122330) (lf 57349)) (node (lf 127005875298467) (lf 1117010364392734806) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285802430476) (lf 9150620983040286703660) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712016101) (lf 138001461198870) (lf 16712016101) (lf 16712016101))) (node (node (lf 106507) (lf 3359103) (lf 1071961176059789350) (lf 106507)) (node (lf 62125695672361) (lf 864785696924631084) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217428) (lf 1035944469373550650) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8892402629997261095088) (lf 1130512369530224682) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 131950455947304) (lf 127557308973136) (lf 14161207443)) (node (lf 16711688377) (lf 1117015863360159840) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 1080969471202246720) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105595) (lf 855775197792616456) (lf 2105595) (lf 2105595))) (node (node (lf 981871590588432522) (lf 125351036928011) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106338197510) (lf 1080983764853276712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 8855464099248444571744) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211553) (lf 127556100718612) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3440993) (lf 1071953475719790624) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1035951066443415563) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 8043645207327418089526) (lf 13893198023) (lf 13893198023)) (node (lf 893035) (lf 1130511268944838682) (lf 893035) (lf 893035))) (node (node (lf 385041) (lf 100066028249142) (lf 909828291207708714) (lf 385041)) (node (lf 131954281685164) (lf 1026920781068402742) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610110881991) (lf 1117012562409111610) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1130525564072607792) (lf 2023651) (lf 2023651))) (node (node (lf 1745045) (lf 1008900883591462956) (lf 7969930296323065118788) (lf 1745045)) (node (lf 12886466718) (lf 1008900880973791272) (lf 12886466718) (lf 12886466718)) (node (lf 6510321749) (lf 8855446078252865290324) (lf 6510321749) (lf 6510321749)) (node (lf 17248952513) (lf 1044949471886704648) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095707) (lf 963875882433953856) (lf 12819095707) (lf 12819095707)) (node (lf 14564335815) (lf 7084369473998944649260) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 1044928582104989718) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 1044928583044513828) (lf 2483134469)) (node (lf 26941055082509) (lf 1080989264223535204) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 8855401025763917086774) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 138002265882656) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695879) (lf 125354795688036) (lf 909831590145245232) (lf 1695879)) (node (lf 12416491669) (lf 981890282352754752) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 7896161332227578953792) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 111063426048074) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 954863185621057590) (lf 1044953874362466378) (lf 118208171532435)) (node (lf 4765294659) (lf 123151745237032) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 8412724221582542372950) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567))) (node (node (lf 3422904355) (lf 1116998268757737483) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874766020804) (lf 7822284272944942678060) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1062977070778040484) (lf 1130517864806744072) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522875) (lf 1044946174291296278) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3375481) (lf 1044931881713664038) (lf 73735)) (node (lf 792728653582860428) (lf 1117024658043895920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1080963973644107830) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171728) (lf 1130500274633703462) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026940557) (lf 9060171816) (lf 118760007991384) (lf 14026940557)) (node (lf 105015642841239) (lf 1008923974744932438) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 8412697187890150195264) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 1130525565817438282) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118759605059720) (lf 1080963973643681803) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235375299) (lf 981901273039798312) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 8486511200076538052698) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326223) (lf 7305703363693911605260) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 1117009263874179083) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 8855401020266358947884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407143297191) (lf 1130517865075179532) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 7231889373497756303386) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 8781541976481743814682) (lf 548869)) (node (lf 126456052375686) (lf 1008926172627337306) (lf 126456052375686) (lf 126456052375686)) (node (lf 6376005711) (lf 864791188308705334) (lf 6376005711) (lf 6376005711)) (node (lf 59930564976683) (lf 1130517865746268182) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155211) (lf 3473791) (lf 8781623047872106397734) (lf 1155211)) (node (lf 62125695639569) (lf 1008900885000749100) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 981902372551442490) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 1130525563669954602) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 136348770959400) (lf 1071975470918910040) (lf 1220629)) (node (lf 32439015923739) (lf 1117018062383415396) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 8486466160781729382484) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105565) (lf 828759097586614280) (lf 2105565) (lf 2105565))) (node (node (lf 120956816408724) (lf 7114014731) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893165251) (lf 1080987063388209192) (lf 13893165251) (lf 13893165251)) (node (lf 141302345490641) (lf 9150621011627589025888) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 8781343815899115896854) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3391845) (lf 15570763808) (lf 1335435)) (node (lf 11544125578) (lf 1080987064931844192) (lf 11544125578) (lf 11544125578)) (node (lf 16040714439) (lf 9150449851752004452406) (lf 16040714439) (lf 16040714439)) (node (lf 7584194605) (lf 1130522264061280282) (lf 7584194605) (lf 7584194605))) (node (node (lf 385035) (lf 105563586355264) (lf 127556100898858) (lf 385035)) (node (lf 1466419) (lf 105563585773626) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1080987063388209210) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 16845881528) (lf 2056403) (lf 2056403))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 8191264204709729747014) (lf 14295408773)) (node (lf 35738221944865) (lf 1080958476085461032) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832853205) (lf 9150611997831264501844) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 7231799293808627335180) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1008911878707740736) (lf 14966841503) (lf 14966841503)) (node (lf 14564253833) (lf 819749697295401004) (lf 14564253833) (lf 14564253833)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 104465954013220) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 126450951569419) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 981884781439172662) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 138004682096672) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 10470121578) (lf 7674737344151785357360) (lf 1140957193)) (node (lf 11946721428) (lf 105563586117696) (lf 11946721428) (lf 11946721428)) (node (lf 1549304248956297302) (lf 8486457142587358347328) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 974903) (lf 122058542325854) (lf 974903) (lf 974903))) (node (node (lf 12416376981) (lf 963870385144250422) (lf 8781623070961850581072) (lf 12416376981)) (node (lf 5570617411) (lf 131948912001064) (lf 5570617411) (lf 5570617411)) (node (lf 6376087583) (lf 9150593984532266614870) (lf 6376087583) (lf 6376087583)) (node (lf 3227913) (lf 1071933684510359564) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020744) (lf 8412580083304722071596) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1044953870872805398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3473785) (lf 909828290939273254) (lf 1122439)) (node (lf 1062946280693858444) (lf 10469457960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8043744303020015894674) (lf 963875879145439290) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 1130512369261789222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936845489248239752) (lf 105562444922920) (lf 909834889216999492) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1080981568782991446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 9150566950839874437184) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 138004280246352) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 1116992772475125814) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778691653) (lf 1080980466318344232) (lf 6778691653) (lf 6778691653)) (node (lf 1004422578034032798) (lf 8486529214475047567450) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162391) (lf 127555697999884) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565637) (lf 1008923970718318603) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436432397) (lf 8855419034664868462636) (lf 5436432397) (lf 5436432397)) (node (lf 8781695141208057757862) (lf 1130488178797658132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 7969759136447480545306) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 127554354970656) (lf 548883)) (node (lf 26940786647049) (lf 119853881704455) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1008906378532044854) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475786) (lf 1130534358420930582) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1155085) (lf 9329000455) (lf 828759099868315690) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 1080958479038808108) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 117654858416186) (lf 52232641470535) (lf 52232641470535)) (node (lf 974947) (lf 138001058758704) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 94567328596012) (lf 999910180702109770) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 131951865233514) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675162) (lf 8265123246295321624660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 210014640652382) (lf 104465953783816) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302559) (lf 131950724382778) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 1117018059967332392) (lf 15503843527) (lf 15503843527)) (node (lf 1153045214564942032) (lf 1035953265735155812) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 936831191234117654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3539301) (lf 936856480001851424) (lf 1597603)) (node (lf 26941055131685) (lf 1117015860944044043) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 8486457137089800208438) (lf 6510223439) (lf 6510223439)) (node (lf 16175177957) (lf 137999715434528) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 116558702633044) (lf 1044946175633473578) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 123155772080186) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 1080989262411497530) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 138003206307928) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 1080958477629521964) (lf 1044949476047454278) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 1035927976698888232) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 1080980466318524500) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 1297071879269629968) (lf 1035933476472012864) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14027366537) (lf 963864884029112364) (lf 14027366537) (lf 14027366537)) (node (lf 1876069) (lf 1130493675550572552) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 127556100734998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1044949473765752868) (lf 10000375941)) (node (lf 97318390292621) (lf 1080990363735162982) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 8486511180285328752694) (lf 6107619411) (lf 6107619411)) (node (lf 16108085478) (lf 138001058660388) (lf 16108085478) (lf 16108085478))) (node (node (lf 2214731785) (lf 136349911810055) (lf 8191291214212866113584) (lf 2214731785)) (node (lf 1396180759362289702) (lf 981901277469032532) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14564384981) (lf 8043744292016778559552) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 1008906378532012043) (lf 1071984269562069086) (lf 12416360585)) (node (lf 13356277955) (lf 981890277923356712) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 9150611998930776129622) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 6494019602851450667020) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 1026937269984591883) (lf 12013887651) (lf 12013887651)) (node (lf 7181393995) (lf 9150449846254446313516) (lf 7181393995) (lf 7181393995)) (node (lf 13208400238163494748198) (lf 1130493675819008012) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 765696601867157530) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3219847) (lf 127555698212902) (lf 1122313)) (node (lf 3154468903) (lf 119857237147688) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1035933474257109050) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 1130525563401519142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812127763) (lf 123151745089547) (lf 999907981276201030) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1035947771532460122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8855446067257749012544) (lf 1794139) (lf 1794139)) (node (lf 1121531562716496056) (lf 1130534363252768862) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10404369013426501148682) (lf 116557561364538) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125908377182403) (lf 1026938369496236072) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 1035947768177016922) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 8781541968785162420236) (lf 3326231) (lf 3326231))) (node (node (lf 30239321546787) (lf 1035945571099918422) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315529797) (lf 1008900881645305900) (lf 7315529797) (lf 7315529797)) (node (lf 132506789404901) (lf 909808496441638932) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342673) (lf 7305703371390492999706) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 101166881308704) (lf 1138821)) (node (lf 58827026571307) (lf 1117012562409111563) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 1080963973643714614) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164155175485482) (lf 1130496975293464602) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 94568469331979) (lf 7674638261661448142890) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 954863187030343734) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907479) (lf 1026940568519524410) (lf 65427317907479) (lf 65427317907479)) (node (lf 811059) (lf 1130512369932877872) (lf 811059) (lf 811059))) (node (node (lf 1286293) (lf 954857688331354156) (lf 130857454518382) (lf 1286293)) (node (lf 4362575917) (lf 864785690750451752) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9150566961834990714964) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 127555697967112) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080595991) (lf 954868679756480519) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 131948912394280) (lf 14027382981) (lf 14027382981)) (node (lf 6913040483) (lf 1117018059967381604) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 1071939182068498454) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 999913472794427424) (lf 1409359877)) (node (lf 33538124898341) (lf 125351439925259) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206735) (lf 8265105215404137693238) (lf 15101206735) (lf 15101206735)) (node (lf 62129856929895) (lf 16845832224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 119857237549146) (lf 936849889374634032) (lf 1695889)) (node (lf 12282388643) (lf 131951865233466) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1117019159478976570) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958549) (lf 130854232694894) (lf 958549) (lf 958549))) (node (node (lf 14429642899) (lf 1116987274916986924) (lf 1071984267951456326) (lf 14429642899)) (node (lf 140750441922744) (lf 105557411708968) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338139) (lf 8412697199984778100822) (lf 6510338139) (lf 6510338139)) (node (lf 3326211) (lf 7453178237092054122508) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 105560230330379) (lf 1335331) (lf 1335331)) (node (lf 15638143185) (lf 1035922479140782124) (lf 15638143185) (lf 15638143185)) (node (lf 13134604257418382180388) (lf 138001058430984) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391803) (lf 1044943975268007958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 1044928583178731558) (lf 13221666949)) (node (lf 130303739125901) (lf 131948912394251) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 1026920777712959542) (lf 14698586323) (lf 14698586323)) (node (lf 16040902862) (lf 1130525563267301412) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436088337) (lf 94560953106439) (lf 107764891713604) (lf 5436088337)) (node (lf 105015777091735) (lf 116558702395476) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 963875880487796800) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 1130525565549002822) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165137297544) (lf 1035927979182309430) (lf 101165137297544) (lf 101165137297544)) (node (lf 13624729795) (lf 105560230330408) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162911) (lf 1080981565830152278) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211535) (lf 7305676342096147333132) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 116555346771979) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 954857686116761644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407277777095) (lf 138001058463756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 1071941381091754010) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182022) (lf 3441021) (lf 936853187238428710) (lf 1188972292932182022)) (node (lf 35737416622121) (lf 131951865233448) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726246480931749908) (lf 963886874261880890) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 1130534359494672422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 126453166161960) (lf 999910180299456586) (lf 12013707411)) (node (lf 12953526455) (lf 1026943870812586080) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 8855464081656258527296) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 893021) (lf 127552475889672) (lf 893021) (lf 893021))) (node (node (lf 711654513434574986) (lf 119856096297018) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1008926169741606952) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332555735073) (lf 1117012562409242714) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277083) (lf 8781623033578455236620) (lf 3277083) (lf 3277083))) (node (node (lf 88859811084653856798556166) (lf 117654858416139) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241689613) (lf 8855464070661142249516) (lf 6241689613) (lf 6241689613)) (node (lf 16175145191) (lf 1130494776001740822) (lf 16175145191) (lf 16175145191)) (node (lf 3424597) (lf 882806692369694746) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7674728324857902694426) (lf 90117)) (node (lf 100066766635142) (lf 1117010363385823243) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 1080958476085968940) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 1130512368188047382) (lf 16712081641) (lf 16712081641))) (node (node (lf 221195) (lf 3383707) (lf 1044946175365038118) (lf 221195)) (node (lf 62126769446957) (lf 954857689472204844) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 116555346772026) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 1130514568553513002) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 131950724382760) (lf 1071971072872398928) (lf 12013756563)) (node (lf 2039993) (lf 1035953269090599012) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 1116998268758081600) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056429) (lf 7969741112153366380552) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 125353654517818) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 1117012562409111592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025212121) (lf 9150612004428334268512) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 6272586621870053474326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3490145) (lf 12752191520) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1035951068926492768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8265006136212335362102) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 1130512368456482842) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 10470088762) (lf 936849888971980842) (lf 647185)) (node (lf 131953275011216) (lf 1035927980323160118) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610110881943) (lf 1026943867054456890) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 138004279984176) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 1008900880973791243) (lf 8781587035567761784900) (lf 10537312389)) (node (lf 105565935550622) (lf 1026915279751708712) (lf 105565935550622) (lf 105565935550622)) (node (lf 794717) (lf 9150593983432754987092) (lf 794717) (lf 794717)) (node (lf 17248821441) (lf 8781623031379431981064) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 963875879145439243) (lf 14966579355) (lf 14966579355)) (node (lf 15638077639) (lf 7822239236948668891180) (lf 15638077639) (lf 15638077639)) (node (lf 6913024035) (lf 1117024657037197418) (lf 6913024035) (lf 6913024035)) (node (lf 3375405) (lf 7674638250666331865110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3506539) (lf 828759099465662500) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 1117018060974129252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174948497) (lf 9150548930943806783542) (lf 16174948497) (lf 16174948497)) (node (lf 7449960551) (lf 138002668584992) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 126454307283046) (lf 972881984928546864) (lf 1695903)) (node (lf 12349489316) (lf 1008911880117026880) (lf 12349489316) (lf 12349489316)) (node (lf 66526963769431) (lf 8043735284817523802176) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 138002266832970) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 954863185889493046) (lf 8781623067663315697738) (lf 118209782145171)) (node (lf 5033730115) (lf 125351036928040) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 8486511197877514797142) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 909804095509102604) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1116998270033264704) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 7896071249239915102252) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1044961022799544484) (lf 1130522262853320712) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3350935) (lf 7969930271034297679894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3408249) (lf 104465954029606) (lf 188423)) (node (lf 1062946280693907620) (lf 1117024657037197323) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1116992771199942710) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 101166210785318) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879456905) (lf 3892641803) (lf 122058542874718) (lf 11879456905)) (node (lf 105015642742935) (lf 1026938373254447190) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 8486484164185122619456) (lf 16711885013) (lf 16711885013)) (node (lf 206716307161204) (lf 138004280197194) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 118759605043336) (lf 1080963975456096310) (lf 118759605043336) (lf 118759605043336)) (node (lf 8338874188302428700867) (lf 1008922871206674472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708973726) (lf 1008926170412744794) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178773) (lf 1044931879968833548) (lf 3178773) (lf 3178773))) (node (node (lf 15369281699) (lf 1117009265149542484) (lf 15369281699) (lf 15369281699)) (node (lf 5436432453) (lf 9150548925446248644652) (lf 5436432453) (lf 5436432453)) (node (lf 135805189808295) (lf 1130525561656688652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 7305676349792728727578) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7674755346455666966554) (lf 155659)) (node (lf 26940786663461) (lf 1035947770123173978) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 954863182198292534) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801067) (lf 1130522263792844822) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1269899) (lf 3506559) (lf 1044957170481479718) (lf 1269899)) (node (lf 62126769446929) (lf 1026915283510263852) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721031) (lf 1008923970718318650) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 138004279935018) (lf 958563) (lf 958563))) (node (node (lf 151734014066692) (lf 819749693805658123) (lf 127558248497246) (lf 151734014066692)) (node (lf 1414163272303001642) (lf 126454307045478) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245001371) (lf 963886875604074580) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 7305703361494888349704) (lf 1941725) (lf 1941725))) (node (node (lf 120956816408716) (lf 9329000506) (lf 120956816408716) (lf 120956816408716)) (node (lf 14430036163) (lf 1117015860944044072) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005191888) (lf 1080987063388291168) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162407) (lf 792716001010778134) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3424613) (lf 130854232637472) (lf 1597579)) (node (lf 94569476931722) (lf 1080987063388209163) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 8043735279319965663286) (lf 16040845519) (lf 16040845519)) (node (lf 893029) (lf 1130525562596212762) (lf 893029) (lf 893029))) (node (node (lf 385055) (lf 105563585773579) (lf 7305793452179133595690) (lf 385055)) (node (lf 3959873587) (lf 116558702215226) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 1117015860944044090) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 138001998348358) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 1044946177512521798) (lf 1237015)) (node (lf 175926223011888) (lf 1116987273641295912) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853149) (lf 1035944469642133588) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 1008911876090232843) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15637995657) (lf 8855256905078282829868) (lf 15637995657) (lf 15637995657)) (node (lf 15504007363) (lf 1130485978969063432) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 936849887629803542) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 882806693040783396) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 126453166194790) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 8855419040162426601526) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 1130494776941264932) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 131951865421936) (lf 7969885249331675054128) (lf 2214731789)) (node (lf 12349374612) (lf 1080969474155085888) (lf 12349374612) (lf 12349374612)) (node (lf 123709622509781) (lf 954868681233039424) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 138003609010270) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563860629) (lf 981884780365135883) (lf 8781650092559614853200) (lf 14563860629)) (node (lf 6644359235) (lf 136347495383080) (lf 6644359235) (lf 6644359235)) (node (lf 6376054863) (lf 8486529212276024311894) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 1044925282898968588) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766004360) (lf 8486367059599694495788) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 65428391780423) (lf 1130485979237498892) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473729) (lf 8781623039076013375510) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3506553) (lf 936849888703545382) (lf 1237127)) (node (lf 3288719403) (lf 105563585773608) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 981890277923356730) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1130514568285077542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 116557292929064) (lf 999906881764573252) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1117010365802020950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 8412724209487914467392) (lf 1843417) (lf 1843417)) (node (lf 1153058410315186392) (lf 1130534362313244752) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50031738707987) (lf 105557411708939) (lf 50031738707987) (lf 50031738707987)) (node (lf 5704818693) (lf 1117009263874179112) (lf 5704818693) (lf 5704818693)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 909831587729326092) (lf 3227927) (lf 3227927))) (node (node (lf 15369281669) (lf 1008923973604081750) (lf 15369281669) (lf 15369281669)) (node (lf 5033730061) (lf 9150566939844758159404) (lf 5033730061) (lf 5033730061)) (node (lf 9076843046387410583718) (lf 137998641659924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 8191120065332397817882) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 101166210138144) (lf 548899)) (node (lf 1333091880732508196) (lf 119853881704459) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1026920777309962294) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535475754) (lf 137999044313114) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 9887652990688889487364) (lf 10470088744) (lf 855780697632538666) (lf 9887652990688889487364)) (node (lf 91882494649641645491159056) (lf 1116987276057837612) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 47834326425623) (lf 1080981565829988410) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 104465416757296) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 864785690750451723) (lf 127556906369098) (lf 10537312403)) (node (lf 1414162721943142426) (lf 136349911810154) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029609626) (lf 8412697198885266473044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 25636552814) (lf 936849886690279432) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214846491) (lf 136348502523962) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 126450951569448) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214564909264) (lf 8855473108646722584676) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309863) (lf 972859988789952534) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 1071964470836232224) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 1117015862219309152) (lf 33538393350187) (lf 33538393350187)) (node (lf 7584096337) (lf 954863183674900534) (lf 7584096337) (lf 7584096337)) (node (lf 16175177901) (lf 137999849668640) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 116558702215179) (lf 7969930282029413957674) (lf 1187979)) (node (lf 1499315) (lf 125354795368506) (lf 1499315) (lf 1499315)) (node (lf 8191327264458147414166) (lf 1117018059967332410) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1126035161941164210) (lf 138003608961118) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777031044682629126) (lf 1080958476085461003) (lf 8781587036667273412678) (lf 10256777031044682629126)) (node (lf 141300197744817) (lf 100062672109608) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008927827197329564) (lf 1117009263874359380) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260675) (lf 828747003226963980) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455674384) (lf 1035933474257109003) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15638143173) (lf 981879282807029804) (lf 15638143173) (lf 15638143173)) (node (lf 13134604257418382426180) (lf 1130494775062216712) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424567) (lf 7453367393773962166294) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 1044957170347261988) (lf 11074117765)) (node (lf 130304007577771) (lf 1117019160485757030) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151123) (lf 1008906379203444790) (lf 5839151123) (lf 5839151123)) (node (lf 131957436235982) (lf 138001461313572) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473609) (lf 136349911933048) (lf 1044953872617635888) (lf 3288473609)) (node (lf 1396180759362289686) (lf 1008922875233304660) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101272279) (lf 8265105220901695832128) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 1130514570432561222) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 1008906381418037302) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 1008911876090232872) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 1035945569153761366) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 1035944471588290644) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 7896161321232462676012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777123) (lf 1130494775330652172) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 792718200034033690) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 1071957877524906022) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 123155772080168) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 105560230330426) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 127554489851942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570256915) (lf 125351036780551) (lf 127556637884486) (lf 5570256915)) (node (lf 12953526455) (lf 119857237278810) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 9150593972437638709312) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058409375531192) (lf 138004683096174) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85232590957989897410068490) (lf 117656804573242) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674949) (lf 1035945568885194792) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018337) (lf 8855473103149164445786) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 7969930265536739541004) (lf 3162395) (lf 3162395))) (node (node (lf 30239724216359) (lf 1035945568885194763) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383245) (lf 8855446056262632734764) (lf 5436383245) (lf 5436383245)) (node (lf 136904835916005) (lf 1130488178931875862) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342675) (lf 7674638252865355120666) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 891809487940616224) (lf 1204357)) (node (lf 58827831877675) (lf 1117012563684425818) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1116992771199549494) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1130500273828397082) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 94568470110252) (lf 1044931881982099498) (lf 702640716170477700)) (node (lf 132503030833297) (lf 963870386285101110) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 1035947767908483130) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 1130514568956166192) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 963864884028997643) (lf 7674737355146901635140) (lf 14295474325)) (node (lf 106115691372703) (lf 954857684640038952) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 8412724220483030745172) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 999903580008464392) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 954868683179196480) (lf 6375596059) (lf 6375596059)) (node (lf 14564253893) (lf 136347495776296) (lf 14564253893) (lf 14564253893)) (node (lf 7181475939) (lf 9150666049822886068324) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 6494001593950499291158) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 1071971067906097184) (lf 2483101701)) (node (lf 24741897609229) (lf 125353654567012) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948559) (lf 8412679167994082541622) (lf 16174948559) (lf 16174948559)) (node (lf 7584211051) (lf 16845881376) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 123155772432480) (lf 972878686393663536) (lf 1302667)) (node (lf 12282388627) (lf 136349911810106) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 131948912394298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 138004682702958) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 100059450884107) (lf 8191291228506517274698) (lf 12282224791)) (node (lf 140750441922736) (lf 116553870164008) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332690001999) (lf 8486484176279750525014) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 7674539165976971395084) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1080969472745799744) (lf 2617548835) (lf 2617548835)) (node (lf 14564335753) (lf 94565114003500) (lf 14564335753) (lf 14564335753)) (node (lf 128108474179749) (lf 138001461084168) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 8781541974282720559126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 828759099599880230) (lf 13221798021)) (node (lf 97318390243469) (lf 131950724382826) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 8855464076158700388406) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 138004279885860) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 94567060045864) (lf 108864403341382) (lf 5436219409)) (node (lf 101717107859607) (lf 1080980469271363668) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777879) (lf 8855401031261475225664) (lf 1777879) (lf 1777879)) (node (lf 16577650871) (lf 138004280164422) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757323341960) (lf 100062672109579) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161600707) (lf 1080969471201902632) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 1117010363385987158) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 55528088969221) (lf 1080980467862077524) (lf 55528088969221) (lf 55528088969221)) (node (lf 113263322349706) (lf 9150539918246993887276) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407277777063) (lf 138001461116940) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 828753601236353050) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 3473789) (lf 972881984257458214) (lf 1122437)) (node (lf 62125695688745) (lf 136349911810088) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400518164) (lf 981901273039798330) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419117745) (lf 1130500274902138922) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 7113867271) (lf 127556906319946) (lf 14161191059)) (node (lf 136902151184567) (lf 1035951070067343456) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955625000986) (lf 9150611986836148224064) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 892989) (lf 828752500516749320) (lf 892989) (lf 892989))) (node (node (lf 8043492070650799079562) (lf 123154362794042) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276495052932) (lf 1026940568519524392) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332287299617) (lf 9150666044325327929434) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293467) (lf 1071984264059142156) (lf 3293467) (lf 3293467))) (node (node (lf 88859811120682653817520134) (lf 117657073172566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315431437) (lf 9150611975841031946284) (lf 7315431437) (lf 7315431437)) (node (lf 16712016103) (lf 1130496975025029142) (lf 16712016103) (lf 16712016103)) (node (lf 3473749) (lf 909828290133966874) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 8781532969282489057306) (lf 155653)) (node (lf 126455045701766) (lf 1117010364661170262) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1116987273641803820) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 909809595953266710) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 352267) (lf 3408255) (lf 1044949473899970598) (lf 352267)) (node (lf 35737416572945) (lf 963864888726962220) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 1080980466318344250) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464106941382832) (lf 1130517867088445482) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 136348502523944) (lf 999917876880851032) (lf 14161240211)) (node (lf 16711688377) (lf 125354795417700) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 9150666030031676768320) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056413) (lf 1044926382142177288) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230797) (lf 126450682773515) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511622) (lf 1026943867054456872) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025212113) (lf 1035951066711900256) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 855768601662275606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3514795) (lf 108863999754272) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 123154362876000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 8412580088802280210486) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 1130514567479771162) (lf 7584194661) (lf 7584194661))) (node (node (lf 90119) (lf 10469457931) (lf 127555698245674) (lf 90119)) (node (lf 1080969475564863632) (lf 100066027978806) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 1035951066443415610) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 1008900883859898412) (lf 8781623064364780814404) (lf 117108525670533)) (node (lf 12819284126) (lf 1035922479140667432) (lf 12819284126) (lf 12819284126)) (node (lf 761941) (lf 1026937270387376212) (lf 761941) (lf 761941)) (node (lf 1157561459784024256) (lf 1044957168468213768) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12819095703) (lf 981890280943468608) (lf 12819095703) (lf 12819095703)) (node (lf 14027382921) (lf 8043600165833586163756) (lf 14027382921) (lf 14027382921)) (node (lf 15504023779) (lf 137998776573974) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 8191147084731138834454) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3539307) (lf 855780697229885476) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 1117018059967332363) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 8265123229802647207990) (lf 132506252353681) (lf 132506252353681)) (node (lf 61030076833871) (lf 138003608223776) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 927828394321723526) (lf 126454307012619) (lf 127556100948016) (lf 927828394321723526)) (node (lf 12349489300) (lf 1026926278626541632) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 8265096213702441074752) (lf 66526963769429) (lf 66526963769429)) (node (lf 974951) (lf 138002669486160) (lf 974951) (lf 974951))) (node (node (lf 7896026205551422750854) (lf 963870384875814966) (lf 1044957172897398858) (lf 7896026205551422750854)) (node (lf 5570601027) (lf 126450682773544) (lf 5570601027) (lf 5570601027)) (node (lf 6376087639) (lf 1008923971389489238) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 936825693675978764) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 963886877550231636) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476048404616) (lf 8043645201829859950636) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1062975421309026468) (lf 1130525561388253192) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375425) (lf 8191291199919214952470) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3424633) (lf 882806693175001126) (lf 319495)) (node (lf 1062946280693907596) (lf 1117024658312331376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 9150666024534118629430) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 138001058676774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940553) (lf 9328607272) (lf 15570813112) (lf 14026940553)) (node (lf 135802505322663) (lf 1035945572509204566) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777877) (lf 981890278997311552) (lf 1777877) (lf 1777877)) (node (lf 1693419988264583256) (lf 1130534361910591562) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 1116992772206690358) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1026937269984591912) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 8855446081551400173658) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 104465953816588) (lf 3195157) (lf 3195157))) (node (node (lf 11611185285) (lf 981902375571374166) (lf 11611185285) (lf 11611185285)) (node (lf 6241787979) (lf 8412697176895033917484) (lf 6241787979) (lf 6241787979)) (node (lf 9076870068535266394310) (lf 138004279689228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 7453250302382673575962) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 8781587012478017601562) (lf 548875)) (node (lf 22542605918217) (lf 1035947767908483083) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 963870381587251254) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 3539327) (lf 8781650069469870669862) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 1035922482765021228) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 1026938369496236090) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 1130534359763107882) (lf 958547) (lf 958547))) (node (node (lf 1243039678052057092) (lf 819749699509993516) (lf 1071978769453793374) (lf 1243039678052057092)) (node (lf 1414163272303001626) (lf 1080990364876013670) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 120410684874907) (lf 8855401042256591503444) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754267504860) (lf 1044931879700398088) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 990878240020267148) (lf 131950455947322) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503777987) (lf 1035953265466703912) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976714764496) (lf 1117015860944126048) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211559) (lf 101165136347158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3457381) (lf 111063425695776) (lf 1335443)) (node (lf 11476942986) (lf 1117015860944044039) (lf 11476942986) (lf 11476942986)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 138004279803930) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 105563586388032) (lf 7674737340853250474026) (lf 647199)) (node (lf 3691405347) (lf 117658213859386) (lf 3691405347) (lf 3691405347)) (node (lf 122609976533143) (lf 1035953265466703930) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795))) (node (node (lf 47830836371475) (lf 94565113888779) (lf 8781560015069509140550) (lf 47830836371475)) (node (lf 175926223011872) (lf 981884780365135912) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101305045) (lf 8855473099850629562452) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293663) (lf 1026926277217255488) (lf 53330676293663) (lf 53330676293663)) (node (lf 14564335813) (lf 9150404810258172526636) (lf 14564335813) (lf 14564335813)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 127555698081814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 999900283352629284) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 1080990363466727526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 9150566945342316298294) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 1130496975964553252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473613) (lf 131951865233419) (lf 8781541988576371720240) (lf 3288473613)) (node (lf 1499191) (lf 1116998271174115392) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 8855392024062220468288) (lf 14564384981) (lf 14564384981)) (node (lf 7986798647) (lf 16846225598) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416376969) (lf 981884783653765174) (lf 1071984268622544976) (lf 12416376969)) (node (lf 5570650179) (lf 954868679756480552) (lf 5570650179) (lf 5570650179)) (node (lf 6376054815) (lf 1026938369899003990) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 828753600296828940) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 1008922874092453972) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 864785693569187884) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 1130488178260787212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 8781650060673777647638) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3539321) (lf 972878685722574886) (lf 1368199)) (node (lf 3288719399) (lf 116558702215208) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 1008911876090232890) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419363505) (lf 1130517866820010022) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 117656804573224) (lf 127556503666756) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1008926173768187994) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 8486511185782886891584) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315186360) (lf 138004280311896) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404224882845061103626) (lf 116557292929082) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14295802051) (lf 981902372551442472) (lf 14295802051) (lf 14295802051)) (node (lf 53332690051161) (lf 8855464095949909688410) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 7674737324360576057356) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 1026938371845161046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241738765) (lf 8412724198492798189612) (lf 6241738765) (lf 6241738765)) (node (lf 9076870068535266164902) (lf 1130500273425743892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 1044928582373425178) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 936839987327189024) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 119856096428122) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 1035927976698921014) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535279146) (lf 1130493676758532122) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293082253) (lf 10469310475) (lf 7231916403891613597738) (lf 95118293082253)) (node (lf 91882494649641645356941328) (lf 100066027585590) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 65427317907527) (lf 1117010363385823290) (lf 65427317907527) (lf 65427317907527)) (node (lf 974899) (lf 138001461411888) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 954857688062918700) (lf 127557845893208) (lf 117108525670547)) (node (lf 4362575931) (lf 1117024659453182064) (lf 4362575931) (lf 4362575931)) (node (lf 9224362949183415074970) (lf 981901274113589332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25636552798) (lf 972878683709308936) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214846487) (lf 136347495383051) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 1080990361923141672) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214430691536) (lf 9150621013826612281444) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3457321) (lf 999881586956828694) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3408231) (lf 936859778536783904) (lf 1089541)) (node (lf 26941055131661) (lf 1035953267681312868) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965201) (lf 9150539923744552026166) (lf 7583965201) (lf 7583965201)) (node (lf 15906676909) (lf 138000118136864) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 116558702665812) (lf 1044957170749915178) (lf 1187975)) (node (lf 1466531) (lf 126454307012666) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 126450951569466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 15570763893) (lf 991349) (lf 991349))) (node (node (lf 10256777044239291965446) (lf 1116987274648551468) (lf 1044953874094030918) (lf 10256777044239291965446)) (node (lf 106115624272048) (lf 1080963973643681832) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 855768600991186956) (lf 3285391) (lf 3285391))) (node (node (lf 10625756967207516225552) (lf 105560230330375) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564237449) (lf 1008900880973905964) (lf 14564237449) (lf 14564237449)) (node (lf 13134604257418382426148) (lf 1130496974085505032) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522871) (lf 7674728322658879438870) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 1071984265669754916) (lf 13221601413)) (node (lf 95119232770189) (lf 1117019159478976523) (lf 95119232770189) (lf 95119232770189)) (node (lf 102157552558725185994768402) (lf 8855446061760190873654) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16108085454) (lf 1130512369127571492) (lf 16108085454) (lf 16108085454))) (node (node (lf 5435957257) (lf 136349911810059) (lf 8781623053369664536624) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1026937273742819412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 8412679173491640680512) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 1130517868967493702) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 1026920777309929483) (lf 14564139157) (lf 14564139157)) (node (lf 14161584323) (lf 1026926274868150312) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 8855473100950141190230) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 855777397084340236) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 1035944469373550603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 8265096202707324796972) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608643239) (lf 1130496974353940492) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 104463939665946) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 882809991709884454) (lf 1188959098322862084)) (node (lf 7449468967) (lf 125354795368488) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 1080969471201902650) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 138004279902246) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 125353386082344) (lf 1071965575314260038) (lf 10134659219)) (node (lf 1515703) (lf 1080983767806247002) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 8486529200181396406336) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056411) (lf 828747002958528520) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 117653516009483) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295801989) (lf 1080981565829988392) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 8191291194421656813580) (lf 3195163) (lf 3195163))) (node (node (lf 56628540153895) (lf 1035945571368353878) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241787917) (lf 9150593961442522431532) (lf 6241787917) (lf 6241787917)) (node (lf 15638257893) (lf 137998775877654) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 7969786158045244817434) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 999895880608120864) (lf 1335429)) (node (lf 58827831894059) (lf 1026943869403299936) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 7822284278442500816950) (lf 14966989007) (lf 14966989007)) (node (lf 7584194667) (lf 138001058578458) (lf 7584194667) (lf 7584194667))) (node (node (lf 774698310208405636) (lf 100066028216374) (lf 104465954062378) (lf 774698310208405636)) (node (lf 132504104607889) (lf 981884784794615862) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 119853881704506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13651122103079349665842) (lf 1130517867491098672) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220741) (lf 981879282806915083) (lf 8781541999571487998020) (lf 1220741)) (node (lf 105565935550622) (lf 963864884028997672) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 8486511196778003169364) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 127556100620296) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 954868679756480523) (lf 6375596055) (lf 6375596055)) (node (lf 15637995717) (lf 1117024657037197352) (lf 15637995717) (lf 15637995717)) (node (lf 6778806339) (lf 1080990361923174502) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 828753601907441700) (lf 4630585349)) (node (lf 33538124898317) (lf 1080989263955099748) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 8486466144289054965814) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 138001997414432) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695883) (lf 125354795655268) (lf 999900284157935664) (lf 1695883)) (node (lf 12416606357) (lf 954868684588482624) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 136347495776314) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 138001864179780) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 100064886734902) (lf 1044949476315889738) (lf 14429708439)) (node (lf 140750441873584) (lf 117653516009512) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510338135) (lf 981902373625217110) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 8781343810401557757964) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 1080969471201902603) (lf 2885984291) (lf 2885984291)) (node (lf 15638077577) (lf 1080958476085575724) (lf 15638077577) (lf 15638077577)) (node (lf 130307497435301) (lf 1130512367248523272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 7674755344256643710998) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7231862348606289805445) (lf 3539315) (lf 7305703377987562766374) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 136347495776267) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 9150611981338590085174) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 1130534359360454692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731940489) (lf 94560953106443) (lf 111063426596938) (lf 9731940489)) (node (lf 135802102669479) (lf 1117009266290393172) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 9150548936441364922432) (lf 16711885015) (lf 16711885015)) (node (lf 1117028512710705334) (lf 1130534361642156102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118759605059732) (lf 100064887128118) (lf 118759605059732) (lf 118759605059732)) (node (lf 15235342531) (lf 1116998268757737512) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099679) (lf 9150666042126304673878) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260687) (lf 1044928581433901068) (lf 3260687) (lf 3260687))) (node (node (lf 10773096719422698307588) (lf 1080980468130512980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119860593516682) (lf 8265105209906579554348) (lf 119860593516682) (lf 119860593516682)) (node (lf 135805324288167) (lf 1130512367516958732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 828755800259641370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1187977) (lf 3506557) (lf 999903582021730342) (lf 1187977)) (node (lf 62126769446959) (lf 819749700650844204) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 1008922871206674490) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014928) (lf 138001058709546) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 7113867275) (lf 972891881070067792) (lf 10403111059)) (node (lf 16711622839) (lf 123155772162144) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955624935450) (lf 1035933474525855808) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 761917) (lf 1044925282630533128) (lf 761917) (lf 761917))) (node (node (lf 981871590655615114) (lf 123154631229498) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630279) (lf 1035947767908483112) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 8486529217773582450784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 828753600833699860) (lf 3326235) (lf 3326235))) (node (node (lf 88859811120685952419553286) (lf 1080981567373705302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285802479628) (lf 1035922479409578028) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 136905372803301) (lf 1130500273559961622) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490133) (lf 127555698114586) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 7453376403172240179226) (lf 286725)) (node (lf 1035927981061849222) (lf 1008926169741606923) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 9150666019036560490540) (lf 5436465223) (lf 5436465223)) (node (lf 61030211084331) (lf 1130514567211335702) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 614411) (lf 3441023) (lf 1044953871946547238) (lf 614411)) (node (lf 62126769446953) (lf 981879287236476972) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573102740) (lf 1117009263874179130) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445818463007429755056) (lf 1130522265135022122) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 136347495235595) (lf 127557845844056) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 1080989265364385892) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066955) (lf 8412679184486756958292) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105581) (lf 8781397851398063046664) (lf 2105581) (lf 2105581))) (node (node (lf 86321998758028) (lf 126453166161978) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768159698950) (lf 1035951066443415592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 8855473106447699329120) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 1044919786011836438) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3375461) (lf 122058139484192) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 123152416636939) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 864791191127326774) (lf 14966972615) (lf 14966972615)) (node (lf 925805) (lf 1130517866014703642) (lf 925805) (lf 925805))) (node (node (lf 253963) (lf 10470121530) (lf 909831589742592042) (lf 253963)) (node (lf 131954281685136) (lf 1116992773615976502) (lf 131954281685136) (lf 131954281685136)) (node (lf 122609976631447) (lf 123152416636986) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 12752191605) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 1026915279751708683) (lf 7674755370644922777670) (lf 14295474325)) (node (lf 1581121) (lf 94565113888808) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 8855464092651374805076) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 1071984263790706696) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 981890277923356683) (lf 14966579351) (lf 14966579351)) (node (lf 15638143175) (lf 8264961094718503436332) (lf 15638143175) (lf 15638143175)) (node (lf 15369789635) (lf 16845881461) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 104465953898518) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 1044931881579446308) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 1117018061242564708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069898670224) (lf 8412697182392592056374) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960527) (lf 16846225440) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 10469851147) (lf 1071961176730878000) (lf 1187857)) (node (lf 101167016476820) (lf 1035933477881299008) (lf 101167016476820) (lf 101167016476820)) (node (lf 1549291054346977364) (lf 8412670166292385923136) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 974935) (lf 138003206357080) (lf 974935) (lf 974935))) (node (node (lf 10134659209) (lf 963870381587218443) (lf 1071984268219891786) (lf 10134659209)) (node (lf 5033746499) (lf 7114014760) (lf 5033746499) (lf 5033746499)) (node (lf 6376087631) (lf 8855446079352376918102) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 972854491231813644) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 963886877818667092) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874094915720) (lf 8265006130714777223212) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1062977070777794724) (lf 138004279656456) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408193) (lf 8191327228716233981974) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3449251) (lf 891813892429758502) (lf 581639)) (node (lf 1062944631225090188) (lf 94568469332008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 954868679756480570) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792527724592) (lf 138001461329958) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14027202705) (lf 105562176487464) (lf 130854635896942) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 117658214023254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 8855419045659984740416) (lf 16711885013) (lf 16711885013)) (node (lf 206716307144792) (lf 1130525566220091472) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50029859659795) (lf 1116992771199516683) (lf 50029859659795) (lf 50029859659795)) (node (lf 6778560579) (lf 1035944469373550632) (lf 6778560579) (lf 6778560579)) (node (lf 1008928926440472734) (lf 9150593986731289870426) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227925) (lf 909828289194442764) (lf 3227925) (lf 3227925))) (node (node (lf 15369347237) (lf 1008923973335646294) (lf 15369347237) (lf 15369347237)) (node (lf 7315529803) (lf 981879283881033772) (lf 7315529803) (lf 7315529803)) (node (lf 9076870068535266394278) (lf 1130534357749841932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440973) (lf 7674611231267590848538) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 1044953871141240858) (lf 286739)) (node (lf 26940786663433) (lf 1035947770391609434) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 981884780365168694) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 138004279771158) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 105562176487435) (lf 1071984265803972646) (lf 1663115)) (node (lf 91882494582086001678942224) (lf 94568469839916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 1035945568885194810) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 101166881873968) (lf 958515) (lf 958515))) (node (node (lf 1220755) (lf 94561892663307) (lf 130857454469230) (lf 1220755)) (node (lf 1414163272302936090) (lf 1117019161895043174) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986864223) (lf 8781442887394336833544) (lf 7986864223) (lf 7986864223))) (node (node (lf 120956816359564) (lf 131948912001035) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430101703) (lf 1080989262411497512) (lf 14430101703) (lf 14430101703)) (node (lf 1153045214564942040) (lf 9150666047623862812768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 104463671230486) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3506533) (lf 909834881834975264) (lf 1597587)) (node (lf 1417261) (lf 1117015861950873696) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8412670160794827784246) (lf 1712209) (lf 1712209)) (node (lf 892973) (lf 1130534358689366042) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 116558702215175) (lf 7969885246033140170794) (lf 647215)) (node (lf 3691405331) (lf 119857237147706) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068439) (lf 125351439925306) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 138002669437008) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 94567328989228) (lf 8191291226307494019142) (lf 47832447049751)) (node (lf 1441187618913386528) (lf 1026920777309929512) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 9150621005030519259220) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 1044917586317459468) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293649) (lf 1026926274868150283) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638077637) (lf 954857684640153644) (lf 15638077637) (lf 15638077637)) (node (lf 1035953273856082082) (lf 137997836353544) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 1071957876451164182) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 127555698196516) (lf 13221568645)) (node (lf 97318390292645) (lf 1080990361923141643) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 8412724203990356328502) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235982) (lf 1130500274499485732) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 131951865454704) (lf 7969930285327948841008) (lf 5435957261)) (node (lf 30239992635415) (lf 963886878959517780) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 9150539929242110165056) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 138004682752110) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 1008906381149601846) (lf 1071984269159415896) (lf 14563860617)) (node (lf 6644392003) (lf 963875879145439272) (lf 6644392003) (lf 6644392003)) (node (lf 105784551419033653416149022) (lf 8855464093750886432854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 1044926382410612748) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 1026937272333533268) (lf 15235080355) (lf 15235080355)) (node (lf 6107553867) (lf 8855301941074556616748) (lf 6107553867) (lf 6107553867)) (node (lf 13208400242012121219110) (lf 137998104789004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 1071984264730230806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3187075) (lf 999900283486847014) (lf 1630343)) (node (lf 7449485359) (lf 117658213859368) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 1026926274868150330) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507191877809) (lf 1130522264866586662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 123154362794024) (lf 972886383511928902) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1026940572277702746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 1008911876761583680) (lf 2040025) (lf 2040025)) (node (lf 1153058410315055288) (lf 138004280361054) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404368998033136959498) (lf 116553870163979) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369543875) (lf 1008923970718318632) (lf 15369543875) (lf 15369543875)) (node (lf 53332690051105) (lf 9150612001129799385178) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 1044943974596919308) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 1026938369496236043) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 8486511174787770613804) (lf 7315480589) (lf 7315480589)) (node (lf 9076870067985174806694) (lf 138001461182484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 8781415875692177211418) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 127554489204768) (lf 1106053)) (node (lf 1400875) (lf 1080983764853276683) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 100062672142390) (lf 7449862223) (lf 7449862223)) (node (lf 13355929156955920744490) (lf 1130494776270176282) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293049477) (lf 10470121512) (lf 7453277332776530870314) (lf 95118293049477)) (node (lf 106114751766673) (lf 864791194482769974) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1008926169741606970) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 1130511270421233712) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 954857684640038923) (lf 1071978769856446558) (lf 14295408787)) (node (lf 4094124077) (lf 94561892663336) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 8855419056655101018196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25636487262) (lf 999900281473581064) (lf 25636487262) (lf 25636487262))) (node (node (lf 6375612447) (lf 136348770959418) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 1117019159478976552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 1080989262411546724) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 127553415413782) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3424615) (lf 1071967769371164704) (lf 872488965)) (node (lf 59926672416811) (lf 1035953265466703883) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716473473078771728) (lf 8043744286519220420662) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 138000520839200) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 117658214260822) (lf 104465954111536) (lf 1302673)) (node (lf 1466515) (lf 10469851194) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1080990361923141690) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 16846225592) (lf 958565) (lf 958565))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 8781623065464292442182) (lf 84023517546408279781031942)) (node (lf 1153027620231119024) (lf 1116992771199516712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690034775) (lf 8265123247394833252438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 105562176831552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15637979273) (lf 1026915279751823404) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076771388835266596) (lf 1130500272620437512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 7969876227838769135638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 828755801064947750) (lf 11074183301)) (node (lf 130303739125925) (lf 1117019160754192486) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 9150593966940080570422) (lf 14430150867) (lf 14430150867)) (node (lf 131957436235982) (lf 1130514568150859812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288604689) (lf 136349911965816) (lf 1071984266475061296) (lf 3288604689)) (node (lf 105015777091751) (lf 1035944472997576788) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 8486466149786613104704) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 1130522267014070342) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 1026920779927552054) (lf 14564139145) (lf 14564139145)) (node (lf 15235326147) (lf 1035933474257109032) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 9150621006130030886998) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162383) (lf 7231889365801174908940) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 116557293109332) (lf 1351717) (lf 1351717)) (node (lf 119860593516738) (lf 8486457131592242069548) (lf 119860593516738) (lf 119860593516738)) (node (lf 135805726957799) (lf 1130500272888872972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 891797393312579610) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 891817190964641830) (lf 9740061023700435124228)) (node (lf 1450033) (lf 126454307012648) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1116998268757737530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 1071947978631921702) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 125353654517800) (lf 936859785516154954) (lf 10403094675)) (node (lf 16711622839) (lf 1117012564825276506) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1026926275271098432) (lf 52232909840411) (lf 52232909840411)) (node (lf 958525) (lf 101164196823048) (lf 958525) (lf 958525))) (node (node (lf 120407060603027) (lf 119852807700491) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369543813) (lf 1117010363385823272) (lf 15369543813) (lf 15369543813)) (node (lf 53332555800609) (lf 1080983764853407834) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244315) (lf 8781587004781436207116) (lf 3244315) (lf 3244315))) (node (node (lf 88858040197222780681601030) (lf 117656804737110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529741) (lf 1026915280154820652) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803303) (lf 1130493676490096662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391829) (lf 104465953931290) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 127555160375328) (lf 1597573)) (node (lf 58827831861283) (lf 1035951068658057312) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 7896071254737473241142) (lf 16040730831) (lf 16040730831)) (node (lf 7315742821) (lf 138001461231642) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 100066027552779) (lf 882806693443436586) (lf 139275)) (node (lf 105564995944592) (lf 1008906382558887990) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038389123694614) (lf 1080983764853276730) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 1130522265537675312) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 981879286095626284) (lf 7969903274725300846660) (lf 14295408773)) (node (lf 12886466742) (lf 981879282806915112) (lf 12886466742) (lf 12886466742)) (node (lf 761947) (lf 1008922871877861460) (lf 761947) (lf 761947)) (node (lf 17248952545) (lf 7969903241739952013320) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671579287) (lf 954868683447631936) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 819749694074175532) (lf 13356277897) (lf 13356277897)) (node (lf 6778806307) (lf 1117019159479009382) (lf 6778806307) (lf 6778806307)) (node (lf 3260715) (lf 855775198732140566) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1044926384021225508) (lf 1409392645)) (node (lf 33538393350181) (lf 1080989262411497483) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 963870382929657910) (lf 16175079633) (lf 16175079633)) (node (lf 7584211023) (lf 111058526748704) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302663) (lf 125354795368459) (lf 127555698294832) (lf 1302663)) (node (lf 12013838485) (lf 963875883843240000) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 1117024657037197370) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 138001998397510) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 864791188308672523) (lf 8781587038866296668234) (lf 14429905047)) (node (lf 1597507) (lf 119852807700520) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 9150566962934502342742) (lf 53332690001951) (lf 53332690001951)) (node (lf 3482023) (lf 882782497342226444) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1116998269764829248) (lf 2886000675) (lf 2886000675)) (node (lf 15638143113) (lf 1116987273641410604) (lf 15638143113) (lf 15638143113)) (node (lf 1062977070778040516) (lf 1130514566271811592) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506491) (lf 7969903249436533407766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3252619) (lf 7969786164642314584102) (lf 1105927)) (node (lf 130303739076749) (lf 136348770959466) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 9150620988537844842550) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 1130496976098770982) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 94567328481320) (lf 114361961480272) (lf 11879456909)) (node (lf 105015642841255) (lf 981902376980660310) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 8265123235300205346880) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 1130517869235929162) (lf 2039929) (lf 2039929))) (node (node (lf 972878684649324680) (lf 1080963975187660854) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161633475) (lf 963886874261880872) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 8412724223781565628506) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293455) (lf 828759097855049740) (lf 3293455) (lf 3293455))) (node (node (lf 11611185315) (lf 1117009264881107028) (lf 11611185315) (lf 11611185315)) (node (lf 119860392116362) (lf 8486466138791496826924) (lf 119860392116362) (lf 119860392116362)) (node (lf 128108608413863) (lf 1130514566540247052) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 855777398023864346) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 3539325) (lf 127556100866086) (lf 1138699)) (node (lf 35737416605737) (lf 94568469446700) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217476) (lf 1026937269984591930) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107210014896) (lf 138001461362730) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 9329000488) (lf 999913478834339920) (lf 12013723795)) (node (lf 1581241) (lf 1080987066341130336) (lf 1581241) (lf 1581241)) (node (lf 12765561280206010400794) (lf 9150620994035402981440) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1711431637323710524) (lf 828753600028393480) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 981870491076804746) (lf 125353386082362) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12027664488512300269574) (lf 119853881704488) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738600517664) (lf 1026943867457142880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 909831588266197012) (lf 3178785) (lf 3178785))) (node (node (lf 88859811120685952352403462) (lf 1080981565829988363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285399777292) (lf 8855473077860397006892) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175145189) (lf 138001058545686) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 909831588668850202) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p39811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c41c0875b257f217c3ea52bd84aa08a295dc06500ce39a26cec08504de1bd495d840b0cbe36746b98cb704360a3c3d487290eae1e2c05892b702d2385a95dc6f51cda3b5495b84150f261cdc3ec8381070a0d1c2448edf084615a295cc1b904594ade0df81f8a56b0224959c6f507b94ac638086ab0d3e0bb419e831ea55f0d1c956c497070d4aae37a92a2a55347e4953c02d04594a9603281f7243206e41168e7aa54712b42b452a18dea104420a8e9b23563a6294fc60d068e13dc1e952178116485a939cbff0c86300a935d1ab1db11eb63d69257244a3aec93592731cf949e607580f124723862939cebb0f5a49ac380808524e60cf418f8321059a0b8c0c881a9034249e294ec0f10e694a5e5cc821b169149d6039800502610a4614880b0a4e73aec3d6926b1d2149c60478419018949ae92b922500da1c1437a82d7064a080c05d80c3032206a40d080310372070c0c583e124d649c470d8dd71c9e39ec7508e9b09ee08ec543527180c64a1c938927524e608c411a8dd0a4eb09bc7208e251dc2035c20b923ca4e31c140c586f51baa393470c8e831d12090427b8a86a4d7069405d922524e237ea3d6c06d24d6070c93a8ebb0e021eb40c881a9034a068419e831f059a4a5a94dd29101611cd639a80b0a533217c3b55297811249a494392791d214a5624b8dfea5272d6431d8b5aa4f309bc6ff8e391c3a018c07880d7026249e4948c76b251f217c3ad47358e6a1d723d6c70123f50a463af82910e6e1eb2946c19903363832945c00907014a263068e06a50f020c0428e18a50b036c0698dc0a507386c0cc8dfca50338640cc8dfaa4df21bc3b4526ba4d601b4355926f040548f6031923ca4ff01cc93ec0b1241f483c3a2527b892e04da93ccdff1d66018c20b80b0a4ef01b493ac2d704051de64238778a4e709cc04286f5082218345f382230f361cb43ac80b101ae384c27b8e44a4e300b491c80310dea030c0d481a507c237f46fb8df31c0e3834118860d09ee2f9a935c6ab24d649be16b82c2a4db2c9c3218b24a4d70074381808924d2098c901809ca4d3072c1165267864e06c2932c33124c70b5c18f47358e6a1db4098526184da019405892150eb60c9c398831f0f1e0b340fb525f864e0b3418f522fa45e1e2a92ec19902610a3614691a503ed496e437878aa4b321c43ba52578e0609941349255811a0714116525390de1f42928c8710eb1493e394924d8efe06ca91dc0f100c648ea925c0d7249306c40589247a41e1dfa922c6f52487022c0be52078d561a7c035806d05da481a920c0b7053d48fe394874500e548f607880b124771d5c3ac875b0e521cb4398877f0eea1dac0d9816f0a6e04ca91cc1a123f148de032820f026207dc3b69235908e1e42919c13100e648c63b4922f90de1d12916c2ff063d48ae3c0922990e21d9275dd22905fe3aea914c31f05ea3aea913c88310a548960468228a4471cdc3c95221862a1bfa90fc877107948763c980b10e6e1d7a90bc6f5242d486e0459216a43306fc0fb521781fa060290ac28d242702c4908c7a9241f21bc3ab520d80a20262905c6f50826103c904cedd23563b92903c0bf0649481626b84b4a40702dc192520180da47fe0e18202a3fb01b40e18204909f2224331873f8e7e213a8fdc33d064145b635e871322da454a8fcc6f523ef022c0c0516f8d7a45ba3dac65901860c823a0c7410f6947d60e681cf0d6547ce2fd86eaa3e31f1419651ef827e0bb28f6c11902b547ae35e8714a37b46f43db473d90ca1cf43e4832aa3d30acc16251e78daa0bdc37751e58daa1c7417d86eea3771c648dd51e3827e12da8f0c1c900651d0e3a187c4a3bf071402981ec899f115c26791caa3bb1b2438a51db88ae47328ecc32d05a6475e3e287af91061eba8eac1a90645474e18182c4a3a3046c0c451cf88ae13448e6c5312397046c24051c985fe471e09082c4a38b1b4c26e871d06021bba42bc8570d391fe643387f8a3870b1402b81eca383204c41287be9017220c40551bf901646f64418860a37717dc37551b98c061baa8dbc73d0f660b4a3ffc8830ffd46d614e80c4a367454c2be91b190ca219c41051af8b7e1c2c23f51ad8d920b428d5c08f08420d641f051a98e361bca8d3c28f234b1e2c43787a8800300240028001080e123c1bf813323471f5c8d0c8470ed9467e05e80c10065467635b85b923371bfc415886710f107260e381c90d65466633e9197885603128cac71d0de5464e36886f0902f21bc40b51918fa2463e43787eca31b043c0ef803289731a7c25a8c90896712e435184b2a3171c0438285948b1316242c2870c8ac736fc27b8dc487b3023c1a983d88abf158c061855ea31310742b243d988320f628c3c6ff065621d443b87c6a30b07ac0f18032a307147c1e8862109f21bfc4059181910621ca8bfc6b50dc616d48bec863105321dc414517b848a45e637f87a710a221ea8bbc6b10d46067c0d082eaa2eb147c1e884fea2e7146c27d517188721104062516f8dc61c4c8b6c86122d7220c44051698e360bf48b3c4ed0ddd4596082817aa2c71ab435182030bd534366868d210982351a686c4c3098a34328b0c6b50d861b928afcacb062a2ae28aecacb06322a428adc45b08ba00ca8acc2ab062a0c2a8abc51b0a6e114427c515583ea084a8a9c6b50dc1) (ReplayFast.packedGroup 6 0xb229a0c6e3267b1bfc431887710e91e564288794a41f02c490780749cdf1c04382858f0d3e1aa425a8df91c6639c4737848d0ae63512902c66f0ca91b961c984ba8933082c72942b18562126225cc331063d0ac637a82b1193a1aa491693331b4e04ac1818cbd26762184441888123d614d42a28539192212e426b8ca685630ac490286e5184d4cee35e86e2a40b0ac4372831f1d524ccc0958da70d920c0c68192050a6a47ac99d8880a40b1bd4672869f0d523b2c2a2853919b2481467753198d564c6299cc573091a14d425a858f1a89256e9248e6091f70bfc161480d910a1ede43b880c8dcb0bfc24cc6ab11f63aa2158c327062a0c7c9998da702563aa415882ab061a1edc3e088830f9e2184446849906061b92432c28706551b968ee86f51af21a7c35485350a8a14e46ad92051b19126636186e285631bd4624895b09320c9c18f93330256369c18a869f0d524ce463186bd267a0c3418781c105624d043e487cd10ce1f3c432888d0dca47ac25e85350a8a12d461f534180c60cac196827f04f206541118131267f4a643ce533d8d7a0c9c18f8da70f6e4cee44188610dc54ce61939337863e0c0c75451f1a4da1edc44191f0a66b219c43253339c3e4cc690b8e00a65f04241624b59a42e3872401c803104a222a3fbc8770fed126624c922d16b14cb608c82c496b31aac47dc2c5261e387224cc701093209dc47d8b5924430bfc19c48fb9c3e485c5a386ab0d3e0c5447d926d16664cbc17548fb968e0c543a144999c76387c6d38b470dea2dfc380833b1d2a2d641948ea9093208bc98f8e7f046e4cbc3db888310e6488224cce951d520ca406b8e1f242e38040ca86f516fe23f43818b27265a39fc132826b24e637bc076932f0f8223ec3e7888d09314cbe5a3926d05ea2cca24cc7130e2e1b2424c854725f14cb670f9217168e23fc355869f042e0c3c3e087cf111a23ec38986c924d20bc459948fb8f821f3c44688150f6e220c43986f516fe23ec20b84110e2a1a4c28048fb84de369c5a386f516fe23f447d92130cba488628f9220a6570f847615329845a39fa3a1c32b0e861eda993c65b0ca14c96363853d0e294c8e9778ec2a6433b0c2088ecea63f022c114531d83420c9298dc1b90455485e0cf9216a4e7022c37a9272a62f022c37a80370072376c6f7927381ee060c0bf526d85560c328fdc41f0cd2195246ec883110247aa3b2c76510e21d1a46cd22504ee1bd435586a70d3e1c04381922d23f63aec3d6826f24e62c5c58f8b2711ba2364936863b0c8e179c2f78b2923561a0c1de931726224c6698782c4a62f05a49759212a62338643068e24a4e709dc8fd87ad1d7648b4732820f1b723adc13b86a70d3e1c0438183bd0d063abc1d5865f0bde49ca8fdd22d04ee1c0498891fa8ac7158c6d6531582d215247155311a45a489413b86f50d3e1c0435480c3032206840d281a90cb24a1c19e92b10bc20c7c25d82cd26223aac7599315163e151458e5315882609e41428dff1c3a125c989c0f125f14c4637a8bc517861514759527b84d609b472f527980c63a247409279033a49ea97dc413081e4bea987c0f72471483605b80bb24194c3618282fd063d0a4632886590cb6100c1485309a6120c92974d2e91be6064c6fa530b832238d40c981951c32485c6fd4de9826203c40768de88c9701943ae87910162192c0ff5251844602c4928879a8f3321bc3cc522d85ea48b2984c2f306411cc637a8e8323563a02394c06504de02c43ad87310f1e1d5c39487a9256e4864166831f064e18f41495261811a08a4116822f03724982983c1bf0b9a07fa982c0b1251f4a3c90c530390be1e3a980c1a505b20c9297fc78325fb217c3a452e78dea36fc8d58dbca553019410792e6a4933aec13787ad25fa4c0495492ff034a485c16c8e17063e38cc1938193029a36cc0309248a5ff1eb495493011bf24bfc0ca8e32a55301fc04180851c2e397c0d092a8a603035c71952ff8f5a37e40318ebb25fa09bc05887570eb61ca4398877f0ed638cc97980630dea04c409982cd09120c7c19381b70ad6157c29e8e70a5fb1bd4208841525f739ac8d58e68a5f3018c0589291026d4bce07580f125e54bde06d80b0a5eb220c3db52f3a472385a978c0c306494bbe37a92ed811e0f72975c0d701a636ba974c1950332384a973c03900e54b9673585cd1da54b8e4388752a427484c14752e18dea385c71285cd2356388a8c0c69d0dfe460442952df8eae1e640588169044d4b7696c8714a5b71ad48f592d98dfe460444052d7a2d6209a96aced525563b9a913c5b50d3a489c41352cd80a60262964c087259a01940d292ab1d12066c96480b1242a1d6c1938731063e1e3c16681fca59b035c71a52c9834a4aac74484f70336021c0329217045e1cb405880c701a603346da8dd525924b32396c08700ca1d643ad872d0e621dd43c781f9001e05ba969c8710f354a3e947878ea5a3019495b52ab884e4aaa8d3ce6b1b7e4adc06991a6a59f015404e52cd8112012404c52cb8c7632d2964c705258f051c0c452b588324ad2945c411082a3b4a39dc7db01621cec3b047378f161e4c39487370e8a1f6494552c58e624b0e3ad80b0a50b4a1413786f5250e38647408e851b6a105432f8d73196e05a405887570eb61ca439887450faa4a2e9458076a583)) (q (ReplayFast.packedGroup 6 0x1e7c3c8875d0106034406180b7037e09c405881ff0b920a7c32c822f04464ddc32281a91d9d39360688191016e0184779808326c61da43b6886f108e1d143ae87910f3e49cc107820d1bd64dbc14f82a7269608bc7268e5b037e09c43358223016207fc3228e5c9bd706440618e4f037e09c405881ff2542172432c8ea493d30c9c0be8705031627a477980830e0a05f40c5806103223bcc9b1876910de1d143b688470f2249cc106820f0ed6217c3bb80f11bd605bc27b92751d4206a474a5275a69639640d48e52a4e703440c880c300c248cc039826d04e209d4003803b1c9e07ec9b785c90cb23a32779c0d102fa0644779923304da09c470d936f1c313bce0be820f041a49ca6f5c0d102fa064403086f51bd6211c3b6878526c604d40d98e25091215ac8d5855f1c46125c7154deb81a21d2c7798deaa4e74d3470d4ef38f221c140be818b018602ec37a83dd0076001c72b9273041e3bca939c0d10322030c030923303f609d42e48ec30cb23aea6f5c70502fa062c0308073041e08346f58e571de74d2c74d4deb818602ec95949e982fa064406180bb00c21bd470b808301e24d8c3b5885f0eee05bc4f483dd1cd527a627b87539ce206a4733417d83421d4c73393310346485c06180bb0dea4d9c9c98219241605f210cc7050dea1a7c38086a9010a02040438e351baa3a0c39891ab256a125c25d85911d0a15d44f4417da6ce068473f81a1262e08649c98ef3266206840c880c3017e02ec03086f502fa05fc016802f01d60f84098876d108e1d743eb80b104e608147618ecf0b9217849578ebe843301c406892eb0192086471b417d80e205f493a81a102fa4cac9c98ef32662064403080b10eae1d6c6f5886f10be1d543bf876b046a04d49398e36a65709ac74a417da7264cc40b2930f0346068490b819101860184382869f0e021aa40be82191bd602c4139821d1c763b3c32c86550cde17842c88ec509763afc2ba8497191537ae7799331032201843ab875b10de217c3bf876b026204d40768deb24e714f40d9526785ea0baa6f5cdcf24e637aa10cc165261e030c06880d51c86373c95a932b1c8105f69b38165261e06840c880610e0a1c0404880c9031e1d541178219047602c43ab886f0efe05f493382c106714e4e0d181a11d954e46061840d08223b6477893798bc21962779cef303460b343a98e7126ce3a240b2930f018602fc05d86f504063bbc018938507c23bc43068ee09de71d4c0d08ef31ccd4bee37a92fa9de7030c05d86f51de6482e20784170826482c32c85e107ba3b4a779d3672662068477987d50fae217c423875b0eda39fc9bc82731d9e4e3e9c28ecca65718349028e489de73bcc16681a1018602fc05d86f5040600c49954ef3a6ce0b349988165261e02fc0308ef30c1a082474585c90bbe4abc74051ff817e47fa779c2cd266202fc03082090b924abc9c78edd0bbe3bca9c7c5e1270a3b6a9c6c2111cb54e2e2e48204a7134e1470753878aea10da9c2c0c30bb619623a9c1a1242e1d4c700527581a24bac71b4753a4ea06843a9820f1d294ae605d921903ee4ab695c8e34a46701843a6881b0f2607dc0078007246549d695687528e9b01843a6876f24e94e0e20b920aa55b059498781a1041a4ab4729937f1d99391e723866b1c914ab61068327255938c671a93651c614e0605b80d1019203547188e471b9e390c12d867905454ab69568165261e068c0d081910186018471d8e5301a24d9473f9377108e1e140d852ad82ca4c3c0d181a10322030c05d80610dea4cc43a98e3b1d96083c10681f303ea034474a8e531d9a4d9473f808526fe0c9c9c086551d9e105c30680b11d861d6c8d583e110be3afc19f87d525594e0633586791d9e3b1420b92478aea02c492381b6a6ff4d9473f80c3016e02ec37a82a70cd63b3c30683dd1d854cc60d09330a6fb4dbc6e5537b8dea103c2098e072356380a3a9c1a100c24c5c71d80d100e61d143a3886f10e21d5c3b4875326f202a413682711d2a39fc98f936f045e024c6ed5379834238ec06881a31d96064403086f526f237bc0768133092e3afc8d58ec3010e103c0585379834238ec06881a31d96064406180bb00c249cc6ed80810162103c9598ec2a4cf064405b870304ce38c4933829ea6ef09c40df80850eba1e4405881ff0b92191432c920b1de14dd694c87769c9f393c92a8e7a85b30b6425c5365838a4d929b9c3e11d351f6e3e187daa6e3037c9b78e5f04e6399c73c83310cd60a9a9b7c08904a208a29b6c66b0ca94dae3ac80b0a31f02c421b918f0ead4da601c806101a201d43b2c765021537a637a8de90262022c075817ea6cf02349345365811a093c1155277838649da3aac0610192024c03a92fd0ea94d8e0788130a6c30684190535f810a08829aed33b0427084c3ca8868a6771ad499d53598c9a1a9c34f87010e064d620bec08b0e0a1bd414f80b701be05f48fc80f7031d4d6e13f82811a014d662f2841b0cf94d5e18a832aa61f0ac49a4807105ea485c355869f02b24c3c1755355910a4d4e43b87b8a6a301840688195036204c49a7d2990f0510e638286f50e02157c2b484390b294ce6382869f0e021aa499c534d9c2a4d2e06f825b053d4d2615882f51c394b3604492cca68f1c140c48b12a59b037c12d92cca68b4cd43e4534383ae) (q (ReplayFast.packedGroup 6 0x48fe91f8756a543105c924819100c2020c05892750eae21bc3a88df7034a020c05d8e7f04524dbc11787531bb549d620b92490322018404180b10eb221c43ee87751bee069406180bb0dea0f74041841703223b0c27b92358c1a48d2924cdf7034a39460688e3a9bef38c404c817d032202ec0308df31bf23834041864526f639446fd822d006207146fb820d2492384413a92752476034c064937d1bf949d606180bf0d3e1aa42e485cd1c06383c1cb83a70969492604c817d1be638c470680bb01861bd47288dfb045a00c41f08e0709ee37e40e28df7041a4dec32280830322018438287010cb219542e49249247609b46fe866f1bea38242c8857516f148ee90e81f89ca302647188e0d26f637e4322817d1be6020c0c880c300c209c47288e110cb219542e4923b03f21e4c40d875f0162492606980d51bfa19bc704523b841e37f43b78e0e9ca302646fc82711c6238349bd817d1be6020c0c880611ca2381c27b860d1bea0344058875910e21dd43ee923587a64696008816e9ca305f46f980830322030c05d80610dea46ac1f08e03067e17341c087d510be1d6c05880d11be938c604c81a91c27069c700476f81864db2322c0bb037206fc1168dfa83fb1dbc0fe40998132191471d477b8c1a39fa3b7d1a50525191604c89e91c8a1dec322817d0186384c718876f1ca209b413882751c6e38d4724922505321952728c17d1c26020c0c880c30176018471c83311c6e034c7288e490cb219542e4865b05261eac42f878f03f24adc9564e519c6e105c93087291c6938c60be8e130106064405b8061041e083471c8e371c6212e41988e508ef702640be89e90ef6384a4f4c1a91c751dee04183270c8a02640c880b700c239143bd820f041a27a418f8e371c62394616682a7270209c47238417253927a60c880b700c2396c74a8e531d9a0a7c1539365269619ac9bf822f1cfe376c76782710192105c928477b813239141938645018602ec37a876f13d2396c07880830322030c03086f50ef63b1406a840901621d643ad887110be1dd43c781f90b92196476785cd1d7e46ac76184f702dd1dee72d80f100c239440fc879310361f6491a8ec309ee1dea91ac0c301761bd48d583e11d7e0cfc24b8413070d394606185c90cb23b3c2e68ecd07463afa3bdc08303221dec0b74e1b90ee215434e49e984da09c413a8e951cfe3b3c116936f0caa00c46ed866f07c23b141f48ec28edf03c432280990186018418f82cd13d239043b7826d04e209d471b8e351c924dbc32a8dcf0cde0fa4721476f80c2064495c879310361dbc9b149e98322030c05d86f523560f8471e8031092e08b409b8e350eda09c491a92188c971dac9b146459c66026604c89e90c8a192c70d82cd0972399270dc09913d2191497993508c9727a404c86450256030c73092b12492196432a85f91ce919160d480d102fa064406180bb00c21bd4322864b1ca21e0c3c2885f108e1cbc3a4875d247601cc10781f303e2386c750808301e202c400a840f067e4dca91dc0d10322030c03080031d62083c0f98ea10162103c9778e9a9d63034403cc06100f1394606881910361192e32282cd035203440be819100c212e470e8eb301e2192c72892750e8a1d24437885f0ed21e0c09981b7092e12342ba8eab1d620e84757464b82fa387404180d10322030c05d806126ca39f491d82710162103c9598eac8c8b05f40c8864b1c9a386c70e83310c8949d6030820d007601ca4f4c09902fa27a470f8e4d81e24d424f4c09913d2399a716c0f1010638b40b649e982fa03440c880610e0a1c0493a8189031639340d8805106761e0c42f874900ea02dc05d803b1ca6096c04e4099864e0264166831f13d2393493ac17d1c3e03c409581ab01a2064403086f5254201d43a2886f0ed204cc244855f0ad649d2950c0b7017600d401b809b1bb549d6068819124e7018403a92338e92217c779c7830365396e05d81b9037e4ca2726c0d10322396c0d9878310be1d247264e5b82fa0b3418f8e1f01e204ac0d5819100c21bd42b5855f091204cc3b4886f0e8a3936382817d03160b3418f812b035614d4068806100ea01e401d820f24ea3a52716c6f50eee1dd442f88710ed61e040998deb836612242b5855e93d30c9c04c82cd063e399a04cc32701a205f40c880b700c227a43228e1701064d8c3b4876d10de211c3a887450eba1d3405880991c9600ec03982111cea3984732829f26e208bc3c8c0931ba5026606880b7017601843c88073006a00dc6e992cd0132398412a927a8f2305f470b8083064e034405b82791cc24b3414f8dd3045e1d4e01b80928e9b4bec3a9464582fa064406180b701761bd432586451c364c3c3a68e1526ca0a9c716866b1c5e0f74988474d81a205f40c880c300c208340dd92330e9a09d440d8e2f0f26396a322c1910c963934068806101064d8c3b4876d10de211c3a2875d0f2219146eb8deb006e0834039464b81a2083c13692328c8b01840c893630eda211c3c8876910de1d143a88e4d01a2030c322864b246601cc13a800700763bcc72dc1fb0b921962325c0d1016e0184106829f054e08bc939864b04ea3bcc3358e8b26ca396a939c083017606e4003822d01263752325c08303221e4406181ff0b9219643258ef39d1a4d9472e464580c206449b1876d108e) (ReplayFast.packedGroup 6 0x4a5e4f481a51c59236606186f5252e4e0c76c939111b14a5e32a93790cde3b642048ed4a4131bd4904527593d20264061938526f23b6a716c6f51d7e3b2c8d584f71d85383e39884f71d1127a60be809926ce4a1c0c880611c1e4a5c4f48e2f1c324d3413980b093d3383c04c93670dea49d44f48c9d1c5a06a473f8ecf26e24a7e3068ec29c5b1bd493a89e9193a4a7c707837d02fa1a9c34f81ab1d76190c31d8c9b193e17e42f249e9a4ea4a7c0c8806126da06a44f48e2d1c014db694f92971c1e05f404c9367250e064403081ab1d764dcc058827326fa03c46fd5275a53e4a5c707817d01324d9c943819100c24dec93a80b127020df437a869f0d5212ec0d5936d1d7549d694f828f02fa02649b3928703221d64438877502de03c493a8e00a6f74a7c94b8e0f02fa02649b39287032201840b5937b01624df49c0c1a926ff39fc1398ecea6fb02649b3817d0322030c05d80610dea06ac75d82731bf63a2424b84f726963a0c3b683e1108e0cfc3eb837ea6f7064437a87570eb621bc42f877f0ed64dcc29a81a91bd727a46fb8deb26954dce3ad885f0ed61d5c437877f253e0a3c04c817d032201840d592651c724dcc92fc1b124be4d8a9b9d29f252e026406180bf01761bd470684f72566381a94fd2971c1e05f404c9367250e0644030812b034a37dc73f8ecf04e602c43ac88710fba4dc494f8ec2a6e305f404c9367250e4a5c0c880611c1e3b3c73f82730162030c05f80bb0dea4aca9b6c2731bf63a2424b86491a794d3694b8e0f0132030c05f80bb0dea4bec959d2b307c14d2e0308132a663030c05b80bb0dea0f7404d8ddf09ee378a994c01d04094c4624b8e06a5f702649b3817d261e4bce9888e2ea5c318341e952b9816e02ec04d52b38eb6217c3ea833f006201849c58380a55b0b3410152979c1e10548ffcebb1d9d383e14780c301761bd432a866f1c1e103420383dd1dbd463e2ba918e9c1f0a3c04c817d1c1e387c9328e1c9c1f030c32c85c901324e140c88ecd034a06a470791ff1ddd4a4e4f48e44a517499475951ff81e247fa93ad2651bfd484697e87eea3ff01848ff428f81320a3c74a87ad270a3a8a8ffc4970266468c1c24e15a5de3b4a46cd1ab1dc1192e24b92f8851f02649b380c301761bd43808703051e19543d6833b24c6236470a864b050e3b3c73f8ea91d9a47fc01881c307c2098c761860d164d47fe04c817d1c3e4d9c9438191017e018410282030bbe0b3416d8ebf1c02105494e464b851e026406186550f5a1c0419d88d91c2a4d9c931817d01324d9c943819100c2387c767863f0162192c90a4e1581861954141828125263b3a46cc7010132030c14786550f5a0cec9b388d91c2a31d4680821b1cfd38569b3827f252e39fa46cc09926ce030c14786550f5a498c0618ecf11b2104499148d982fa387c04c9367250e064403092130162192e108875b1ca64ab442f91ff1c021dac1669362851f05f404c9367250e064405f80610e021c0c70a88d90f5a1a0c33f9263051e098c13281c3256a081410185df059a384c058875b10be387c3258df69c274a2c76e840d1dc937de7098eca851f196c04c9367051e37da8e1c0991c634d9c73f428f80c200ec10880730e92217c3d5828f046239fa6fbc09902fa37dc0d38e53013202fc355869f0386499c1014df7817e06ac8e18e589bcb1d5c05848d981324e1446c938d1d6e0bd48ff48d991b237dc11a87010e0602649c28687018619642f0865b02fa4d9c943819100c23b6c7188de5081a4ad4771520ba56a3b0a6fbc099270a49d246cc099270a4d9c74587010e0602649c2868726ce236413292b51c2a196c1358df70352482a6fbc099018619642f0938502fa4d9c943819100c237dc76c8ee1081a484a46cc8d924174e3c04c4e158132030c05d86f5241614d432d817d01324d9c9438191017e018470a87ad0356498c90882112559470e35581c3040a080c2f882db23854ab69568e52a4234d9c90881c304060b6c7544e158a6a05f404c9367250e064403093851bee38540d5926324224ab675482db23fd498e9958e7ea423484c73f82311ca5385629a8099270a37dc0be9367250e0644030921124c60c9c956826b1c2a02c2956c09924eb4d9c7455211813206949b38701067a0c7c166921104d639f2908c17d01324d9c943819100c202c43ad885f0ed64e249b18e1c9c634d9c745826b01621d5c43787a905263b3419392631d6d37de04c817d271a3adc8ff82db05ae06aa04ccdf7034a02647334e15a4220a4a3b7cea30bb23a6204cd2750186385432c85c91bee06947188099032201849998e3b1cb63b2c04180d1254248ec107876ea5431bd420784131d8646ac75f52759c2a37dc0d2927504da1dbe74a876f1d9949d66fb81a51ccd38566fb81a51c2a49ae76782751ccd38566fb81a51d9e37dc0d28e311c2a3b2a924d26b1dc138569248df7034a385493a92a11cce4acc956820f041a393a959c1a51cb54ab620b819100c2020c058875710de1ea40d2923b017639fc74a8229045e18f414752a19bee06940be8e1ea4eb37dc0d2817d24ea387a70ac417249205f40c880c30176018437a92a1261e385c70a92871c324c44058860d23560f843ad92e11c460cfc42f87d5070138560be819100c24dbc9b28dcd1c2a020401b820d24fd)))) (q (q (ReplayFast.packedGroup 6 0x66c041806101621d6c42f87d5271e1eb47778e2ca72f3b149328eae9dc702e41534dd79bbe026477180d101a603546eb9395a58a390a771ce5702ce47fc13986f51bbe46ac9c1819b01060184058875b10be4e3c9ca8ee292b7256c73253958faa3bba9c9c41907b93b8e8ff8ebf1cd23b8c74c538f82ce4e0c041819b1cae47fc139806101621d6c42f87d51bbe1bd48d580991dde4e3675f832127170cc4755537b81324ad673392b506414b3e1668324a58b023c37a841901ce4dec1f04eef80c2023c37a854506fe0cfc1ef4e578132395c9b38e7f064a0c8416682e3064e39366fd8e4d1c69395e7778e571bbd4ad61988e649caf1bd40478e56a47f18ec31e8b0a9ddf1bd46ef91ab02ce4e0c0cd808300c23a3472f8e7f04ea05b49628ed18ed6026419282cd24f237ec9808e7c9baf375c95a8e9c82db023c04c80c701a6032406a816d045a008c06284191d3a4dbc6f04e57845a00c41ef4ddf82ce13dc7728ddf1d0609cc9c1819b0106018472b80b101a2390272bc16709ee3b946ef8e8304e6066c04c80610eb6217c3b5878f1d860c9419082cd1d9e3b447354ddf82ce13dc77293830336020c72b80d301923a6c9b78dde9dc7083c3944e5780c2023472b4ecf80c248641078ead06623a6a72bd269045a39ac0e282751cae02c4106803b247d059e37a8ecf02cd378e21292ee82cf059c20f8ee30caa19a477741679dc63b9c0b38de31d124b3c9c0c1931c894b3e32c85c91dc63b8404c8ecb064a4b3c9c09389880a01841a38380a7033b642ec8eeea53f01841c04de38caa3b8c94f80990e0602349348229045a39c401181c5018a396414d820d04d2025453441679dc63b8477380bd017210a476c83471d96059c7448de326db4db4946537da4321e2c39b937390de17243d4937d0ca1378e04c83211dc63b8406a929f010601846f1826b1d424c161988eb29bc71014058875910e21e6c6f152cf859a3b8420280d5010601843ea87d710be211c3ad876d016209c47388ed185c64d8c707416781320c941668ee701aa020c0309269045a39c40dc81c51cb2083401d80770e8a21bc393801502ce4c126f1c3d107c60fa41128ed11bc64a5e11792ce9baf034c0648dd6a46f083c91d4ee389ee48dc20f86550cd24bbc77152378dea4e0497693810cb2195494f937309ee066c04c87050e023b0c94b8edf0642383c0789237270a1644720857512f948de04c8325059a1c0438186871d36176c1358e6b037e48da9c2d1b50662481a9c0d29f09ee1c1434f87010d5210a42128ed3252e12ec70784970a721644645537389ee066c04186f526e6195497680991d863b7c741832101aa10240469269045239ac14c8e9b041e49829b9c08302ca1c1405e8403084a3b0c76f8e8301aa49a41168e6b038a395c10692611d364dbc0c58a68a4eb023411680230e060234114822d018a071493a529f82d64a7c9b98e0d01323b2c1928321059a0c9c9a88e44a6fb196c149537b804a03129b9c6f51d9e13dc94f816b0132383c761832506420b3419393511c814a7e94f93719d964db69808eb2a60b3b9c041840526da3a241389304a6db3b9c202808324c23a849b783e91bc54d369768ec2a5f7107c353869f23f60c9432c82e30bd54a7e27b86f51d9e4a5e76193011d5949d60708268a4bf023411680310dea10941f0520b883e1a9c34f808d24d2195432c86690bd53b3e047842507b927a632a93791d3219bc76a45df8d521a7c1be84bb0dea3b2c7008ecf1d8a376c24b92b5253e34f2147cde3256a3b9a0bececb1d8a376c27b920a82db3a246ea8e8509ee4ad4741409982da034c06880991c6e05f49328e3882fb39440b6c09902fa030c37a89e902da388c8d5937925f505b693a828f0352030c37a816d0bbe23668d593208bbf4bbc709416d8bbe49d4061809913d20a3c0d48deb02da05f49b392870322018437a80b10eae1d6443788710e8a1f747678ebf23563b0c9b692e08bbf49d4061809913d20a3c0d48deb034e4d9c92f85de851f02649b388d924ea030c4f48deb1d7609cc14791c3a4ca39f246cd27501320a3c4f488d902da05f49b392870322018405891c324ca3aec9a692970dea46ac0be809926ce4a1c0c8806101621d6443887dd0eae21bc3a2816d26e24b84756537180c24db60048074a69b27a4755529781324a269b38e7ca3871d6443887dd0eea4a1c0c886f502de004473f8ebf1d9e46ac9708ec28ec31d840584e0f9c1a13dc703416d93d2026406186f51c1e06a46f5816d238646ac9bc9320a38706a44f48ebe9bd738c41398ebf26f23b3a0b6ce0f034e06a44f4817d01324d9c94381910186018437a80b10eb221c43ba879b1d7e46ac9bc91c31bd605b400780f1044e4a247084deb9c1e1d6c42f876b0eae21bc3bf81a90a6a064437a816b1bd5470e0d491c2a4bf1cc42088e8c8bbf05f404c9367250e064403080b10eb6217c3b589e9017e3a046fd9363059a08242ef8e8a9c1f27a4147817d01324d9c943819100c2383c46c929703564d3475d827301621d5c3ad886f10be1dfc3b5936d1c1a497c722536d81324d9c4f48e0f02fa4a5c0d5934d1d7609cc14788d9250e064437a84f726da46ac720923d1c0d4db64f4817d01324d9c94381911c7a48f4701534d851e02640be81ab24ca27a406193791d55) (q (ReplayFast.packedGroup 6 0x1a7c3548e851cfe3bc62c3832505c612da777c6550cde4e5a724c16b02ce1bd404c85690aca10bc382870109a616523c8c4070caa196432d87538b921d4a112c37d02d6059c041809900c2395c8ff8415044a1e441eb87d510be1d6c05881931c924e547204e4986fa05ac72b91ff082a020c04c82250f2201840b383d70faa217c3ad80b102d2064c0b28705079a39249cd809107a2062c55b43d7882a0df437a80990ad2122403083d7067e0d1c6ce92e50709367637a8b93811e0f823c8c27304ea49ac1908e5f1cda0cc404680e70dc3481c06243d7882a1bd404c8569091201841bf422586fa05ac72b91ff082a1bd40b380990ad212240418061044a0f5c37085cd172609cc05881931c651b86030816b02ce1bd404c8569091215942b5837d1cae47fc11283d7082a1a7c35385ef01061b843c84b9386fa1bd497285cd011e0f8472f803104591e4620a92cb0ea70e148c8843687af10541be86f50eb6217c3ea837f070a0cfc1eb92e4844b0df40b58e5723fe105434f86a70bde1bd40b380990aca15ac2b48489010601841a3837f0fa21f54437885f0fda1d6c21b82250dc305a4058827526f5089632d863d238505ae0b386a70d3e1c04381841d084e10ac8ff816b1d7e3bbc1128e990d061eb432f8e690bde083c2e5cb950c862e62112c09902ce109c9c6816b82ce10ac8ff8427083a1a9c34f87010e0605ac76282251d3a1a0c3d68e6d0bde17341078b930c762e52112c09902ce10740b58ec506420cc4757416b82ce10ac8ff8423083a100c29a808300c21c04381875304e605ac34182250f5a3b0c6d38e9509ea183432f8cbb02d20c1c058875b10be1f549c483e70b964b72112c16708561074380870302d61a0c8ff875304e6108c21384030106059403086a70d3e17bc113860d044a02c40b491c30c7a32ea113c09900c23a6c73592e5041e3672112c75b10be1f543ab886f0fda018437a834727120dfc2e684891cc2157c32f8ef082d7059c211928502d63b0c9328eac82d705ac9428167085647fc3a98273084e107420180b9018214d404180610e021c0c1a3860d044a32d42e5863d197619f42ff8603195e081465e86b7037247ac11392df11021e74437888310be1fb443087d5086e1b84261837e844b1a9c34f85c90bca4e242fc87d3054621c4117879b044905ae9428167084602640b587911d860c9419082cd05c60c9c72093511c0d1e46201808302ce10ac8ff875304e601840b480b10eb6217c3ea875710de1fb437a83470f214a160b387530846026494292b51d860c841988eaca56b059c215869f084e1a9c2f791ff0132183465a85cd25694a160b3842b23fe1d4c13984230806020c04c806102d202c43ad885f0faa1e3c9bd81bf0b9a4e240ff92cf1d851d4e0b3842b0ea64a149b387ad1cfd4a160b3842b083a1c0438187530d0647fc2118427080602f40b286a70d3e17bc6e98229045e1e240b491c30b9a4c1473051c3a59632da3c4cde7010601843c48e9b1cd6083c32f92129bcf09bc13a8e609ba701840388e7b1cbe083c2e692848ea71d4c9b391c31cfd1d4e0b3842b23fe108c2138403017a020c04c80610d4e1a7c2f78dd3273a0fa43a9936f1cbe09d46f3930b0e751d4e3a981931b9d4e7674192e51d8608a49658321053232da6e9c09902d24e741f4875326de39fc19083311cf91d4e0b3842b23fe100c6ea87531ba54e760b3842b23fe108c2018e831cd61d4e13a87529ddf10742138ed49c930df4353869f1cae17bc7208e491c661834777539b9c6a4dbc6e74e578d4e1a7c72b53998e021c0c217840b2412397672e8654a71f4bfc0db536da6f219642ed8edaa62b4de432a866b1db54af696a8e08a51701842e4923b041e1dba91bc6550cde19ac7744ef18ad610da72ec6590bb61a1a41ec83d10ee22143884e578caa196433585ea87bb023c1ee4e55811e1bd41eec42307b91e469c4837f0912157c2b5863d086d1e26041806101621e4473081dd811a1d5c4378789045208b411781b9038a392c01d821103b91e461a3808d00c202c43ad885f0faa026437a85cd27120e1c2448569083a08b474e81b9246d1d4e046808300c202c40b3809926ca4dbc114822d045e008c0dc87530f22377638286f50e02109c2b48565018a128407385948f231d5c4378751010639546ee803b01251d4e041806101621d5c43787510ea600ec3c88dd180c21734106923a8ea71d5c437875101061d4c6e84de78132018437a83470b9a0e1c9c484891d0a0a3e20e856882fb02340308077006e00ec6f392bd1cb905b638087030caa19642ec92750d0d059e37a816702fa395c8d58ed902da0a3c765936d1cb33bc472c8273082a020c03081bf1bbe1734945923a851f032406a828ea60b1c04381842f0cbe1a0c3218cba82db059c0be8ef10dea395c8d58ed9082a3a240b68dd71d9505b60b68e56a517083c7504e5782fa395c0688e449ddf173465a4e5782ce05f47788ee108223b2c6eb8e890c1a395c72cce7125161eb272bc16702fa3bc46eb8e89010605946ef8ea1041e1ca498a8b469bbf026498283209baf020c04c8061011a49a4738822d064a09d40dc81c5059a396410681f70f26206c3af9381016105f60b380991bbe375c72b80d1019203540be93950f59395e72b81671bbe375c8ff82732706) (ReplayFast.packedGroup 6 0x325c6b1821d1cfd283e2c3806d00c21d5c3ad886f10be1fb43b586e10b921944104865b059a0b6c9c38a0ba6c63832370c75b10be1f549c48ec28b0f0264355869f0b0e0c84192833105da282c2018a0f1aca395c95586e09acb3aec9c1841508224b549628e1325563b82507c403085e101c94891a49417161c04c83210662481c0b386f5141635945078e6d01ce4b1490280c51cd63aec0468a150c1a397a507c58702ce282c6b28ddf1d7602641908331240e1bd45078eab1d5e46ac0738ead018a023450a8e338c1a39f26efc09906420cc46ecd2051d5d283e6b28a0b0b0e02641908331240e059c37a86a70d3e0df472b8ebb0bde17347578a0f01ce03126b2ca0b0b0e026419081670e0a1bd4380842f252216446ec8e331ce215d46b18a09270a19546b2863b1d7537666ec809906420cc40b386f50d3e1c046ef91ff0caa19ac9c286ed1436391e35a916e9bbf38e404c8321064e391c6ef4dd79bae3a2271cc09906420cc471c4e478106018413a92469417161c04c83210662282c0c98e389417282c2c38ebb01320c841988e471cc94a16719842f0e0a1bd438085911ce215d46b186431ac1391e04c858706420cc4193808300c209d4058875710de38e43bf81b0941702642c383210662107c757858708563764214809906420cc45058eaa9bb3066c9c04a0b8b0e026419083311cca10ac2c3809906420cc47598587084a026419083310106282c1388ead01320c8419883e91cfa4dbc6ec4a0b81320c94166806101621d5c3ad886f10be1fb43ea878f14164a7c00981fe941718dc2e486511c8e196c9c345878b0e3b14073816701321bd4942920523fe282c75f806f23564ac676180c50ef71bd4046877b1429282e8ff8e670dea1a9c34f837d0b9a17bc5058a0f01894a162c38ec51cce059c37a86a70d3e106c20f8ebf0bde47fc2e68d710c7635cc778c6791d993bbe37a840325da384a370c4030dea395c32a91ab0cde3b9c2078ede8b0f161c3708403080e102c2028eef24111b86733858702ce020c04c80610dea4a142b485651dde12242b5926b23fe3bc437a86a70d3e0df437085cd0bde1f446b8886f0c764b7a942c1670106109c21584231d7e47fc76185cd068e4e2472487d31d3b21c43ee4729811a0312370c0610dc1161e0b3808300c21bd42c38e9d234a3b2c75f819b23563b0c924926b23fe02c43ac88710fba1ca4724524987ae19528d2c6f5081210149244ee580c202c43ab886f0e8a01dc003923a85370a6c0624e9d8b0e059c04180610dea100c7658ebf033646ac2148ec324d647fc058875910e21dd43ee91a51c934b8446cce7f07d24dbc6ed47298dea46ac76183431d7a0e74766458782ce020c03086f50d4e1a7c1be84070b0e395c93585ef1d96399c8ff819b0b9a02c46b887570eb618ec437885f0fda1f5421b853d0dc30df41bf8385067e0d1c6ce92e51dc9161e203837d02ce020c03086f50d4e1a7c7658e670336161c8ff926b0bde17340588d710eae1d6c31d886f10be1fb43ea84370a7a0e122c3c407010601842128ec3044a4e242e4865107af19ac76642258faa217c3ad80b107d209c40b5cddb26de39fa004c0610011059e04c816702d6031c06880d30192035471d8e371b9e0c840448e4306621074370416b81321c04394816b26a20c8419282d7067905ae3948e49044a1bd40b3809902d615942b4807111b2499419282e307ae161c0b043d78e0a1c041eb8ed491b309dc0b582250e5239244f492ef26424a12394ce49044a1bd40b3809902d615942b485352626236496787290b0e3a7495592b101324c2274ec69f0d5212dc9808eaa8e53020c04c86f51cda3a7476a92bd041e46ac0cc8edf08221ca49308e84a59f236437a8167013205ac2b486ab0d3e0c84192833123dd23669898637044a1bd475f88d9259d4c4e37a8167013205ac2b2856923fe4c4c9a8937b81320c84380930906794d460b3816b0dea02642b48565044a15ac2448ebf1c764aac0c98e0101e24d2c9278768a6271c143808e57094219543378594a61716542508e811c0609cc98952859bd64a12982c42f01321c0438193790caa196475f85db06424e2c34352fb90de4b7e3f684368b9710bc38087030d061a9c34f8e691d3217bc107865f0b954b3e9359284a5231bd42b285690e0a1aac34f870106420c942ca833109460bb2942c22502ce1bd404c816b0ad2122404180611de33afc9558e0101e206643b7c0b1252204ca0fec09900c21c043818321064a195432c8327059a196c34385c90bb21dbc734820f03f93bbe21786f5013215942b487050e02395c1ebc4a10b2908960b386f5013205ac2b484890106018411283d71dde47fc3d684151d2a38ec137819301621d5c3ad886f10be1d143ea800980ea00241bf4eef86fa1bd40b380990aca15a434f87010e061aa432a86590bb61a1c2c384b725f63b321ebc22506fa05ac0b3808300c21a9c34f8eef23fe17bc20a83d71bce1f5442f875b0162064c0b48e371c6617341078b449ddf0df40b586a70d3e195432c85f90bd508961be86f502ce02640b585650ad2020c030869f0d5208949778e491dde47fc709919104e64b2c05892851d863bc476f52cb82ca064c9748e3b256b0b8c1925285868e122403091c38eb6217c3ea837ea3234d9c37a85650ad2))) (q (ReplayFast.packedGroup 6 0x1d5c43787ed02ce0d1c9c483d306fe172424486510522196c10d84370ad63922323c0611d360d1c1bf8e91092e4c046fe42958132161c1908327084a02f416d808300c2191c11682290372071411789e90e4e09b47358e4b0076084403b87450e9221bc42f87d10f564e2414a85c9264d1c9e16d808300c2398474d8e4f068e00ec10680770e8a21bc3e8872706fe005424b848b01de37f474f814b1bd927a605e809906420c9c3238229045e109403080b10eb6217c3ea878f0e1e0a4490a85c9041e4e24735470f81320c9416680bd1cc2393c10692a48c8f018473d8e5f04da083c0588ee526e61d5a2c3c0bd05b6020c03085871cfe08b40e28e671d2a394c136820f007649fa2c3c425017202f416d808300c24cac05886e10b92194432d8e671d863a541f483e3041e484c6ed92971d790b6e0b380990dea09dc2c3806d05b6100c1f38a0b13d247fc208870f01ce03143238a1494170f9c201837d081a1c3c96292051c251c3e9778ede87cf100c203840b080a48249bc8e1485b7161c04c92cb05b6161c9b3806d04ee059c04181650132018438286f507ce37741908325064e0b34171870f13d23aec726827301621d6c42f876b1bd6039c0628089031622e2387c08300c21c3c505827301621d6c42f876b1bd6106c7014deb80c24d8c7044ddd87ce0b6c2c3806d04ee059c04c8dd913d23b148ff80e7258a4ac26eccec508363afa505c6491dd6106c76e470f9d0a106c7404649883e10a476a43e785b6161c9b381670106026437a837d07ce0c9493282cd05c61c3c6ec8ebb1bba03c4324916f0ad24644244827325f11c3e1f3858701320c9417182cd05b64d9c0b3808300c21c3c75d8ddd0c9245bc20e84231d0a3b7c1398a0a8c930df434f86a90a6a12ec3244ddd87ce161c04c832505c60b6c9b38167010601847048dfb258a09cc7038a0b81624a2474e87588c93020c37a80f1092e34f432492f88e1f0df404187050dea1a7c38086a90856107c3bd859109763a147048e4901e2125c69e821d25f10f9e16d858726ce059c041809900c20f9c91b870e8ef710ac20f8ee687cf0b6c2c3936702ce020c04c806107ce1c3e9bf80b10eb221c43ee8e7f1d8a47fc96292891d850f9e20f8ec485b7161c04c92cb05b610bc2c393670106026438286f50e020f9c19282cd05c61c3c3bd93051d76282c2b4856509124c2a505c08300c23a24505827325351dee38783e70b0e026419282e3059a0c8493282db085e4d9c0b387050dea1c0429a8dff0b2247fc9bc86551c7a4e142ba8a088e1f0f9c2c38099064a0b8c16d86f50d3e1aa41be92070e1e1dec72c85690aca134c25b477ba4ca3904759470f87ce481c1be858701320c9417182cd0642499416d842f26ce059c38286f50d3e1c0435485351bfe164425d91ff1c9219549c28299142a086c48f43e785b6161c036816701321bd438783e726da47fc7658ebf235637743bd8ec287cf020c03082db0b0e1c3c6f580b10eb221c43ee936702ce1bd47558da71cfe47fc75f91ab07ce3b0a755c2db262a161a387c2db0b0e4d9c0b3808300c21c3c755937f01621d6443887dd1cfe47fc94493229d573b2c720c09900c21bd42b48565091215ac3c8470f85b6161c9b3806d02ce020c03086f50e1e4dfc058875910e21f7473f91ff25123b0c04792b28e1f0b6c2c3936702ce020c03086550cb638ec29a8d65231d0b6e2c3936701320b6c192926525960b34171870f1a6e37fc75d4e03a6c6380a505c061141537fe04180611cfa09cc058875b10be1dac9b18dfe9a6f10a4755470f85b6161c04c832505c60b341908327259649949b381670106018437a8d371d761c3c8b78423240e09cc05887570eb21d6c437887110be1dfc3ee87d50ed6491c244855f0ad64a240db8e40a5130d1c970524786fe00441a381371c0d481e2c39265251145be72c8e888e1f0df40b3808300c21a7c35485350e1e12ec13980b10eb6217c3ea92951d5f1bd47574d3785b6161c932842b1d661aa416d858701320c94171869f06fa10ac25d842f0e021c142c892cb26ce059c04180610dea1c3c69b80b11c920874770cd630a7a34f2724c6f5192e14f46444d37884a0b6c2c38099064a0b8c96580610eb6217c3b58d371c0e03c424b81329a6f1d6c42f87d505b6161c04c832505c60c8405c80bd00da01841a3938906fe172424b83e90ca24ca46e58a0f85320272387c6a90d3e0df425d842f0e021c142c886f51c6a37ec2ba84971a6d0b6e16d870f1bbe109c75f470f85b6161c9b38a0f26fe059c04180610dea02c43ac88710fba369c73f8ebf23fe46ac2138ec31d960f9e3068e49193a0d341a78309060e1c3c1f283e723010b6e507858702ce020c04c80611dc206646ef91ff1c02108c76183471c921f7c42f87d505b53b862c39367141e4dfc0b3808300c202c4770875910e21f7476591ff08463b0c1a38e489dc3283c2c381670106026403080b10eb6217c3ea91ff1dc20b6e16d8ea89dc314d41be86f50d3e1aa425d8e01092e3abe69e864307090b6e03682db0406082401685c9028a12241c24a0f885610a46ef8a0f1d7d377e0cd8eca9acb10bc38287010aea16446b24a0f9d5210942158a0f1c750f5e1eb82a6941f10bc2c3936702ce020c03087050e02164450780b11aca15d47654d658dea) (q (ReplayFast.packedGroup 6 0x9ac14985cb23f639d22e5c2cd010639b417182271c1219243bd80f10332192a149c173052a09ac04c816d064a0b341908327001e020c030820f24321e4c3c5881b10de1d7c3d480b10526066c32d877b0ca90a5604c816d02e6003c16d828d083e47ec93a8e8a851b026419282cd06420c9c0308e85011a49a4912822d1cda08bc0dc820f04da0a320b6c2db02ce020c03086f50c1605b49b3926301621d6443887750fba0a542e5870f23fe3afc8d592351d851c3e2e58295001e182c041806105b605b49b3926301621d6443887dd02ce1bd476291ff25123b0c370c08f2725172e718816c852b003c0b68ec5083e19642ed8ecc82db0a54007860b010601840b6926b01621d5c437874502e63b1475f8e67041e01de1cc8ebd007a01da14ac60b010601840b6926b01621d6c42f878f02e60a5473391ff041e173495b42958d3e05b4353837d0bde49ac305817302ce020c03086f51cce39fc8ff820f011a17346b8923b037218ec115822f242505b6007860b05b6020c14a864902da4cac0fe8e67037e4a2c2e5416d801e182c14a864905b6026475f816d1cfd182e0c98e3a852b0a540fe82db265605cc04180610162399c3ad885f0f1e107c030820f256e17242e5c64f069319a4766429586fa07f49058e7e83fb003c762417385b605f49168e90801f0b6c37a842f001e100c057840708161014904939903fa05cc110d1ab1d8505ce2038405234a3954769400f885e0b6c0b386f50e021c0c0b9868304421eb475d800f0cbe2e040fbc20f12b5003e00782db02e608843d68ebb0b96191c04181650132018473081f70162066c94192ab1d4107de04c80610eb21d6c438885f0fba1e3c14a8e7b011a08b41928e4f03720b3410681f6852b1bd48d58e9b02ce020c97083431d2e0e747514221885e0b6c380870302e61a0c007816702fa1c3c370817d085e0b6c380870302e61a0c007816701321bd414a82210332182c6ef422182e649ac0be842f05b61c043818683001e059c041806123fe399c110865f0692083c04685c9242648ec117931a8dc305f421782db0e021c0c0b98683001e059c370870fa6ce088637a91ff1d7e39fc32f91ab04411b860be842f05b61c0438181730d06003c0b38295084e377c37a8167001e05cc21782db0e021c0c341817d052a46ac93580bd010601848ff8e671d86197c1078d772426183411782291cfd0a56353869f1dba17bc1a44173801e10bc16d809902e60c9414a822705ae34da14ac2db052a026437081fd24f609b40b68e688dc3026419282cd0106018421584291cd23b64107826d03364984058928f1d010a5604c8e99085205b49bc81fd0e4e39ea0b9c00f085e0b6c14a8173044d0a5600780990dea05cc14a81991bbe3afc305d2a31c010a56007817d02e60b6c04180991d7e399c0b6826d1cfe06fc945865882e710a475f400f885e0b6c0b386f50d4e1a7c380870306fa0a54341800f0f5a3aec2f783490e9239842e6863b1ae1003e21782db0e021c0c14a868302e6059c04c80610dea3a540078ddf23fe15a42b2865f069212242b58752801f0a54305936726fe059c16d842f0e021c0c341800f1d29182e21782db0e021c0c14a868306fa059c353869f0bde47fc74a83498cbe1d2214ac173085e0b6c148c7010e06195432c85f90d0d089e38087031cb905f616d8e9482e710bc16d81670dea1c04381817d26ce089c3d686831d2a05cc6ef91ff1cfe108c32f82219d8618346bb417382ce0b6c0be9367044e1eb421787010e061a0c74a937f001f020c03086f501621d5c3ac875b10de21c442f87450fda1dd43cd87d51cfe003c184830723fe369c32f8d77086e182c30386430a464a7c1c286c706924602007c1670106018437a8173193e0014007807705020882113c17d013210ac1138ddf256a4a32113c425085605f49b3837d05b6059c04c80610dea1a7c354822706420c9419382cd05ae0b8c25d8295052209ac3708d3d043a3222148c2db01060184058875b10be1f543b592470dc23acc14893108dc33a8424b8dfc852b0df47448e831bf60d1c93c84970ee21f6c1bf4227884a10ac16d808300c2089c99580b10eae1b8443785c90fda194432d84371d961d6c42f87d500c23b0c1a3853d06fd089e718817d86fa10bc16d816702ca1bd4353869f0e021c0c14a86830bde191c0be819b23fe1d2432f8e951cc23a8438785cd084635c430682268e931bd46bb86431ae51c3e0308e611c9e1c3c2e6820d0e6d05f616d82950c8e020c04c8061016205f43ad885f0f1e1d241928ebb059a4c1c4ad474985b60a543238e951cce020c1078ee50b9a47fa323d26b1bce3aea0bec2db017a059421782950e9208a4116822f00620df4041806101621d5c43787450c8e1eac21687891cf2083c0be47ab8dea0f7a3a4c37d0d3e1a9c2f787010e061a0c6e98e8c8c8f39847278ea50376374214ac2db0132018421582950156066c6ef8e711d420c84192820f064e0b342c3937d1d11161e05e822d045206e4117828c852b10ac16d8083013201842c38325059a0a547388ea1041e09b4058928f13d10a5616d8295042e191c93d872784e23982323c2950132161c19282cd06420c9c21282db01060184058875b10be1f543c7864705223b3c735429181060184058875b10be1f543ac88710fba) (ReplayFast.packedGroup 6 0x3b1416d8ebf1aca15d403380b10eba211c40c854f092e122c700814f1d8d0f5e03686a70d3e0be41de83a50bca0822148c42926f108a60c4809a8133387c04c8ec3010638ec0c9829126423b340078dbb077a3a5471d80d71cce019413691ff0e020cec38186831d8a197c1eb808d045208b411781c50932484a1ebc0d700ca09b4058875910e21e6c73f81bf0c1a088c9ad8b9885233aa4733800f1b76182c148842b0dea1a7c35483d7074a0eec2b2855f034e12da148c42b0521182e3058649801e36ec323c3bd1d99182e71d819301063a5406b806504da3b2c20780b10eba211c40c84f70c6e1c0419d8da70e0a1bd476285910b9615d466f8c970a9e0ca4363871311022214441887710e61ee4305915905ea3112305c60907ca1bfa2c3c4270bdd0f5e353869f074a0ef421f83d6892b1d740584439880a4bda1ebc5eb0c9d026604c8e1e82d3003c6d683eb07d238841d88e268133003c04c81691b750e1e02492b882d713ac2ca41679d0a0fa46ea4099810602640c880c32576395c709926b1d86399c8ff8ebf1cb60d1c2e681671c0203c41c3860d1cfe05ac9b28e530082005439588710eb21f4c05892af01964a4a1c3c69f1cce030c72b91ff1d7e17340078dbb0d4e17bc3828b0b1d5208960a8818882cf399c0618e5723fe3afc2e6869f0d4e17bc38286f5025637dc27b81670c1a39fc9b7818b15e1026670f800f1b7602640b4c3ab1d99026604c821702d64d9472980411cce019411293211d86020c935808d045a06e475f834702d238040788199002a1cac43887590162032c71d4169801e36ec04c821702d63b0c046822d004605a414a83e91d890a56073841d0189089604c81dd042e3b0c46c8ec482d300b401186ab0d3e1aa40a682e907ae051204cc6a70d3e026411284950332377c7618e671cfe47fc70092ab0c1a17bc75f81670b9a05a465a42259c3e06646ef8e0125560a5204cc00f0e0a1bd43808225092a39fc04c8dbb1d8647fc306838707c215942b484a1074a16521f0c00f1b760df4716860a870f109c1f040999cfe089424a869f0132003c3548dbb1d8647fc306816709ee3b2c7548157096e10e2112ce1f0132089421486590bb23b32112c1dd0d561a7c17892870dea1aa495d8e57052a100c25d8ec31cce3afc7658e011d8a0d1c24b84f7186e2db40fa838705b6089204cce7f013212542c392ab06fa0a4c7618e2d23fe1834305c3a50b973b2c71d87050dea1c042c88ec50aea358a2c3c69f0d4e17bc14987051d86399c75f91ff0b9a18349638b0a892b4bcc9a443e187c20df420d8ec30e021c142c88ecb0dea13dc6ec8e3b23fe15d43068d6287c33b0c76584f702ce18348ff4293801e36ea04cc1dd00d6003c1f08dad1c4e038c04c829301890f8604c8e5725564dc4955837d1c5a0774380870525561644035800f0dea36ec7628e3b01c615d450480c487af053c25842db9d8a036471d42d7801e36bc06c8dc082fb39fc1388e66813302640be418189ee3aca0bec0b907ad02663808339001e05346dd400f82fa060404c832505ae4c6400742958856395a007c17d0302026419282d7001e38720fed361263a0cc4176418183024dec0be418182fa003c04c86ab0d3e0c84192833116b20bb20bec00f01321bd470f808b030200bc0be83df1d8505f600793331c3e1bd40458099030203ac010802d02fa07f49878087052a399c9b38e7f24c618348ff849105b601841f080b08923100c20693791d7d0f86030875b10be1dac9568130852b003c999829505b7065471d429582fa3a5400793331c3e1bd40458099030203dc6f781fd25521d1443787690eae09b404380eb00c202c40998403081e12242b48eca851b0a5470841fd81a2034c71b417d801e4c3c04c80610dea07f470f933323fe022c0c09317005e05f404282730c1a3b0c1f084030832108c1468ecb033a483a14ac60d1bf5088624a8491230107f600780990e0a1bd40ee828d1c3e022c9228181004203dc110800f2666387c98b80610806109421584291d863b2c75f834703f90a4e0458089011e37341f48e2484430884062428d81a20354721422181be063a0fec49700ea0dfc0fbd2530e89077620f920482fb003c04c86f51c3e39fc0b9c08b254e06020b6c061010e1cec9c4400f801e03440698e3702da003c0688e3882db394400741679cce47fc37a86a70d3e17bc75f85cd1ae101de275858a801f0b6c9bd800f00ee1bd40b34077801e100c03b93791bc63afc2068ec280ef07f40be800f015a100c04c80610dea05b49508e671d963afc1078569095a122470080f126961da4437874500ed05b600784030dea10349a64167a3fe10441108eee801f0b6c0b3817302da0a4c75d87ad0c8e003c0fb806100e21bd4353869f167e2dfc321821b0c1a18ec5be91a7235617ba007c2db02da0a4c3d686471d7605cc00781670106059404c80610dea1a9c34f828d03ba49d472f820f16fe190c5be85ef06fa1cc496492810e5a02c20eec00f02e605b414682db05261eb43238ebb0106018420e81dd0162066c6eb41dd813205b419282cd06420c9c0078173051a106c20e82db05261eb4323875b10be3b440ee8061041e161a149c16d02e6003c16d8099064a0a5413582930b9647ec30582d71d6d182e0b682db001e02641928173052a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0a2409b8112026a1a6c08b22c905ee045817a82f3022c0bc417f811605fa1a4c6f50a2d02c61e680b08613003c97342db8da246ea16cc00f1b890b5e0078dc28563003c6df4291801e36f2146c00f1b6d08a60078db4844b003c6d94221801e36ba10ec00f1b5507f60078dac83bb1e0c0d8418190a21e9a0bec4d90da61baa0b4c06f072d059e2b2856708be1452058c0990d561a7c058921703f902c604c80870e0a02c4192831f018606440d281a902fa4d949b79225031608bc14c86551d760604112821d013202c419280c3063e05f491282990caa021c0c881a503524d949b7822f0302089475d816702d1060600781dd1b55059e04c80b1064a06a425c816682fb02c4110818102fa026425c8325034a1bd4624830703522dfc1148ebb044a35c40fa8e6f250a0eec73642258d4e1a7c2f383ab0bdd05f61109349013202c40be418184424d2404c80b109721c1437a818b15e6026419281a90301088604c80b109720c1c11082250453012404c8325018602ec18f9203141e1952112ce331d75088604c80b10972387405887050132062c11084b9064a030c18f86f51cfa183475d865505322abc10d8a86844302640bec325035212e40c0416783023872058c1670d3e1aac058817d05d9087691f8b1082fb1aac0a382c482d318ec3a44167860e02c616680990e0a1bd41988321017606a40b3934901624dbc116818b003a4c345648ab715e62c4c18a84f709ea4cc41f792da81630b340b3809906620c8405b80bb0e0a02c40b4804902a208a20b4c09906620c8405b829f269206a413b87050dea1c0c354818b04ce0134986815702a24d1c24086b515b22b2455b8af30a3a0c5499883ef230d02c6166816701320cc419081a9016e0b649748221010e003c6d98dc51b6a103c13881bf001e0a9c14f822f04461e6c6e388710cf21d6416b80b082cf05f404c8331064206a416c92e90442021c382816726ca4dbc912818b045e07740a88de90ed6217c3bb821d02d2373210ec08701e20f440b741dd801e36b46d785631b6236a407880410196024c0b78751037321bc3b9416781320cc419081a9018602ec16c92e90e0a1c040dc828d02ce09c4306821d1c2e39c475d84f703ba196472b8591072639220b3c0991cbe09d475d81dd044a059a146c09906620c8416c92e9017606e40be81a9010e0a343068ebb03ba08941488e4307d2373a112c09906620c843828225070d0a4606192e904421c140c5849902a237a43b688470eba4ddc3a680b0851b1c1437a87011c3238d474484f702ae05442c78e87031215cc57641b9801e36cc6da82710c1a06e46e4417d81320cc419081a9018602dc16c92e9044209dc04386f51bf237cc6fa8da50c8a3834707840f053e08bc1468dfb02fa09c46728223193a0c543ce87a106120cac42f881b0f8e1e3c3f0887703fe0f4c42a86c5069a0d3c34e428d81320b641988321035237cc7078da504ee1c1437a936f0316372c5608aaf062a0fbc1f6918682fb021c6fd828d04e2077432c8e090b92036490e81fe8133026475440cd810203341208041012502660be809902ca003c158936724c64ccc6dd8ec31c763a54031819502a2021c06b8def01da055c763829103463b2c1eb82da852302640b293331c7605f474a80d71d86021c0078dbb032a018c9b3926301161c14922818f0522037476283b1074a0d2475e8ebf01620d0c24791c287af103c9c8434980da100c06242b182fa026490b8165001e4ccc6dd8ec31d2a055c15842db891a1dba158cec71c76399c136800f1b76065411082910c8e3b12148c0d7010e10e42bd924f0ead05f60be80991d863aa40078dbb00da4d9c73f8e3b02ca4ccc90b81571d8e0a440ee834923fe3b2c306933885230594999800f1b7601b407181511bde03b40ab8ec71c76065403193671cfe3b1416d84050af60f5c15882030c1a00b48ff91f90522030c0d18ebf1d96125c3c843d780c60b3417c8131054e1da432d92fa8693022c0d18294860f003c6dc417d81323b0c0078dbb01161c1437a817d26de08b4016817f031e0544754417d810e38ec0b29333032a485c11086ab0d3e0bc4158817d1cfe18348ff81dd1d8a0b6c20280b10eae21bc3bf8ea9032a003c6dd81571d8e089e2bd81b28443018c0328df88373021c032800f03ba370416b840501621d6c42f878f044207fc0dc81bf045a36d2110c00f0b9219443358dc68133387c3248ec301324d9c73f928707ae08848ff860d1d2a003c6dd87010e0a1c0c3418ec50cbe3aa41128b108443088420f83490ca908862488e3b03263a5406b936724c60a4475f806701621d7442388191cfe369c38087050dea3b14113842b0b223b2c27b85750b96325c2a786090c1e0f94183830904410f860e181ec87af026400785df1b760f8477883d687c33b0c04c85df001e36ec1f087010e06192c762867d076e0f8c75e43d781c61c0415383d70671192e071806d0e0a1bd434f87010d520a9c19c82f9029a055c10485950abe182e1c984b68bbf0f842159248893303640658de087c302649b39287001e1bd434f86a91bbe36ec7618e7f1c763b2c20784f7093247fc9bf860d1422172c1f0842f1d7e4a243ef87dd10be21c43ea87590162032c2ef814f1d8e12c42458eae89333b2c207800f1b7638ec9b381dd0522) (q (ReplayFast.packedGroup 6 0x380e30d8e031c1223645104e099c06186c1f88a55010e02040428a491b6e1cac70389d50d72145464483ff12520da431a8a369c0f13a46f34e03810e02143f1869d136736dc524498587e2295404180850e361c7451089b30c4e23643f192f5130a380618a830e9bff106407084469bfb1ae429285149bf31d6c41f4df78e321c326facdeb08f537ce6d983fe9bdf145439f86669bdb1abc2e24deb8e5e177a6f4c71b0e19379e294845909010fc61f88de590c64cea1f8c3f1146e487c52489e98c3e27a26f1c7f7105216cc34b84749b9f14946e1c36907fd36f604180870892116422b8a0d13e636ee2a285009b6f18746dd4b1196221c326d7c45909090fc699d8863243e2c449a983f10dfa36da588c087010a186c3188dbd149d0fc699d88630f6e0fc45108b110eb24cd46e186b5010e02046e7851307fe0d946d7870d0e4626cc18a89849bbb079c1644daf8106021c35486f5090a283443a89d487e34cec431921f0f6e1d646e18daf13aa37746e783f09bb317fc2df43f186ca14846ec808701020ff446c8a4f0bfe16fc2cb83f09bbf0bfc1654ddd9b864cec43187590f6e36bc4ea8521010e02046e783fe9b5f020c04385231b5e13f4506852906e612126edc6230a2e1a7430a4dd9810e021430d8631149e292446c8db31b75375e1b98dd388ae120a6e8c373090d373e3108a489b9b1c7c21f85949b97145439586169b93115c24042c785660b1a6e3c69d0f45371629289d49b8704644624db79b6e26126e0c53507a536fe99a86e29b7b29246ddc63b0c2936e638f870c9b6f020c042830e9b6b1c8c19c4db38d3a1f8a6d8c373235d13f629c84fc9b5f020c043844908b213fc5064821910620826d6c72f10d6454a6d5c7f908ed36a635e91531b4f218443bd16b0e290fc6043808507e221da6d2c86322a535c6390870c9acb10cc31383fc9a7b16a42d380329a6f1a7428b48758a3a21d264bd3450659322618b898496db049c164487f8c3621fa5acc28304912c4604180870a32149c2968a0d10ea275250ac73109fd284699e9152941f138c1ef4a0b838a08aa46cc087010223624f4c087010a21f24add335107d236621983fc91074cd48a94881883a1114062487f810e02143188a37149221f62cd861690f71c8c386487985560c4a43bc617149121d622684fe89eb173c39384f48fd306c43f4809290e7015404d4871870207dc039486f8a5e063a433c03d0702217e0fb807490bb3d0c1f9902e90b7067c07e8178869b14241a6459389d616362c987090b19216604987e90365215e22f85270aa20d3a42ac1ed056a0b123c9d2e325a61e4a429c1a90acd214642884090826449a428d13b080e44a2423c08903192106298870c86bb0d741ad86b29077012404e4839889a13e241bc0b7063920ce29b81b28eab00dc3aa480181be2002416c2b3058520ae2138168904b00dc03a482388121d3240ec06b034a031240dd1d7065519ae33582a29033012404d480180a62002409c0510135202615388078c66099a14ac1a90529200612d809c8ffb06a48cb47f386820dfa3f8c0f502891fae39f84f48fd34b8c3c047e58a4a18223f0c42b0cad1f7e2bd923300f11f0e09887c3021512e609991a109711f7633a86710e191f5612f870c8fa34bd428b47cf839207b23e6c573091a06cc9a781328f8749bc3b147c18e9a49323dcc47302191ece099937502dd1eae1a881688f530b3497c47a786820e0220dc41b02d11e9621f86868f4318942e5479ba33616da3cbc80b09f11e4e049800704451e4616887410a211e3e070809c8f1718243a4832c86af0d5c1aa86b28f13066c3a642ef8e321bca173c2e70d4a0bba3c2c19b24791dee032923a82db10340b64775897a4ce239bc0670e6d1dce08e918c8edb10249c342198a6a08623b5c0ef26d11d5604087548ac706549a5400f801e158a039c06100e501d603080748b6f1adc2db4223810a088a0b7c08302dd0e0e03383828703019c1c040938102024a1bfc06706fd0e16033838482e3020c0b841fb80ca07ea0ffc06503fd07e603281f8826f018c09b413380c604ca09ac063026904c6031813088f71ae423d44798d7211e223bc6b908ed1b8e35a86e28dcf1ad437344758d7211d22dcc6b70b7116ce35b85b28b6b1adc2da476990ce215a3b3c867106d1d7e43388008ebb219c3d9475b90ce20aa2e5c8770b951d6643b87e48eaf21dc3d2449990be12623a9c85f100d1d4642f87668e9b21bc6f247498f9e1f3239dc7cf0f811ce63e787968e6720944114731904a204a397c8250ff91cb641287ea8e572144420472790a220e2387c8510fd11bfe428882c899f220c267469d910620ea327c883106511563e184548c971f0c40e46498f861fc2323c8471031191642388088c1f211c3c2449190e21242304c87f0dfd177e43e86fe8b9721d437f451790e61bfa28ac87b0dfd144e43c86fe8a23217434e450f90b61a7227ac8590d39133e429869c88ab1fcc22a40158e72005225cc73300291266397801489231cac00a443981e20fbe031925c87db14c48e843e58a62133a1efc71923710276044809c840701b410143db811e0f6a1ebc08f07bd081e0368206840b01b4102420980da0822116c08d045908ae046822a87a71bd428843978dea144a1c3c6f50a290d3e37a850e828b) (ReplayFast.packedGroup 6 0xc9419c51a5a2d61c4a8b7c8b505561ad4292916e8a1f143c8cbc72f08e946462928a10a31b18c4386516f9d3e23228abc3d122ad459631188c8a2530aac74f4ee784364292492c5cb10c61b9a48cc90d1dce246248fc4db0969246648c889b0d8639f449284c50a42454c43187f7123d3b9e044808b1dce14c444d4ee79dce226a74bce970c11247e044808b0316061c29581091d8a247a88bc621125d3a96044808d0c6a3a92846c4df08fd40be044808d05323af27a1c70b04c93bc6044808b1ddf14c4773c12703193b9636186e29dbf1b5c305498b8c46262a76cc52d09963722740c0bd0176023c0458e810ace0e5a769c6b526813b462cd85b49d9f02ec047832501313b2e1e884f89d8b113423b4e79811e022c2948e789d870f4430b4e7988b20e1a45dc8bb1cf639e401380bb028a3b0c73588d69d870c1446b48bb9cf239ec01380bb028a0c7445d830311ad174e2e986b29177235c05e80bb09ba39d4384871b0e323a042b28655117222ec46788c90a7218ec88b4ebf8a2a1cfc3304ebd8c660992188c62304360c443098eb38e561ef2757c5150dfe16ca755c26501660a9a752c1e704cd34de69b86129cf339ec73c812b11423a8e36182ab05a63a443714ea1a5b21c4a74fc3171cc13a7628a873f0cc93a6e35782c8947728ec312861f14b528ee51d861d14813a563618e949d3346dc4434e978e7649b274ac2d322a63a463a0886c9d1b1cbc43591609d17188c4ae4e878a7213ea740c08f011639fe22f83869cfb0224045852f03150526044808b0292061a73dc089011604640c34e79914e046445380890116061a73ac6d30ddd1da63b488869ce302cc1514e6f8e7e14526d5cdab0a2537ae6f584749cdb1ad45084e6b8da6137438e86ee9cd3072c1024e6780aa0272730c6230436145c97a830a83a707440e986b286ab0d5422b85f506f5397e078876e9cbb04741654e5b81be094404e4e598d8a1c4a72bc6251c0d237646e88609cab166c8bf4e538b7239468be86e29c6f01ac71b4e4f8a5e132c22b91ca9c9b166c2db4e4b8d6a458418c933c9c930c6414191869c83198c71dc73f10d1217e42f837e9c73203427d4e3780de12ca3dcc0450f7138d6295818c9c6711cc2634e31820647da3b7c0630edd38b602d80329c4f16ac710c6d90d65387e0cf80fd028938760d0831c9c2b1cc444588110e5618ec30886910e21369e6d391609c2713ac2c747eb8d4a1fac8e94aa395460cf2708c4bf21c1383e8b58710946f0c1438e86d506720c940d481a5146e2c4627691a8946f0c143748a3695470a542ca47eb8fd61b5436986d10d761a941818a4902420b0c0eb8b111c1e0c5418b8abd152e2afc54082ab0896079c5518ac49c1f0c7c1818aa9152a0c6453f81df14d2081c704c1f520c5381e2cc85b49b8b112c25f84769b87209c60ad16b26492c4638e86a506060b0c0eb812114921fac08486d50da61b4437e86fb0d760ce419e8325018606a40d28b11182a0c5c6e18dc515a62a7c544844b0556079c5518af89b8b0c5c6448a99150614f414c8a6d24022b6c32b81f50c7a42326e1c1d715362a140f3829914de2b8c57481f50b3218f42da85cf1b7b193c4134c898dfa2c3260acaad15562c345584b1189da28dc8d44b0d88962c42551c6fb0dee28862cc92268fd71b5436986d10d761a945108315062e0c0c524812105862a8c5468ac715ca2b5c155871d08961faa585c73311151fae0f38b030df61bdc19e827705322c34585863b0b361fac3314b11897e4c9423b87f9110d29562768a4f8a5e163a510c6d1144204846404a218d4a474c51086d3191e112c36a8c150dfa042423b87f522d647743698c8f0a6a151429e8c9b194a149c38d84e90b1d28865108cb90d4a2ad4524c303265928de2c983bd02c1288625e86a51442320426084c5191e329436d8ab50dbe14bc08c82c5059221bc6e682ff196e31c418f8b45050e0c645dc81e704b618148624a21897a1a8c8e68ab4941b14b438649f38daa17f438c86ec93ab117c1e949b381ee05e2494c63b0e25231621783fc90ff1a948e943f1918a0fc44948843136621fc52749b39252210c0438085136524a61f8861b1b8628842978c8912522834041808701021cb4398887513aa36f423f83650a3e0ffa1f8c9f3146e370c510852f191224a450683f114aa020c04380851622180c5278625149236dc2cd883f10861d6c39885b310ea0d944ea8dbd08fd2c466e18a210a5e0fc452a871b19121bac34f870c93e7370c510852f07e2295438d8c891252283404180870c0205f437589f30d3e11442a2850110221cac5884dc3991224a450683f114aa020c04380850a3613f440788110ff21c3c3958dc513aa11347038dc3146e382438c89b3149d38261f88a550c0205f437589f30d4212fc2df836508e9370e4948a0d0a36021c04184fd10221c3c6e289d5010218ac6e14e078c3621fc46c8a4e9b8b021c0418929141a146c27e88110e1e322429881271b89380e23f86ad0b7d37160438081090e37441b28a370c560ffa644c3f109de2952494c1191251261622c847e92530fc452a8929130a288429089d509ce379a4c2c92907e229547038dc4925314ac37a83f114aa261452787190e1a186c319863110fe24a451b872b19121adc28a49858a561bd470189850e19))) (q (ReplayFast.packedGroup 6 0x32c3f4525d80d601bc25980c1017e379c2b2524f8a6a2372926c7c924934cd499d524780d6057a922c19d092e04ca91fc52b23ed48f63a88776801f14d406080bf00de01ac034802500421aa434f86f5043a36748fc84bb092e003c4f2523b8b4a16fa91bc73f0e92198c37d832aa46b086c8ac523380de01ac35686a1097548b631e8e58a44f1b048a949fd81a6083c136874d0ede1d14002807291db27f4476521d84e24b4290cc9010506239a90ac99b0506276a46ec8dd26754826319870c8e6f082c39b428d80d24824146520f832a06da905c0b5054d4826060806d00d200946ce80b181620ac2762c51d1d89383e8a98e0f10c1481e3eb92bf23424b0c0058132a40b166c30f85b4a3ff16942e04f0d8d5a1a8425b4f059e1a3c122f6c5990b6517a62f686a10bd11f7628c87dca3f71af438851d98a1615928ebc0c1004a0f6a72fc1991cbd21c6294870c802714842bf40078026001c43851d18c6216fa7dac62d1f69472e14c833ca35313bc8d451c38a364b72878d0f111d546ee36a82fb122146e631a870ca36f112c23a51a980d601a41818160a2531b5417b901e90cf0d0443349fd93420a1c4fe50f193a607d44a04f1380d23c4a848d0f10b9a4432840d1dd20ff0cac83dc74911193c361058f0ca0ef14ac3865043841e0834821504b8c6a079c6f682c2a03f01b403582b305d93c8631a85c69e1f08347904f0b8b4a17aa3bdcf0f0b9a3c2a004c74b0fae002239bc26d0ef507e639b81f89ebf06648ec4f578a56063a794cae309862be2777d01f041e405a735c0b90cb138561a98b928a1314248fb4b0da3ea080a09bc19901e204da52dc3610d65294628591aa8d0b09c40ff46818d021c1c3424a4b830626ca520c6b3147710941b083da90231cac4084a3790c620a42d94a238db61aca20dc3c708360f2a4fdc59b0b652776297859093230bd48f4483d8c3a14e44c886970d2620f430849918a72187470a894888e31a5c23885b69317148458649878b4a3ca24b1c72d105d256628a870f0801255e15b81170591252628d853909f1250e31c85a10c2124361b78377006523fe316831903b209fc12648f989c2379a374c01905fe02f405d88ff12c61ba447c83250cb218f487346e985fe006447f89630e3a1ba44ac890d12ae25242cc86251cae16cc0eb82c30d4a0da437784e31285252617f801911fe258c374890d12ae18944ac89490e3a20a442582ff01760c9419b82770cc5243675280188dd31ba447f82ff017a02ec73589f5121a28dc1928567144614f487146e983ea0bfc47f890d003240bc05e865305fe23fc4b18029040622ec05d802b0da605a4192907f0dd23e7c840907720f618e424789fa92c740bc4b18ea5205e2904528871d14b6168451d8987104e381c2d981d705861a941b486ef09c627724c3ca5114b61684366890303ea193c49ec6430b9d23fe00c902f11fe3a9430248ff8052080c00c902f05fe23fc4b18903127a294247fc019205e0bfc4c388f9017a23fc3298639221d261e00c902f05fe02f4047808d130e429487d8653149618348874987803240bc17f80bd0ca600a4101893d1292443a4aec75b1099252631c895c927b07d4838492f8da2244638e86ec8ce710cc333423d86ca120a00cc6731292265c00c82ff127a1b0c371892f0d6a24444c588630b96264448880b30112023447282a305023d7c11e909093070dcc1e3492f925e260c4be401985fe19cc4a489970d6a24f4488898b0032261c4be8ee5125e218c2e58089011a429411e8f68930f19cc4c1ce7d114d24be290851b12e239e44bc492ba14a3da411a90be80330bfc3398911127a0064014820311ca24ac0fa89870be2260c0f681d901760c94824492b9222023c0448019011a00a482b8f4d20d208d411d905b207a19e40f685bb20d622e61f190648ce70bfc339872311723bbc27686ef125e02f405d86d112561964192864321cd3bbe17f8e7d01760234464821b064a427245cc6731cfa22e446b467391722524339808901163bbc46b4f298bea16fa773c6cd0b424602450c5210d7244a2339c8b912920bfc05e80b31dce111c33985ff209519ce45c89491272228477380bd0166111c52f821b0c5e28cc4f185210d720c5c15586731e523d5c13b917a9eaf1c8433f8631148e0da42cd830b0b6e1d6c3dd4f298e420bfc05d866f1e5119ce45c8a5f1172278c49c82ff011200ac00c808d043646a43188673148e0dec1b4909504823d5a8d4c1d7209645be2e091658d5e0b0a773c2ff1172252449c8a33011a4594532904b0bfe3b9c52f504b9212278c49c802b003200a4523837b03da0da40ec904aa2cb02342198a5f0436428a7dac1d90b713cb62cc86b723013ca6192833692d3136473a4953811e022c2958396929b253479683e31e5125361f483eb1f69252617f871d2351243638e91b6914322e417f8969121a45944a9916f129a39e44a191c511422522745c6b10589228674583170a421ae42ef872f0112022c25f844b08ee04240c388a0a2df022404588a11dde243418b8e6b12a6252429b8943089a1ae48b751b789de1bba8b7d18312b9459673e88a09cf7135473a48b99cf622e445049198d82130450848b9923239ec8b78e791172459436183170d6a147c9a051af90c61b8a8b7c9191cf645ba8d4c0bb234f) (q (ReplayFast.packedGroup 6 0x19929a4c63126914ffe31885c69a2314946884bd98c5e18845ec53fd8c761982688c5230a3e3442710c5a51c4125261e889489d0f113474353fb8c4218bc5f852698d9249a29fcc27f065511ee290847aa7ef108c9f353f58b4218e430953f380d201bc05a80c1088e0f129f8c0b90ac1211e0458846a7df063c06e815aa7db1b0c3608c1ea7d702e4151410d821a48ac0d953e98a2e202c8ba53e786a60f6a9f2c63b23f520f61e8883c98071884601529d80c64a729f0d3e127c735dc3118be8a7c318743148be6a79f4f3c311861d180d4f7e310862f18094f76311861d17554f6e298811b09ca121a83fd07f0e254f66720933aa7af18f43304e0f8a7a130c70753d58a3e31129e9c63b0c221a4438953d189de464a9e7cda30c523012601c6270c5e300a9e6c35307ad4f2e28d8af2a79318dc33f53c7960a18b454753c58a3e148c6b353c38db216b435953c18a8a14e46a453bf8a3e357a9decac10a362b0a9ddc3651ca14ee68be9152a76f18c42d285f10b7d4ed636b86b2a767187c3118a8aa72f187c9cb53b18a462c029d7c4e5090115de2bb856d065a41ec8ee53ad8a462be29d5c52315854ea613f9186a50318cc94053a78c6e09dc3414e518c3e39444fd519793f620be8cb882ea74b11349d1c44b1a7d4df6388937d0af94e8631583691bd54e7e32186c50e214e761b48de2a73707648bf53998e32180c37953978c462f229cac4250cf94e4e21f8592a723180c27786f2a71b14f4388538b8b321afc8bf46818c6e1a029c3d07f262d4e1636c82ec802714f40094deb8d7237aa9c1c5f70dd94e0636d813f123d4dfe36b839309614df621786370cf94dee21786370d051a0613b868094b70d7c52d53798be24d242f4929524014dde0b283d29a8313042628d40a6eb16843218610a6e710fc33e53718eb639329b7c62b0c5e2fda9b6c5ff0b814da6292852315a54d96029809aa6c709dc131535b8832162a9a8c20b06554d3e070809aa69b17e42f4534b86c216ba9a4c5a50be217029a3c419084a1a0a9a2c41907b54d063158a36a67b1b5c2f2533986b210841ed53338782013c1e4533189822b82995c6bd0d8a3652994c4c11a894c9e2cd861f2337466c2da53238dae17ba990c6c70a8a4b7298ecb0b0af9208606183228aff20842bf48838d7a220a508c6c114214c36061930ca63705940c5487d8c3e21f298cc13f25614c5e3648712a62b1b5c25853138b421afc70d91aea623470443a52bd88f2185e397882e89ff4af4345868d0c2e204427f52bd8a2e372c40592bca61f0d841a985bea61b08b40188b92a6174bdc984d249110d4c1e2318032a60b1ab435084b0a6030d9423c523b8be648ea97dc84b0cc14bde362863d0e214bce72b86630416173a695cd2b1a6142f636984d9096142e607382a69a5718f46955019a17240642ba90bca5df13bc1e052eb8c76190c6c351bf8c76190c6964949889a252435e91bea5d3118c35952e78a8a350a972c53911b94b866c685391af14b7e8b591dca5b71c7c2c851bfa37e1b8a23dc4c508f5194e3298160a5ab008c11652d38c3e39528d8c58123621b9a30cc5a10c861862009d3251616004a968c5fb0bcd4b3e31d916ca59736dc31d872b11121c4a64bcc9722c14a0614c9280a593166c95a52c79bf216d295cc6bd1da54ad635e917ea537256c6db51d98d6e4762943c3a30bde1812930c6c503ea49a292fc63b1c8d49769aa8712a3b3187c2cd8dca9423130c5084da78d92369a42cc0cb10b11f360cb87cc8fbf03543ef51cb884a0f6a004c0d500110c4618b8310a11b03440d9416d81aa05b23bac12b0ee9393630f929a907b18ec41e4dbb88a236ea27ec51b09f9236631388d88f4b1c7c3d2476d81b21db210cc12b043138be296908c9c4b068c8ec4e238346498270cced924b9385e39091ca9b8b187c7264943834a4ad23d4c61d12850a4607182a2851b14846e2422581061bd40438e252356388c0428e1926ce385c92f8e2f0d4e1a7c95c41fd8dea05fc017924301862e4c0d08098801f008c1168021017e47e4943806b00d208740fe80f100de0a4401286f501822e4c158840d051a01b4112826d001e0b642b484890332026497587a9064914260d185089cf71c6c73d51178c5e445a962c11913210d360d1834ca577096495d809d003a08aa003c5cd000d4af634b84fea57702e4115803107b54ae62e685ef07e145e6219857c849345e412452b7899a11fa959c75704914ac626d84b2a55f07643168e06a55b070c10352ab8d5e17aa954c6671c761b9a953c6b105d91fc63a280748ca71fc40b141f9884a194a003c00703f14a9621581a90ac91a160df8684a5472aac18a8abca5430c5455f529fa1f6443c30690a4a5370da47264d978c4e18843158d96a52f14b424052958db216942f2529381c60a9a948c6db095a0bb2947c3691a5d25764ae86628a130414284528d8af610da40cc0dd10314a2e5458369150507160e281eca51311641e95285834626ca941c5ad0065383e35e8e0ea5031c84341527f839608aa8ecc42323b149ee38c83030dd949e629792758e3e4822935c1a5064549a631e8713110e1d743b382d10d32173a932c62b0b6528de35f8599146e1b8a4e2d2651396130c4e25265898a13044f352638c5645fa39bc1bb0e6d4986285817a8fd3) (ReplayFast.packedGroup 6 0x55261439356aa8f18c41b98986aa8b12244e289df097e28baaa1c1d3045955062f082048013101c00444d58da61352428c53510a151f630f947ca88f14c4a23553f8e4627724fdc61f13f5295638d8a5491b3148c46c548d8a565232a88c6352a2126162948984a2d31b548b44edd8dea3b7475d91ab01311cd603187349ebf064c7af478581061e12903c063240d537e0ca94deaa7b00f403a485f801246842b18011000a217a72fc0831cbd54ee02691e0961715f45858714aa730e4c26d83c8aa6f1adc2e552a98a3e144a26ac4d50dd52cce9548b32aa6b0a1c8c3553389c24a5aa98c6590cf954be31086271b4554b629c91dcaa57030c32a552982860bb2a62d4b92989549e35186a5020d549606e809caa47169c1b885beaa43147c2928cc2aa3f49643a3547f8d7a51faa8ec5350b1d546e0d48320aa331b642f554af86f252baa8bc6212a2b148c5085513864206840c555118b5207842e054b5a78252d46b3550fa0c60834788550da5da0262a85c5a926d94dae23083628f271e4c9b554238db6508aa84c22d04cd3c260f58f08aa0f070c8f74e278566389aa82c21b0489540e8278f6904764292a80c11b11f10c3e10b8165061d53fe118832aa9fb0dc422d8484a9f71a5438a52e98dae4ba2a7cc5250a46348a9b6c63126d953de08c818ea9cf023ca7354f58dea52e45114e7f9cfe0e5ca79c41d0acd53c62908580a9df14d44ea54ed81660a7aa46c1772919288e22f8a22a9d702e414f54e9834247daa73c3530065539631b8e46a9c70bfca5054e196c607d468e54df81da04caa6ec29904d1536e355942690a3103c42854d98c1a088aa68c031005a1bd48fb9239018650b66ce8098a7f34fe4a6842438632090a9fcd4c5285942ee18c93f89e2b3c5485d820f20d951c605b9470a8ff1b1ca3f54d7840a47baa6ac3150659534e18a926ca9a30acc51154cf862e49b2a65c52b2995533609c815aa997119c0bb94cb28120e1aa65c52b29320f4c1ed8177233d4e8ea3493a31a3153260ba83d2a68f4d1c9764f09a30a52fc78450438db252e43594f0982260b1274cc6c91d32477277dcf091df6410c81e424384fe090aa63c2ed02021acaa62c6db25d1530e2e086af0b4e16a416494c1822600caa5fc2b5056e00ca492c6b5124952e615c94b8a97b01543c754bb834e0582989c6b5262552ae22f94989e1352ac78454b9857600ca4fec06513f952de86f857b204552d629e8d3ea96714d4a4c54b1862a1c549aa830ea95f0dc408d94ad92ae0b2415a8032a95708441058efea95314f446e54a782ea0622a52cf19217e083c8384db98a5e36e2a51c1e704d147be36d91eea9430464165549f86060b2a784d05b20863c2291fd23f030d52763ae88869bd314bc6f440fb81f203ec35954738d7a51caa4dc531031d5266295834ea92f25ec29e8972a92b0aac8d6c1f52359524e1439080a92303fc25b548f971607d46c4548d88ce0f4aa45c6271cd9522631394878a4a461a8c8c6b509824642a42c6271da54c2698491fa804b005c012806900de0dec1e1548388ca0f6a9ddd3bb090d520670f815aa8ff1b146ab547d8b361842a3dc6d90bcd51e628f8d16a8ef13ac6e6547589a6373297dc82925f551ce36386c9188547ce368871b09d247caa38c0b90ad151be96c922ca8db2214389546b8a3e149468c52db8a6a4b6aa34c44d08a2343aa33c5251a3551962988480a7530c649d44811902245d2a31c5a10c2551861b283c69a0f130c6834a118d6a2842a2fc5390d92477444292dd0f6e1a348b953e98a3e4fa2a2ec6d70d664a0e2d59282a8b74f0c01954598d86515a401c8030939515e2cd861f2735220e9928883110d2f4e26184c517a551561b28486a81b0c64a06517d8c3e45f2a25c4cd1b9151161c983c0a76b1d5c3e3532788c216ac9da4ed18c7608e2743c62d0c3e301211fc5210a723a1c40691dc847318b435b82390b96145c993884b0d3a198c1189444847308fc4258829243e3b4411c9444a6e31adc9b8517da2a645f4768515590521fdc768944b08ed20c630b8e4c8e7320c439c91548f2f1e5c41351a5a34a21229c3c63b270d514e24a86470a9d514630f828712ba3b4271cc6c708a2151471c8714a89f1d6c72b544d84fe2d8a0bec5fb02f94e0e38c86d505ee4e0aa25c10926850f7e36984d907bd51261438662a58f1364378423f8b36198c119823f258e5112a23c11b09ce1202a22c59b0c25510e2d086cd0c7251060fa85cea87f0e241b1543d88461582a1dc4790c2e27ea9b8d3710a254dbe310936ea8730d740b454378c2e16e2a1ac369232d50ce08484bd08ed50c625a84b7084e1592a17c11905914c0628e844d059217140849300a85b11848c252a9850e4aa2a15c0c3088d4df6141828116993a7614183191d39207e40f888526f950a6141828116a1509e17f932ca32b18048ca54258502198aa11c4610d65508621982812551507e31d93d88fa748a43e9541d85ee47a2a0dc123283307ac164537d8d8e14f49be519589de0c161829194a82f14f497b4b1f850e2c7aa0ac4330cc9504e48685bea82318ec98b540f86ee170aa06c27f2101502e31d86c90e21502621183daa80f1694a01535f82ca06226ecc6311bb11e761c983c8893306f424c879d26bd50162d285c2a8070e4c99e540187d2)))) (q (q (ReplayFast.packedGroup 6 0x174a7cacceb098a331a7c8cf910ae23e52448c52b29911e4e03f82730c1a10444488792abb74a3c6ca55d9832a123c09a528d880e4a32419c19923421de43078133106605ba908c0d5086e484403a55d78ede481caeac01106fd574e8279071041a3c62921d06b202641bc7ce90671dfe10245124505834614149214eef9dde3be2ae8c5651d020312ae7c62f04954fa6281957aa32318849f448b58a3222d408c8846858f0bd41634e61862a0aac7304e358d8246424f5c52f28ed2736044808b1c69271e4e384c1098a27aa4e3c9c7098627322c0c4330b01573622584c108ed46f68b091bd22b1283638f8a0c916b149445a55cb86e64adaae4c52d09be3742504c51f0a462822403c089011a201aae3c303258d426637a85270e1939263148e489d7b02240468ebca12f086c4cb509581760c827a8c08f01120234140821b1ea2425c1f583e9212a0ec484c55c58176006418e52ab8d4a4aaaae1c45f0691570631d8f06ab7f1a9416155bd8c6637daaddc26725aa1ca2adcd3b913f556de56e8521160156d62908ad4ab672abc28e8aaaab63148c5584d638a46147c6b155af84ce037c04d53cba7962bf2ad6c61d1cd956ae2c5870b0cf956a61b489faab4f189433155a589a615442c5502fa05e00620fdc38f096d06ee0dd820d03f5394e3128e5292c718ac20089630b711156929880483ef07dc7dd401588aa0052ad1c5991d5d54f606a953c938b271450055a188520f224acc62b12b1567e2218686ab3b0e4c99152d792524b5c90254418d9a5102987d30f07b527ce17b89f2ab3703dc7115363862a4564195821726c5566618a9186ab2f0734161559583b24812283c35f0a0e2e4aa82c0fb0065378e18b95049b4b378c6d255938d6617bc8fa82df0405549615a82c2a98b18d40f391fea0c318d42e0503fa98a00ca782c6c31d233c14748933a9e0b07d44e54efda07e3c1477e503fa07e083c1069046a07f40fc108906081a70184069826b0929478e36d91e290e31bd443851fb8a7247ea401c44b0d8e4c9429e84bf100504360768195021901260249524ab23014c3c747978a3a11342cd836924ca0f443cb558f80b211faac6c2ab0615562e2288ecaab1310ac32a52d98a62121295bc457256d3fb604280831fd9001e20a8006a28f18748a3872b0c224f4c34592d8a28f222428a86890e251d0e3a19158a107420c89585cd228d24864908666ab0f00ec03a42dd8412081416e91f4ab0b00dc049558385fe0582ac0c0f1026555fe078816eaafb108c2858e14aaf7108c70a41d383a608aaabcc347081a0e02abbc41927cd3cc604280831e6155d620584151ed955ce31a85beaae31c6c2ca5189834e4622113c0d9044d55be2d285f30b81072e0e58202aadb10841ac8168aad70f84ab4c2b305e6015c16243f587ea093291bc63d245a0a1c44492371119559e7718656aacb0d841c383d327ee170aab1c417081615f216ac06300ca0b529adc63304c5154e2a9935b069d135638d84d4a58f1b4c9635561a97e00cc08782c4aa0f0bd415995072735557e09084e509051c4635f86430e210d8635683d3070e0d84a0447698ed21c52aaec6f50a5637daaadc6b10d4a12d2aacc1271bcd555e31d92fb240955563938888aaa718dc940555188c612da72bd22d25ae395aa8fc2f323d1539e179882ca9af0a64390833aa75f016ca73539b85ea535a944c71b09d21baa927c4c12aa61b9a911c5cd21e545e63158d98a11b00e407780d102de547c03a507988261fca80ec407091e1fca7ddc40d068e0dfa7cfc0ef032605ba7c5c573032e423207ec0fd1c453c0680e901b092e3e2a71dc529251128de91181fe945f46a44df4a1f81da114c24e4a1da1ce173486d49e78a4645e24f2c53102364eba4d4c4e51bcd25ee3bd853d0a7227924a7c3731bb115fe29084c50afd248671d86e291df0aa426747dd8c7a3eea3bdc8ef145e554450f892113521dec13b86bf0dc621b43a4832b062a25ea3bdc94f13ce17fc50e9551143e1afc2cc94e50fba498c0378069041608343bd47dd929e554450f89211352279c2ff8a1d0d7e1b8c43487270b32173c2e8841510da1d24430916b017e01b4035806912f60c54195832d050a1f7419087151e023e7c83c8a25892e217a3eec94f13ce17fc50e9551143e1afc37193350d6a003c31587dd0a25272e15582d09243253c4f385ff143a18ac49087210c66554450f85990d7e003c05a8017146e45fc1b481d713961c34a6e853101352486aa88a1f129e279c2ff8a1d0b321afc490862d2735279e4f3924f00de01ac95849e7aaa2287c35f86e310c245ac060806f00d6279c51286590c864e7c7e7849722715546aa8894eaaa7218c3fb91b6aaa301bc03685f929ca17a280fc6d9203d253e4a780c10ca9253e4a78a2fa35228baaa7c63d245a4bce2cc8625110a221c44488290ece1cfc9794a298416198a4a7ca29129e553c50f4f07850218a49ec494f945201b403786bd267621848b587af1e0e4c8c4f385ef0db2554438a897b129e02fc03782ab064a0b4c24b82ff21b53c1e35e806d00de17a42fa8a1d0c4a01a42cb917f144a18ec9ec821104163c1aaa8ca2913520a1caa8806d00de17a42fa8a1d0c4a17ec51793d90c762892aa8ca29143e46a4517954f8d7e1b8c430954da2d648b2aa5c3731309) (q (ReplayFast.packedGroup 6 0x53ee40a87310e76222ca7d56778b7e34f40f485c6a8275444a095673ace61e0ab3ac06f0791514e04184f7081e514ab39d2992b011e4e0c980cb0f254be620892f89d8b1fdc76256718a2e4b7497a8695294d53eea7d94a6acdf2af42908ac2acdb33243218ccaacd714d40958e98acd317141ce85c0accf1a9425b5665875a0e64786565d8d4a1aac3589542aca703fcaf25617ac2e0e1aaf5c5391b51562e088811f006553760c9965ca73b18ac9ce48918d8a2242305c6d70c1542360c9908ca5ff00f497f54cb882657aa006c0d9001950660ca8134a51b0364946538d8d8e4e326f1c6231bc5486e28f958a81a7021406945538a4e154a8efc02d299541e62729652949f1c8c52744418882164a438c72110e11bc617e86f09e63101c3f94edd825250626ebc25523bd2096064882492870a649ad4775891641e2184c4cd1bad0b6631994dc85af02047984229833e486a110c0e110e5087635385f90d3e179438187010cfa0e942f393590dea4bb404c8943087e0e4c2af82d904420df41848edd26ce08a430683a105ae1dd410e553b80d254eaa2fc51b28bd246635c89188a1f1ae428754c78576531ab31c6332a1150d630f9434a6e318ac9b853d38c3a4f4a74ec6291d3950863179420a32f187c8cb54cb8036532aa4dc11b2935529e18a830c94471bd451153c38a56529a6b2c5231ac90ae615c93c2acc30f8c86e565f8ae2437aa1ec50b2879478602b91e0acbb032c0d9558183325602ac2c2352b091ca60d08728a54f1a8c95353798c6219341c89378ac671c74b195343a68616e26d2c52306d213146d2565b8242512ab2cc5230c56172a6e8c4e51ba146c619491b08b03148c2c04b0b8a7a2c2a420c6331081595e3ae82d0a37717f48dd559f8e420a7431885ff2b3d3c2e29e92dc8ea31b44785920123fd077622586c1098a14848a9857f10c6218443587f70ffe1cccae691b7093a287c2be8045032a042c06c875103b924be2fd892eacab11644f253098c6e4c22b29c11f06ea120a792c6271e49594636292f78c7a4bcc97b4dab8d7236aab27c6c726ae41ec38a564da2d20512551c7230a5e2a8c6da447f86da11fab25c4e12399390672086e2ac9314bc2ca554b89be552ab23c19724a14e76292939cac8b0e4c36b84570961197632e832aac8718f4a20c59928814f462fd93d0866f1c8419b56418be646eab1fd63f1b42190c6d1563f8c7618f46cf563d8dae12dab1dc61f0c5a2f3249ec2f52ac204748f448918b4224f22aec55d11212576140895ca5f7189431d92fb13f546968d28660a4a3021492854b7a96e43822e7c63d245a55542e756398bfa58e28fad1f505d958e631885c0ac6f480c151563585ee20b2b19c3012c630b0c35286ee90230f444088610ac5f18f4792562d982a1fd2b15c5992c1d4fe615993f8ac530aac70d562783ae20b2b12c84d0ece5102b11d50729cd004e25f8012ac4324943738da910da15bc3a494d4a8c7190ca31561f8986489ab0ec4bf08e9586e29292dca54b4a94a7b485f880e217ab0cc19503654a96295852f254914462cc86cb0a212aa65548a81062a29fa554c319062e2aa26fac6b91be9585e0bc817f03460d3a7d9c94d1f651d4e09181132505028e26388050ea6494c3c1837f015a028c0d94455882615cc245837f08aa131ab0ac40f0ae6153a97fcf8b25fe57d2915c22724561ee20c6c05700a60632b09c21b27e950ee1b4943aa8b70acc713945a90e318cc43856079a7a079c96f534f81ee05ea81ac051269d3d1681a83eb1e8950b61549342a773079c6f6c70b2c0e37b4164508b88ce11948c25053a97e50b4359460b89b6182a5f2c62f0c562f92828c62f17d5405e9dc85b8a0231314736495d8c5218f44ae92ae9e4b10cc3304b7f96fe166c5bd4f0fa11e41541068f269df33be480890530aea414277ccf0f1df2083480b857521153be677c85751e493c3e787908484271b8c14382128de313bc36a86f0ac2352fc1644e9b9d36170ab07c36924c950663589418a81f16942fa940eaad355a4a73560d83ca048c1645609827e135c7ae82012c1658242308395096d582e17a882cac130bd47b18057009a057a7b1c033021e26427aec2b305ea47ba7a5c3931e1508ee18a8aae846308ec7b18f4b04623d726b0cd3b0a7a3582175c6d905d550f60d1943c866f0a6419b560786e20de423e94acac0b0adc0898ddca7eb18749fa560386e6120c3568dd8a5bf18d42e24dbfa5be21823e4cdbf0f911ece07887b28617086c155831706153706a6781651b8236a2aebc4c108eb112c1b4852508e9426e0898188a08f079409482c8a083035caeb423ba082426c11d9046a083090411a9040ac031c240c755ff8f1e007c9a2482381b2208a512c0d1144957f626184c5198106eea73820880e706ec01d8072a3eb47d410255d784de4b0a006c407032a123cafe800d2bad57f60ca848f240d1e9e20387a6abf7108c2858b92abf3065c8c755f7882a17341c055f581a201d2a6cc27329b1481e903837eabe7123caeb55f1a46201e23a1c3150e8557be3b887db070957b68d18134abd7125c1c255e993224802af3c24f054557960d28144a45f0d1c1c04073a45e01ca8c7c409231d38b61ab8e2cabc702e432b55e181aa01caaefc4250cb157762118506a993096ca5e45d38bae) (ReplayFast.packedGroup 6 0x23c02587731f7a07f41ee92ed026a48021afc0690a0e21740478fc700963ef48c5855f1c89012e04786b306be012a283c3e907c63cfa1a6c34d1c8640c481c86b32bba3d121a6c1950a0e3db4aba8f751ee63784247866f0d6603c41a68f3a8a0f065404080cb0a0e448488d84152be5141e04083eb1d7a44bc76a91272bba1aca216c29107560ef42f195e9043a3b5c8fe85dd0baa176c08c82bf103210b4775914b229244cc81d91231eee1acc24781950682032c1f59207227e100c283442d885a38a40068f49a24a0fcc7bc4e29a23a0fcc7b8442da0660fcc7a443bf859a04ac0e185c90bba17542ed8119057e382c3d686b321963d449178f89077e036c2169143225a003481b43bf877e4352216c08700c61d8439a87db01e255e48044135867e0b342e4842d1c4e38a409a4f51811645dc7de934e9c27036480d48cf9f62446a453d0031e760fac805489b81163ef40bf466fabde04ca175cff11f323f4a148d1fd2bd2178c76b81c3009a01a4087811905220f8444d863305d602ec0199201071a53a41e0866f1f210baeaf4804d05220f840a8889b1c2e0afc900832105d5226e02695e903863b5c08c810f0bc60874095806924021b64705889b017a1954b4588c90c76233a021cffd21da40a47b481990085226e9418033071a0f0433d85e48523070c1488202912f18ec8a342919dae4edc0e181e7052257a44c381190e0601f42f18e132a825a2444d88c9119e225c7a888a69c27261c3858707276e0f04b43841f088e56247094fb3a8e21632021c0430fd13ec67b683eb224d3ea620a83848ba3193c2e8494d8db612dc78686a90d6225327d2c27f050e301a7d0c6b70d7234a27adc0850102021c7ad4f47819e03647a34f978c661e927c8c8191f213e1e26f8f618a5a121a797d15b09092566292836912b13cae03e84469d7b0d043c9494da84640fa1dfd0cd204108760e18f61038608141df821d1f611e4e03384152581087610e81c31dae0efc026806924ee48043c983a5071a5584044808f12991e4eb4394e907c2022c0468089011e08bc7e78f2f1f2e3f047d087931f0d08762f18ed7077e08742f083c10cf7107c32a45e38386178a10ec1c3043a178e0a98f2a843b0efc76b81c3009a01a42f183a5043a3c348e883e10cf6541c956467b9f8e4cf43378ebc843b3b5c1df85e3074a10ec21f81c3009a01a48fe93b707c218cc7b1927724020b9416f885323d24cb409090351f4a19bc33d821d29d2179438690cb01161ab41a485329f4b18cc0e18f91845a09927b1c1c323fa080c705c6d91c15383623984548bc70efc76b81c3009a01a41e0954123fa48049db85e3071a0f847058f6325024252705c2b324cd0efe0e18205077e0eac1de8ed7038601a47d992011c1a14d495885931f223e947e18e0b1f6e432c1f18fbe9f4b0bd49628ae11f27122c7d44f918a6a3e4c2b98f909f273e4c7e14e0da4023ecc0e1804d0bea1774159899102420f842ed85d50bf617e41df83bd1dae01a48078e0d0112096c7e38fbd0abe3e92865c08f1c4e24f2706c1c3009a17742ea8fb324020acc03490cb011e24f47de8e2707ba3832865cfb3077a3b5c4a6500f8566164c8c586b3201e2004aee894ca01f403c04680891e8659dc132500fa3164b14034893d1c4e20644a64fbd8dea3ef27c9c5751f253f368ad955e9f7b1acc233c4671f793f1e3058461260d3f1629781889f4b3f1c7e28fa5201e3f327dec46500653ece0e18f61828e3cae4c882028a07140c28581889dd313145b44e2786be389a76dd36704c925364a68fb31e560fcc7de4ed7876e3b6a098cee9026138f6865901b1fe23d842bd94dc9c5713042628b6e9c531dc494c87db0f060e0471e82271dad04d621c81351c52123471554e98db2070c2f285ab12794ebe17f8334a45f101c20584052259433600690cca27b1054af78134a2572e74595828316b9403e32f90d09edf102c32f84369dd3123caf74edb8386080c4c8810f2d224804166968f076a0e7c1d881c300d24ebc7b786f51dd23b6c04c94e9080e08142e4900e9edf01a40e193af2d224804166968f076a0e7c1d896932d1a022c8fe85c91ede44c489e840d201d3dbe7b7807f01160544b489201059a5a3c1da839f01b25a548794f6fa3fa1724044808b2d224804166968f076a0e7c1d880af201e3dbc898500fa2561f5c8d095d90872403a895c385245e123c8a04f6f9ede0fa48955695832a101c006873501e2403ab49d20103861b641025691828e0b047d6568f82a240a2b46c2bf1c595a2e93b910ead130acc36c92950b4a0d7402542eba3fa051c17555f18a4629ca222c4450d0543466868d8f1aba12fc69a4d4f9b0214f46a74fd9837e09c41114fd5a1a2125c8644f99801a3fd27c7d5f102653e167c28199032a3f527c2cf8503263e3a7c4cfd91f32064c7c44fd9833206547ec56878bea4a52a82c467020d1e260418788809701a40259504ad0b443c9119070ad07149456e5681830e063c29594e8acff021413592c2acef1c1c2ca52858c6a17fcb3b95111219141628492850a0a12026cec1a3084647e40178d9cacfb1a9435785e69d0f3a1c5fd86231b3159ee3138516acf31b1429c87149037206ca4a5173a6a61edc186869b22e547068e084fc9d8b3b1443151ff8bea47fa698c6211a61))) (q (ReplayFast.packedGroup 6 0x1bae31595a2800f001c28388b10bbb01ac03486ea8a0f13940908506800f01ac03486eb000e234c2ee877b0ec313ac034806b02c11cde18a88a28bbb177439b806b00d2136c0b0473780d601a445b86eb823205622eec44b0a42131491388630fee11dc084806b00d205622bfc5dd0afd17ae0cb81b28bc7075c4e989152716079c4e7454b824e3a2c96c4007a252001a145c6d10ddd001e0be854b0bf6180c05f83230516030432b80b5054e001a145c06d12be29347048900800f01bc0368069216e439c86d8f1120c60a1c13e828b000d152e05f832321c9135621f86828513187c8aa417d8dd605f414485eb09b62682144c77b0512178c4d0428980de01ac71b8f0d0a6a1d84517417d8dd60a244d084d302f90a2627587710dd613544df865b018201bc03587a70512172431e8657226e125c7e542898a96153435e89b1051218dc3d6428980de01ac1448fc9092e44d2144c9b122a621a439f888f00de01b403485f5135a239c31295a70cc20a2421783c306ca394c39b82111e051eb6037806d00d217a447385f5135a18943d693d91e46083c84447ad8c7626da3d3c7710dd613544df86bd22a621848b587ac89ab196c060806f00d647cc27489b10cae05f4362863d134244dc7e5849709aa453a3b8c6eb0cb60304037806b097a05f44d087a7137e47cc3b889b10cae122c24687dc8f4f1bac25e817d134213044cd87a70d8e01bc03586e310c245ac3d68545091612344d28fb9130a0ebc2c647ad8dd64f944db47a78dd612f40be89a1018202fc29a85690ee226fc260899b0f27048447c47718dd612f40be89a10cb603048f989b10cae18f4363806f00d6135489c848f1f9d135630089ad25ee239a0bec06f00d638dc78685350ec226fc26a871b02fa180447389b12ca226b23b0c735261626c239ac06f00da4c2499146eb818202fc4dd88a90dd61cd429789bf0d7a1d843c985690ee212f46e647718ec2268439a89bf22a6218c3fb87a70ee255644cd47a789be1dc44cd479393761bac454843f0e3e27723b8c52f0e3e003c8c6847513591bae45489bb0ef646a44df87710f261bac4d04793a9521dea3b8c523085e1af43b8899b098a454c8d988630a6a14f44d08e3724660ee41d691d1273a26b23b8c6bd0ee246cc29a853d1342133471b47718986473c4d046eb89b60f7c4df806f00d21baa3b0c3df137e01bc034843f09a61baa39ac43f00d2180c27496748dd759d41e185ff0bf20d944d69341136117ae3bd85e3a35252a44df45dd8d821b0c4a245db862e2a4a241c6af0d4a1aac3588b0d0bd511a627291c90d5e1a9435586b102420bfc8f484830a0e11a445d8b0d0dd2057c1db839f0bd5141e034924688d3472435882ff08d2141a2eac62f1249141e83c956106da3f32234c2b5239110d6300837309c61bac38387091c0510b6298848687cf1a8435184e31b610efe88c91130c1a42a2175c2eb040d0e062729602869b3c145d342eb8b52070c2e042e597a62f742608bd483fb442c879841303f908764fd8df928f907f6879902922023eb45128f18826b2bb42a28ae0826335bc29c8d82819f52748ee40afa47e063a055c40b082e104489d404babd2046440c8069009a070caf4815105220eac02591fd240217742ea85db021e046415f821d0256382c17585e300fa0ef42fc8135059a172405780ab1dae033c0fe8f4905ca03c40988e2885cb40141f98f3c83fb02bc055827304de07f4172834d091e44f21a6cff12bce3f8a172c0f1087204c494c87831c7a579c7ac83f3215507f617284390ee24a643ed878303fa38f4af390ae85d748e47a8959285cb3fd4af38fe883fb1e9cabc911e826b0b342e480af0156070c09a95931ea20bac139826f05ca579c86490cf03fa3fca175d00d229207f489942e5a1663f9c85681fd81e204c209ad3671d7609cc74240cf843a04ac02591fd2402070c1488e0b0bb602bc05583bd00d2432c9b38ebb04e607f4742404b85220eac1de807d0bc657a410e81c3009a01a41a68535033a10b49008205059a17242fa85f90bb60f84087811900964a4c18d817905ca033c04790cb0ee6031476a83e70269033e10e834d085a480416681c3040a172417295e9009a0a442fa810f0bf2012c9498119063605e41f0825b077a06741d58ed710a2233c1c080cf01b23d02172c19d092e57b4a65404b8a0e57a40e1804d052210b410285f50232043c09083e10bb617540a8920105be0b941de834d0a6a0eac10e812b2562178c76b80690f5a564c0258f5108d21dcc19f88190242176c2fc93d10b920b3429a859302564ac40ce8f5b0e6a0efc1758793086a43447a3473590a217240ce88a7119e19be07884970cdd11a6015808908d23d0c1cb45078386013414882050bea0f842fc807d1bae579c12b8eda885b08740958f6285d70bac06d8e1285d710240ce80630a0e40241758fd71fc6197c042918e869b070c1a6820486bf142c8fb434d852257a402681c300d217742ea810f02320afc44d842d0c6e013476b821d2bd2178c14883bd075617242ee85d50386046415f8819069a102c095835f032a07f406c8381059a080a1c0c0630a0e21743b087350fb600441c0900707d23cda42ec081010e3ce2283c083253907f6af481c3009a0a442fa8119057e0f842ea85dd07560ef42f1821d00d2) (q (ReplayFast.packedGroup 6 0x4b62010c12716da1ac424040178e424632007c00705fe05642bf87370bc61d7c007857f0e9a1cf405f857f0182159c3bd806d00d21e9c1078017294a0ee480c4017817e15fc06080070ace1c843bd80b500da01ac01092cd06660a8c173822f03ce05e47c28017077218142e4873500463e342ba8faa804701bc86d8ff7082619ba00bc007064e01bc035806903fa3eb41d68042801f001c00780b5002e008c23d870c8f4f01b480980d100de01ac03492430ec30ee4838475f818202fc03680210ace0b0c0bc86b107a625ec837820d209911ee19e825d08f60a8a0acc7370afe1dec00380c1017e01a42b382ff1dee3c5c2ba81588e9b55144e24159800e01ac034874d05fe05623a6c73d02aa3c4c03483b91e311cf6003806b00d2560a39bc06f00d64ac42bf80c1017e159422f85e30042475cb0b473591a6369c44e45e3800e0bfc2ee431d863a0b222bfc76109e70bfc003447ba31a07b218ec6b1252d084e2948dae835b0594a69417d880e0dfa085c4f1172500963588484802b13cc00a4013863253fc8ac400b8c423b4a003c00705ea001c0d6800b0026075c2f1810b0d6a1b0c16081e708f60c740be806f00da23ac4ed8915004a084c3148e4121e218dc2fa85e888f702d414f817d0c6217fc1c087a511d62454317877b063209fc29191868217178c005810b0afe17fc39a89de8217002c003847b0bc6004c0d6800709ca1cd42fa860114a6042c1608e188bc7002c00383030bc60c744ef45e3802e008c00981ed000e0b040eb800b035a1b0c2f18737139e1b8c4318829240a275a39bc633001e13946f38e19141a25ec3618dbf0dc5178e18e81ad0d8605f400b8023002607b411781d7001601bc0368069139e23ac4ed86251dca0a1c72985e31c8245fc430886d12420d9431b859722d61d24217959d078613ac8ee9357292d1cd6037806909ca260a24ec6c31da5042e003830302161e9a23dc30313bd004e009800b11620c7627287ac8027002c00380130606046416489df0d622792009c013001606b40be811905921ac44f2896d1dca0c5439e412f89ca02be8e686b116d9009690a89148027004c005817d02320b2435889e511d609fc48a401384ee004c31992d504c5004e005817d02320b2435889e511d60a1c4ed400b835a00940058013015e04bc037806b02320b2435886a5063a12f426084b711d90c76361915310c64e74436874910c64d4c0be847b2432238447a831d11b511ee436874910c64d4c0be828704fe263451e8931063b18d49b1412f815e06b400986c3001609dc01280bf13d61dec262811905920c74357936d025e17e423d88f5146a3a444bf447b8d861dc2097c6c302fa454c431935300da01a477e88e1062a49b464b8f1d0ed63e02057c025025e27ac0128119017e02d4010801708f60274057447b83ce06b4012801308f61b0c3bd84c522a621848b5811900d601a40ad84db264a27b223dc6c30ee21dea194d153273a218a097c1ad002605f40058025025e218c194877b098a11ec480827f1262079c9ce8a3c88f713140be8283050e236c0f3939d11e90ca624e8024825f01ac0349161097a47b2009c00b0026042e003817d06061cdc530405f8c6a37a2009c00b004a15fc00989eb0ef614840be827700da01ac0348119120a056c13f8eef1dfa12f423d89350652079c22593a11485004e012857f035a02fc036806b00d217fc2fc89051486294c08c81f502b60ecc191836920e9002e2bf8025035a030405f806d00d601a402f81190216241439a84890d9e056c25e84eb0ef614841918567264a200c585853d1316004c78d8887025e036483e80390ebe07cc00547358afe06b4012810b02fa01bc0358a01256214d439a908082171b0c0be811900d601a40ad84bd09d6136c8a9886d0e920cac0be831512e61b0c25e915310c245ac992877a801701d43a287472452042c0058a1f0a761d3239ac315132511ee27784db14010096037806b004a11ec3e188cb116e136c9588f0d0a6a1cd498588c28f871f0c23d8025035a1f74034806b0982458443187f70ef60a34084815b0a4246dc1b2886b0e66232c90593f30772279c037806b0a6a3c042ba8fd51f451f7623d84c10f860094275920b017e0c8c86147c3804a05f4449828711951e9e50080b500de01b40358905054e07d47cd905d091e417a39bc287120911ee2bf88d287f748c4ac0402582fa1cdc23580250ef606b4003806b00d20fec3d3815b02120c0c037806911a6230c23d85f928c11e9e25e84ef09b6234c8b0886122d64c9445b402589d610fc01243fb835a001c18187c3097a13ac26d877b11a6224c8b088630fee1b3400b80b50136149403681f50f4e22dc2ff91b71e9e0fec50847c3800e0c0c366846b00de01ac0348025087e1dec0ad81090f860f1c1b288d308f71314746847a8f8710fc3bd85ff0f4f234c45e87718c563692012c06f00d20f242ff8024835b06b444e457f8606001a0d6c1ad093b13ac034806b23d906b60be877b0f4e12243ee84bd09de13944b289412c3e1b04290844b0ee2218c43087f70ffe46dc02288510afe127450f81ad0f85214629e877a8fbb01ac034815b02121dc44a087ad80d201ac090815a8ee31e9c3bd8007097e0a34397886b244e1dc23d3c06b00d2251426d815b023222723b8c30312c9) (ReplayFast.packedGroup 6 0x3ec6559831715153e8e7d18ab29f572ae418b8a909f470c5456245e98b4a1b849768291084a17a27cdc5250a462d8a745c12700464b640f58e8a9f33190c8b64f9183520c927c4c4cd2c893d260b08f492bc93e160f5940e9f03120c1c687fc9ef352443594f7789d63dd639185949ee7147c5384f718a4a2b5a7b6c52515b12a8e2928aa29ec7149456d4f598cf6501a7a8cad52b9a2b8a6acc6211ab13d3ea888f4b84063aea7a4c16301ea0582337c531024e12141ba836d0cde1f0a7a3c37327fd19be0ef847f8cde11fa47ac121059111fe272848109ca11fc47a4f45993214dc6464f43898a130c6854bcb91da079c79e8443821e0b2214ec44305392ee65e58319062a2ee27a0ce911cd90c4615583109793149463f4bb7976e2f2279fcceb0a42331a6a0c52515a9293e6a08a4e9ac3358429c92e69e7b1abc15a82b71e771e9c6ec4ecb889a3b2a79cc52328cd3cde6388ac4956b2a3418b8ab49e5f29ac18c8a66986331442628c30869f117c4ea834f10b64ce42594f23862e31b22a5c1270a960b1478ec37506da1ff278dd1df0e6d3c4e2928c1c9e13148c2928c2c9e07314c2908c329e0304f4305412385860b2c09187fc818303041644c0981821ff41624ba1835206942594b9f97420c6418a8b9e9743302418b8ba09ddf149455e4eeb9dd62f02340d16110da1d248b6868106553bae633830b199526a609089a89dd358ec9cb8cf69dcf4ecc9e34edb823a1ff276bc523153d2bf62918afc9dab149454c4ebd8a4a29b275dc6d71e953abe2418139116d3a46317862117f9132e2a884ca9b4b36941314e8d8a5a596a745c1e30cdd0086298812729fa0084240845d0e6d3a1628b916b23ba15cc3c54e538a3e2bd2722c8f5289531d628f8aee97db148c5f64c198a46328a5decc19062a0c645de4c19979e0c5c63a4bab97560c5c60c4d8baa560c92678c535085e163262acd8b19e231545f98e371951390e28f8c2a9c830bfc4414e3d8cfa0e642f44e3b862e299a5dbc31506322eda71bc21b237938d639083389a63189c698405380a6015c0c7487b8c6a21ea716c5230a4a3472715c5250a4634826f6c66f1bd938a601788e68aa7134c42b855307b5386631a94a29c273ba45c44e0b83c607ac337955e9c1318d44754e0381ce0a8a526ce2b14990a4614885c28f3b134c3ce4ded91ea54ca6f0d4eb2a61106e1b993da83f7136c0fd415582aa054420d42e785f20c6c09d82e69b9b31e42618c7c9b7f57f466984c11989057e07d815e9b634fec2628bd89b5f4cc45694da5a6ca099269ec0f50591341e39b85a7105d325e2d488f498e30c645454bdd88964e825e4cbc9062e31ba5e5cbcb062e31c25e9cced0986335a5c9c031003e07b2585ce3b08460e1a570c6e10131157622f855c870f1164294961701ee0e1a14ec29d0d0d2a8e28f8ad094c31acc382848085230a441e24a538876110c0624a4f9a0e346a526cb5f09862d8a521c319176928f69548ad0946b563c2404a2f8d7a146c29c91b2944b06a40624a1f81ee05fa508c53d03b924c60a18930940304244c849f784fe4d5a4f8c5270b2a163c2aa873493db147457749df89d623824edc2012a31229e23388a693af24a467b49d38c520a0cacc473d8566264417a873d0585273e98b93a70655271623088b6937f18ec79249bb86d239424dbd51d25b9132e29684cb0b1d26c6981921c935b18ac95c49a5a67e560249ac71f126926868b592f523ba14d44c9926c933714e48e1499382ca38ea4c6c53913cd0cee391833a93071c8c19e497fa4921eea4bdc2ff11c339f44708a4e92e704246ef496d8d6e3aba4b2c2f512bd0b1e09082c692bf04848f44485890a009422e845b03ca25360ef8032928b086c3a14941854242fa49ec1a1031124d6298964b023613842c7850903111ce60ec92af04fe1ce2003c0071e5d24c6003894c922b001c7a8490d800e3ef2233c00708cd24160038fc69203001c8f048f5800e562a476c007250923ae00394128e53001c39448e7800e24f2470c0071545236e00393b891a7001cb0448cf800e5842465c0072115230e0039606917b001c94148b7800e51723a9c0070ea522c60038dec9153001c82948a7800e516a451c00724e122760038e2c9137001c8214893800e34f2447c0072ba1220e00395609103001ca614851800e53d241ac0071e1120be00393f88ffb001ca5f47dd800e52ba3e1c00729591eb600394b88f4f001c486429b800e0a6a3bdc00711011dce00387fc852b001c14a475f800e46d23a6c00723311cf600387728e6f001c8c240c5800e031239ac00722e100ce00380328cdf001c8ad4617800e458a2f1d21f106917763108e348aff14941b487710d221a4c41792648a0f479ca19941c89e70aac773421d87a2087223dc44b232d11d618b8ed2854b037c1524333824212120fec4d11bcd05e6b07861708e905660908de68183001c09194c0817f1c7c9b940b5840251ea003d1a9000d01be2258daa80db079c31a916e801f0bfc6da4007800e0bfc2ee800f112501ae877906d0b9a4422034c6b12ccd010e60a8860801f15fc3bd800705fe141c39e84bd09b6003ca8f901f0212010c44189f122da190c4fb400f817e001c17f800f0e12469a021c9df13162802007c4f30a0e003a012c0250591008e0938b6d0d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c752904b05860dbc1bb87fc94d72afc55e8acb14d6055426085f5298a2a04150828121a522b6270852d02424a5ca7e845d1dba22b439b87c293e3047c14f88f891b757341b2810911b64b7a14fc6310e3e13ac2ff8bc70f4a53b414f8441888227c4a384a0d82424a5c3548a0c91f323e40ee8ac491f31b0c2cd861f22fe075c371886311f2077435a8bcf05920aa470d8bd3157d2f3e0ee8abf0d8623e408481dd0dc6218c3fb8eef2b9a2f3a5e9c44b179f187c77792a31da523e608f81dd09c2048429684870d8623e25e5c1df113923e61b28e51158923ae0ef88ce91b71abc6ee48c39552087e46d8ea503ce230c6ee94fd06f21ff208fc8f903ba047c6df8bcb157e59bc36186e310d21c9c43187f711d6087c3fb966f11d645745618a6b28422a02475cea503ce23ac6ee86af056e4352475c109023a043cae688ea979759bc3618bc7158f18845634bc79d4a2f2a08fc8f903ba1b0c4d490ab023e4ef45e78ac795523b4a47cc1dd0d8623a46df966f0dc6218443186b5157e2b141448abc91d31b8c43187b710521ad409084e5135242bc9028537a85a08f20aaca6b1596510c563411f8bfe18c427283730702551c7a3894f023e548c0aa8111255a441c449907117a607d4474423d8b3620a470d89fb089208f20eec1dd119614da2eec1190a5e063c27588f88a6f1b0c2ee81dd0a5e51dc371886110c6149429b49d79f0e37b40ef831c91f3056c8778048919714bc41dc4eb0232063c0c48e1f27de056c877883a8a7f14bc08d8dd08a6f077441487b70a7e1b0c35a8537098256a466a45378a6e45ac14487e993ae33e22eec1dd0d861b8c43188290f6e14fc66386c30dc6218c414920503ae27ec1b2859b198221a43938e7d0a5e1ad4a3b84eb199a04640c48e1f02b601ec1648b4d0d620aa435787fd2886386c6648451071a330c1b184830a160ef42c9453f8a5e592c08d84e111f211240c4842d02ca0d944fd917519c114de8648cd483bb30548598dbf03ba331466985dd0d86454c43187f70dfa573408490ef06d73c8c5e341dd8d8642cc0ee836b0c42403a1b5d5171981077660a86c3216636fc8a988690e4e046486690ef219643bc37d8b190dfa454c43187f7236e112c0ee836506d614d429f85371e82232c4e687e8919731ac18b8bc48fd307ac8a9886b0e66218c3ac90311196224ca4c8dd9079a31542c08d6528421fa27a0c2c91d360aa42fa93131e8143be75281e72c0a377435790d5856a433e3d392dea19b319c0f3960511d6025c03d837700b923ae31a899f112623b44758ccd169a17d4a218cc8982b42cc60a86c31b7e33141948ceaa19731a418b8bc2982b42cc6df8c15198e284466a4c158d86454c4318861182a43269ce8cc0a1671b0c8d793db06ca595441487b713f642ca861d15310c61edc08d84e51bce10b41b295b92167106c857cceb19aa455c67050ad855223d2855c1e706e6230a854c6f50a4e49d2845cb2700262d1a692c62b1a492d4e13f8be0839b17d475d8f4b039a078ca174b3985022f0a58ccb53169a2c6459c8317201d31566668bbd18a93d3e2fa8f4e9f9b0ca47e6489183ea22421b8c3710ff93d065dc8e2d1e81049618a8319162d04560928115112531fe3108c7f062a1272107c20f216d33d62fc8cf4a1133af40ec928a975f17e488340158d8656e48b088630d6a166c70d834506524584431921f13d21b0cadc917d008e166c30f8c67093a00547cd81d9175d41f683e81d906522f0283ec329169941d62918d1ea0bf31cc7694bcf8c4618745e74c55979e3154311900e843f3b4cad68623179d03ce5db8ed2802b458443087af10c64d4c36186b50556534c8de821f2c520b540798014a0bb188424e4e4b9d4a18d42e086af11012ec67258925062a2ec2829c5230939413618c8a829103506c44050479d4a410eb0288eca07f4aa454e503b862a2a5281cc31914f9255e3178bba9187255c46192df0d5e411a2bfc4c50afd111638f84449edf036c7b74e8b8192561242fc0d110bd1f763ee8ef11d1540de2fa94069e8f17fc7a3454b9de2152a75dc5f51d7540ce391964880433bc401040b58b5a02d21f3c60107cd40c601791de90bb020c42e4fa18d6a3e82810c2e12ca5234e36b88d2a03f1adc289501b8dfa46c2808c62b2875403e2909010906703c441947518be61d42408c6211021144635b85109047065cb0a420d832e208a039c20d00e5403638f95aaa0131894aab500785664e6a802c5252869400e292937091b73a9446d48c39d4a230a41ac83502453fd62918c389b5f36bc26284c3159d2aae555831715053fce5478317156d3fc69508aac98cf23bc5e0831718cd23be18c8315175d0a262cd82888fbb3bc43ee4289889623bc1444c739fae2f3418b8c729faf0c6418a8bba88f711ec9f68329157911ee2d886fd06322a14945847b15053f565648319151d3f4e19492a29f9f320c18a8cca9f9b321418a8ccc9f970c5455b4fc38dae1abc7e187fc9f93358c4fd8523277d2c2e1c383db018626cc5854fb99a222492775cfb91ec51a0634085251dd511be35a859b1ca211bc2674fc783ae45f27e1c3950bdd3f0628d8aee9f7f148c6274fbd910a24a27dcd25f1ed93ede28f8af29bdb0dd41b68dec9c771ad42898ed30eb61a4436086c30b6630ea534ce3b14d1) (q (ReplayFast.packedGroup 6 0x454c430916b0fd231bc18f8f0519ea445202ec4db023250bc02e86b10d4a1abc07988ce823f454c43188290df604642cd85b3240a0d940eb942f0d621a9435784db01e60174467808d011202cc404826080bb025c03d805c81e70e2c25883630a060f72010c6211cd9002e310811f0016076c25e8021063a055c139828914d603cc24e4289863241342608a8484e70484ae4402183b6002c361811f0dc6218c9a9802105ca36c418c9235093a14946e6402182ae002c25e81211bce008446189f082af076c00584bd0d86047c371886302ae0abc18e8273043e0a246a04273905209ca18ec52f023221bc5e98188855f048462a852d2775055e9b78157149e0b94a2c8a4c82af12f436186e310c61ad409081571e52166c29b917e82af12f43618157077e02ba0edc00b055e13040ed86c30dc621a43938293178e18d40f38ae914de47fca218ae4855f076c36186e310d21c9c1498bc7215618d40f382ae8527046487741db801612f4361811f0dc6218c41481db1b2e0a4c1b3831d04e61b0c371886122d6504456d431d82420c7462a83bf83ae39521b3c29303b6002c361811f0dc621848b5886326a604645f68fc502ca534c1a284c12822324a1a2d41119090a4e00584bd0d860a4c28c8345077e3ca21a2c00b05261bf40ed84bd0d86047c371886d0e9204640ab8e5106ca10b452688651a19076e117800b097a047c3198345215227ac5068aa303b60c5482e41db8d861b8c431882903b609ce26095a915c5076e36186e310c6487c43086b50c4222bc5678ad514da2b442cd8e5122fe076c22883d106ce09cc2674345801612f436182930a320d149d683bfa6d239440909454868b002c14985250df212f4361811f0dc621b43a4886326a604640ab859b1ca245fc1b281d7085a4d8c6e64293801612f436186e310c60a4c794861f0b3645fc0eb8daf047b1ad409090ad04790a4e00584bd0d86047c3718863105204640ab861f0b3639447698365062a10b4b078dcc82af1b0c02d8a4e8017047c1df815700161b0c371886d0e920a4c96790bb14f10a4e9678a9081e71c7c28c8aa30dea4632005c0f3053e002a10fcbd9209a3b4a079c3bf043e03cc0ab86c31a8256e4844917c82af0efc10f811f02ae0a4c77586c30dc6218c9a9863510da1d240f393630fee0d140d58aac868b18d40f386c30dc621a439382af95b629b4a2191ff15ad0a4e5e38157801603cc0ab83bf043e3baa0abc5190e3e482418f8ea91d8e055c14940f3877e087c079834484e70abc13943bf8016046429781891c3e177408f86c30dc6218c9a9800b023214bc0c4816529a6087c4308453179245f40eb942f13d60aa423783be88a7047c36186e310c64d4c00581190a5e06240b294d30c42087c76986e310c245ac4f58929089f3f3465843bfa59e32120d5c1e703550a265369459150507768be81d726c503ce36186e310c2218c35a861f093a4a8c1448ff0808f1bf4432400b843e1b0c02380f326d22b1c9b486c30dc6218c3fb800b03ce4a8c7f881ab91b646da079c047043e1b0c08f86e310da1d2407981ab0c4212747dc8f9b2062077436186e310c64d4c45a85ff1e7a0c7ca0d8681112644541d68dd8835703cc08f86fb0dfa2ec418c83150d861b8c430916b264a2ed2079c11921de011e10f811f0d86011c9b7801526d2305423d8ed2802b4dbc3618015115a03ca00ac1190d861b8c43186b50b3645f40eb82c90552005470d844b11de12747cd94592a2a2f52023c21f0d86011c9b481ab068b3e8c82e41ab8c3e3f4c7694047843e1b0c08f86e310c64d4c08c804703560d14a69816503120e2628c905c868b306482e41ab82321b0c371886d0e92187cadc917d1da63ee40eb8f9b2786273416481ab03bb219471541ab86ca116a023c6c3023e1b8c43187b7062a07740238ca3191a32647a2921a808f077408f8315043e1b0c635804715963f32023c6c3023e1b8c431921f045e0c548be95b9008e21843d7811903ae0b2415482d50b361ad470d8345043e113c13983cd056a1abc35883650c66598c40380970ffa0efc0c2855f063e08b4131836307120a6c0d5812b1d2909ce4f4947d10fa09cc24c444f88a6113c63c43bf82321b0c8be81d705920adc3559209063e062431991f70186597497682630cee19b41df41dd823e0c5410f86c30dc621848b581dd023227349e183152b7245f41b281d70592116c7e68acb18d70ca463e4acb8df623e222dc2b50d5e1a9435886332cc6025c3fe845b04c60a6c1ea943e88b71bd4aa1421f823e2b2c36181210a5a138424383651ca254cc22e845b18aa087c2968487063a1cdc2dd95c52229315609084e10f262fb463a88c113ae30569b78c711da52fb629684e102423bc40c7818913ae2f4e024948095971b0c565841b1186002c56581210a323742012d4fd004a0de43e14a099cf22822461c121118507760ee8c8c95972b2c09086c30dc6218c3db89a909ca2f3c5718af922ae2bba5e7c6b50a6e45f2565c6c300b507769928ca280b73bc409086e310c620a44d484e527b62794057836506da016c22e8e511f9200cc47581dc94d73bac24e49f18d861b8c99a86b50c424aa424e852315d923e6219901b124122b660c8e3717d907769b780f2823f077408f88f913e222b436186e310d21c9c2758a6a9503) (ReplayFast.packedGroup 6 0x4942628148824b148c021800b00421b0c0928771124a0c546574125a39e1b0c7e78e6c8087010c29281250d861b8c43187f7001605546a284c10355055629280210016131431a86c30dc621b43a488630fee4d4c0f381ab26c63242092c6c30dc6218c3fb8043001604946a295d71afd049636186e310c245ac3b893251a99010e36186e310c245ac00580432156347c9928d0a8087002c0218d1f1a16349409241499f9e3b4a092cfcf2a2902be6bf901f062a329a021cef10a62046c36180210dc621848b5800b008612140a48125097a473405786a30d521ac422e8bca82931bf46b185231342329a092c925062a329c36186e310c245ac9928c90808718ac6a693251afd0086149800b0086473c665852500423404313812509ae1b0c67b836902323f147698ee52682218c67e882902924d0c1c982290d6258f2092c00b0086473c66580211a0226e44da86c319de1314290915310d221ac39f87330866189c792858113ce199cab1826f032e492a021c00b19b2010c67781250a7e332c26085250dce218c3fb81aa824b002c66c804319de1b0c67b8bed1996017626083288087002c0108d01137226d436184c322a621a4435873f0e66160421989e70c4e3c940cb86670a7609bc925402193d61b0c0058021239e332c67784c506522f1c67b4021801633644f5800b19de1b0c261804322a50056046808904cd002e005801500ba0084024815518061b0c0928ed282af17d47a54125801600540108aa90093135c297811910de0624024815b0452135c42b85512bfe163202ec01500163a3401084d70d861ad44f581dd0dc64cd455481248043008402e829302ae1b0c371886326a618d4436874903ce4d8c430916b28222ae20abcbc700b904960e686211479017636186e310c245ac431882900160054746805d1b2e04940aa849d254656a4a088b0682ab3a34775412580ba00540058e8d0d860084371886122d6218c9a9882902323f140b294d3068a56a44948cb080bb00544f5805d039a1b0c37188631052055a02ec00b002a27ac854871f0c663a3436180210dc621b43a4886122d61884951849d0a321c344e7831f15c10086092829300423bbc02e905c824b0174010905d1dde0054005802100ba135c31086c302aa1b8c310812482ab14bc26b871f0b1e1544a90849c80bb076c0aa86fb001600545e3915f0d861b8c430916b10d21cfc26b805c83bb149c2a8834e83b7055401086c3235e20a49518157ab523e8a0aac11921de002c00a84d713d61bec0108ee5024b218c4148125199a56a467c41498eb2046443780910dfa1bec42b8551079a23142c9412590c245ac434873f00bb18eca058cf10cc1011e28f8ac080430054746800a802b002c00a805d00422aa40238db126d21272023c1212cb6146424e830926dd008602e801500161b0c8e7811f00421b8c4319353008e07345ea923518f9008602e80150016473c08f86c30041047e63384c501e70dac18a8a4280bb002c02e80f3023e4da482e411f8712596a079c05d002a002c36186e310c621a4414872701e6047c56995a915f229cc5e38f4f15fe510c57d411f898a4a8a079c4bd0242374c1b290ab1ca23e8a02ec00b239e0464079805d21de1b0c371886d0e9221843d788631052011c310849d1f36073468d8c7d240a4d444e5405d823243bc07983150d861b8c43188290016047c02e95a9194501768e7805d1a35047e00a84c501e60c5437e86c30016473c63f805d8dc6218c41491cf1ca248141b281d712e20172079c0150016473c08c90ef1f2a1b0c4dd859b0c3e002c8e786c3133e39448bf836502a9011e310905280431b8c0ab88630c42076a00ac00b0d8603cc0108015155205249b481cd043d005607980210016473c00a80470c42073424e852317aa38dc63e40478d860c5418c8125176a2b2c11e8bbc804303cc8b0886d0e92218c9a986c3008e047c31a81e721564d8c9b4802115622b2c5e3915e823f011c00586c3023e05249b48020829304840fe89f0823f011c005916110c61b0c08f8fd31f45047e37e86fb045e1d64268812103fa374c5e78365279a2bbc1e8914107fe1d541db8f1e808f0464877800b239e03cc8b0886d0e92047c0a48d97093a38ac0238f9a8293047c00591cf01e618cc0a4415583ae01720a4d16110da1d2443193530d8618840e6849d0a46346c0ee8c6a823f002c8e780f30d86047c0a48154855f07d46b44155862a1bec22788f91945052618a82af0dae136c2fc839302aa3bb4241942f03be079430b860b0d6604e40a488bc855f3e6465641cd8c42149424e415589b62eba079c6c302aa188407993ab155239b2079c62100161b0c8e7915310c603cc73681db0a463312079c6c302aa002c8e7862101e62c648a988690e4e08f45de9443039a2ee211ec63109b607342ff8bb903ea0bac8434155847a03cc00586c322a621a43938bc71e9e055211ec29301e5076e35a85250b95055e66286210a463b4a079c00b0d8603cc774815719d6148c5db8e6c82af1b0c0ab93ab155200820abc6c3239e41f48be40f38d8603cc9d5802101e6002c7d186c322a6218c8be81d71fa6134411e40f380161b0c8e780f302ae3cfc010415781e6187c00581190d8639b4adc917d0a320d940eb884700b903ce00586c3023e002c26d8b550d86))) (q (ReplayFast.packedGroup 6 0x56fc48843ed87e641aa1dfc3eb20d10e261f98f4c86d73d2419c4367852a163a1b1c0d1036d0d3e8a890b50c1a45121a2cd510a8a35ba196d10321ee1834851432987a22e0a18ec21b17b50bae17f910e85ab1b3c785429f889632246d54293867a58dc19c423dac4a3c92111c369015d087e37a852b2371073629294788357399c3c78fb282ab148c28f8aec824b147c543405d8a3e2aba02dc9ed15a9012637c9375273e0f34a59401386d23312005c00b00262a9402d80130016012428f85251892540461940498026002c02d805d024a012462c41258026002c613862b0d7a3b4c18a8c1680bb016c297883b0026002c61f805b0d7a316402e82231865016e005801300b631846298c270c4e10cc0928c3f239e30cc2628b32824b10cc31384c31665016e005801300b6473c6198c530afe3164781811921de087c5d4862f2571016e005801318a6148c009800b187e1b04005801318a6130c8a988631052016c619841b023627949ed8c590d620d94315934280b7002c0098c5309861b048a988630fee46dc1b2857f18b218c42ff85c70016004c629857f18b2079c10f89190c5e2ea2009c05b0016004c09281cd02aa012476a405b801618840d586bd00b506ae009812502aa01261498048824b08f40e6800b1daa08f40e68155001604940d5829f27ba4ae214fc013053e0552092ca9915361b04092405b80b63b4a11ec1551196004a0e6c1550026002c29f81cd0f26188495c82378a3e2a720aac00b0026055411b8ed50016004c0aa8237047a1494617423d8232004c0058155046e3c4c28c818902ca166c37c86bd0dc645fc431886103ae4d4c16482a908de529c60542378a321be437e86b509c21e4c090848706ca088c55089fb0eb640fa111ce8d17d907f62928e4282ab07f4009800b004218840aa8c25154227ac62d8b2f0c760a1c9ec41558d7a39441b4815483fb004c00584e10a5a048424383651d1a188471d8e8d17da016a0aacc1d062a302a009c00b0026088c28c8f091dae0554504811b03f9088e010800b00b6004c005821f85262e7a0e6d0ab0355004e00580131e123b5c8e7811b1fea1b040aa8de7042612f41b295b91f7d055629193d480b740ec54b40138c424ae4009800b00b605520d5d039152d055654f8aa10afe2a6202dc0130016048402d84d11ba640ec1b28c250d7a394202dc00b20764fb447440138026008631092b88027002c00983150042302c608857f1825008635e805a80273094611857f183a473c60f93ed0986430a005c0210356004c00586c302aa1b8c4319353039a3db43c98fb6839b146408c81cd035b06b40c441cd8a7e149464141558a3e14946728ac92a02332a010c6c30dc64cd4010800b0d6a07347ea821f002618c40d5871f001600840aa81cd1faa1b0c371886d0e9221848b5843f139d087e6018512839b06ac010804909d60c720d5c00b039a2bf4010800b039a3f5436181ab0dc6218c43693530e9212744ab9159065608dc54741ab839a002c0108bcd0c5e06aa0e6c00b002604640e68519108e076c6b181fd8fba53f478d41cd8042002c639811902aa1b0c371886d0e9221ac39988610f5e218c9a9849d12ae4fec15594d322b2272c16a832d06560b4c0b28f5f04d606fc0d7823704460624928879f0a6210c44198db10af90556010800b18e61b0c5e681498c5e3b4a009c013029205520d5cfd50939004e00986c302aa1b8c4319353001614bc08c818902ca534c65781550d861b8c43193530232004c297818902ca534c43780910eae008400581fc80270554010800b03562c147ea86c30dc621b43a488610f5e218c9a98ee7039a4f2c2788ab70556534c8ac89cb05a63d7c0788a8f02de004c85d8777271626c20e6cfd50d8607320d5c6c302aa1b8c436874910c64d4c010800b02323f5c0d58caf17ee534c8ac832b02ca08dc7698519031106ae010800b035605520fecbbb11fe2d1a0d5cfd70d864dbc0d58ed303b7149483a41aba6de3f5c08c86c30dc621b43a4886326a61d5c24e8d630426379ca4d836507da12f4048901702ca422ca6988ff177505560058cf700423ba400580210d8606ac0aa8ccb0a4a0ca42608cd900923f540e6c6e3266a407a0aac00b00421b0c27087931d1a0c74023815483571b0c677852320bd05567ea8ed282931b0c00586e310da1d2443087af22d6218c9a98ab70556534c8ac94d51c8e47749ab82d304d6035c20b8784808702340448eaa8043002c01086c302921b8c431804326a618d4436874903ce4d8c55b40438292002c01086c30dc64cd40218f6d160a18ac7e5901e808742ac4648b05008618ac57e8fcb09390526010800b159104962608dad035502be41487f70b661a5c23c404389c204844eb402180421b0c371886326a6010c00581191f8a0594a6980af0c4e27ac65d40af8526010c00580210d861b8c431811910de02449a98fc502ca534c430916b0eb202bc26b81250a4a32bc1b491dd19e21002092d1cf190502be01086c30dc6218c9a98043001604647e2816529a61fdc5f68c831922575c65740438526010c8e7800b00421b0c3719335024a35fc68f862b0a4a02ba092c043239e122436180210dc621843d7886326a608bc00581251a4a18ac2628caf0556534c8ac89cb1d2a26947ec41258a46010c8e7800b0d86) (q (ReplayFast.packedGroup 6 0x1ff4b1f84c300de184c7de823c86e30adc1999683023a4f7c79e831f08de0a8454c8e93230e236c6824333823a1abc35883710b8a1c2c199436785fe003c1498f9127250a4e3918292856f13d400583671bbe042415b86bd08910d9e17f851926d23ddc3918983001e13ac1b3450f8c5e2c8a27ac11d0d621b3215bc11d056e0ad4357800b05fe1e9c79e85c509e71c1c1494443aa1e412208ec443023a23d427988fb09ea3a1cb41846f059251cc7438fa12d0611bc2ed92dd0c6e14d41c384eb0bf210fc8064387ad0611bc1c344f5863e5a0c237934905422a649e78e930c121cec8c388ac89e723ec00544498dc6218c9b78ed31556088c7d8438789ea2a42164cfa1063e0a8440389b5153241148c381d917a1047636e84f305920e1c08e88fb26de2aa4477850f0016149cb4185b7172e2d2c2248b3689eb5a0c7438aa90a21047647d86dd09e60b2418f800b09ea542c08e8ae0870f1bd41c34511947a2a4c13f8ab689eb0a843288a992c7e431a279c4f30592042409088fb0abe0c7c00593df296a3b244e744f391f613cc47a800b11de4dbc27a851089e723ec279484d8bfe4ffa279c2c9024213cc38f8631159e10fc2ff8de089eb4e8c53d84f510992bf613f909295f702dca154a99953244aa574cd511ade486c6cc45b7a6de3e8428a86ff0b6e30043678bda83ab224c0ea890c839f073c1024ae191262432567c6310bfe1e92565c0b727e12ade7d0918715212a667d28d051f4a2a624ddcd6f07a236624dacb2b16d62e7455b8b5c848b0c6412293b521751bae087811d00651b2e14082468a1f002c28794f91f4226d43f493df0d96177c28b86eb0e5e1ebca4a89ba8a1f53e45218b4b166e2e445bb8b6b17360aac1b4850e95933bc4093848506ea0db447580328c27487c2e586b90d1634cc18e8612867b509c08c82ff1bbe0adc19e833910025a02563c4331a3d2ae618a91f0956f1ae472446bf8d7e2492552c62122f12a7e3158627171d1afe35f8ed2953718ac6c94a95952a0c5c53e4a9985022f4254bc20b05a12a466678cfb19e6337422584bf27412a3e28f8af6950b17d4a624a6b9f0a17d47c04a3d948628f24a9c1d90a6d1e5e14c863303ce567c2ff8e1910e6171a2f1c7a90bc6510a365cc95197a32cc6558c870ba3112c25f900489eb2a9c36585d109ea2c3a2e8c3690b3632e464a8ca103ea17b48028797104e122c2e844f58d721684b1487b1292913ce005952f2d061b2c4d88add27461ae4279884d161e2a9c4d88953055607d42d084f50c722c524a9c953197113ce0058b9b172e2cdc2798b4a92a732fc4a99442938b081c95695248dd730d462f86cf86d21baa366cf1d2abd1b2e3668c430d96317a366c6cd0d9e355a3feca6b16ed1d9e9948d1e847b356c6c684bf1a6501be9e7823d1ab601bc699423da79e1ff411e8767138a34ba537c1e3141929ae521806f16d52936313862f165121360058b128b6f07642db92af2bb508f65d68c01047a2fd23b3c2810c72198c425884d243e1d9cb0994431835290e5268b8b16ee12fc5b54a3d97222ddc5ee8b6a941b224c79d49f186e6557a4f6cb0115ba12fc57543c787820f1c20c8f2a847b18e42d0823c93cb3f0457c49d786d2348a404c18f10120622287c6cf0896166c28745118a22333a4e7c9cf136326c456649cfab6e144c3fc89cd95ba2bac1468b009397513c28949c58c521ae428b869d00de355c64a96131ab51e6e35b879a9377355c697961d1b1126d667d8d99196631747308bfa907720ec6cc43879616296c1c34511986a34646878d2f1a52321c4da946905561cec28849b5986a34cc5ed9235190d16de2db8dc50b32367a4d8c3151575269601d95e0933f4d84a8d83d292e33554aeb8d2c85131b7c2ee828909822afa4a9c64f0a2d1b0e34885368d7f1afc3618c309013015440449198a4a31f2488c2772791112615586c90d6e182496e8f2d0e7614d4224937724d923e63158608888b39ac22248ef9f42002c7438d991a52365462e8cfb17f6190c29286cd06323a82474c6b72b4515f62be8a9291b7002c6818c29115a18ec364925c9193060c40948c5862a172c30487c70e764d8a461cf710c7a3d8a45ac369257a583a403c80717f522be6818315197922b60058d0318522f441858c76900f366c7248cfa8fd3201c3f44379a976194a1b8c37906e1211e18f90d8907732cc10d8bfa86bb0d748cf94389067254c23383d29013063c04e80b723ed201e18b831918ed1ff669a806f1ab91fa65df831517a10c76699831d190d1e7e8df8d2a8f0b1bd483b47718c4e18ac6cd44718a2a37d46f586ff08e11d5600f8031011e243497646e58d921c4cb2b888685130a2418c8a928d0318ec69a4677ab5e098a336d0971271198627384810c2f1c2437745dda09a2af22edd4731d4116061e983490e164d149ca83da8afb0c64566453f8c4a51ba29dcd890a7a355a29bc6b72335140e4e389e3146612fc50244e187160f1a119c23320b1135e313862b0c5e2fe2268c7070679130e6038da3197e363c63288a11a69126635286b10dc90986aa18260890f048c0ef81e5181111ee18b87d1299d11be2ed8aba88b70e5424144539bba079c357906088a34ba44e28032804b22c4012444fa9ce0c92218d3cd0132495c901936485171c7414544178602) (ReplayFast.packedGroup 6 0x314e0f3811c8bef1b442fb927a986748140eb960a909f213ca084c318d62474a617cbe904fe2e02613c62126e927b66d789ec984b18c415b490180ce021c20692c286af03d41ab890090130e34241442d8a62379ca32842d08ba2022611c8550015306678b84f71de9272e31289ca9443112c5104c158d72586a1fcc36925f5093635b862f10521d5c2e58fb507f20932609c3150a29302e0ec8b368b130c7c04c425fab22097c2c44413a4de494c24b84132baa4912604c03d00ea54f4068901497f3136c70f4b53816e0a9a12ec25d05412ce659c8b1d169e0a0c5ba4b3996a62ce466d424584fe09125fbc53109092fb635b86b916c92d4e1438b5297bb107c32b45878856161a57ed067082641ba336d4ed011a24244e1893915fa19b452f4bd3811a4a7c52f467ba3d2015c0f18371105d0a4633d8290979f079c4164b33a3d22ccc41642bb85761e9a0dfc1bf04e2494208ac373022a16fa5e6c6352a110dc635686a70b4e0dc24acc53912b10dc636d87ad06e200ca15dc2050575171631a85a903c2171215dc6db0575173e36285ce929f4904a75856884033aec10085f50726511499989310f4d0e0631885ff129e0e04a918c969797168469b4bb98c5218f45dc46f18c021bc25e4c629177339bca124bb78ca258fc86b4bb1aad229fcb11411baa02046a5d7c6b72cb12e7e44693248ea71d4c0ef890c96671b5438c93830dde052c51e4b2f89de479251ec2b314792c6629e86c725b911c635b847096171c6430186ec85770aeca944aff94b60f5a56dd47f0e292b1e2918d88956f20c447546cf8d6e14943674a918c7a3afa541c5230a4a2f52510c6b7144129fe09f860b120a080495348a78dea229a1a7c55f069d28f68fe82ec939f030c32c49cd8a4a33120d5ce571c59046e26f93db0236473c1ba81aa82d714bc0b549b58e420cf249ec72306791d9e7a1876690ab017442a895702320cf4b00870904b64ebc49e832490ab16c44ab805d02320bfc19e88550e12014a4d0ccb5062e2ff24a9c62d12a5260e47d8edb1bbd255e4ab800a92e32aa4361495788d2255a4acc53d15bd255e46d81d70c564cec43188290b720da435e92630b362b62326c64d07224d324a1c2770d05245608682d29223186c37d886110da45ac3a4871312220caa47ad60b001523be76286e691d70da423c48dbac16017400548b18a4a2a0a456c109015d21be1c992aa906714ac419481d803a23aa2f7c71f0bdd10d60f38e4a87cf0f9c21a48078d6224522f4c5f50bd11b7618a96708aef17d47ac455388be154a268c6b912b1113e0cd945285b30c54b10429781b257e2111c6fd0aed080e292901080bb538c36e811d05b2365c99d88630d7a017423482ff1bbe23ec08482b504064da402884d104ee0a5ca0f892104462b1a14bcaff0afe2b6a028c0512a11080e47d82b505fe11a408e82d91b2e539c02e800f1306113c1018d8b04ee0a5c05d82d92676218c3fb94e70d7a047436f82ff001e23ec275844f25e220740d486b10d4a1abc2c684b51c8e05842179287074a2484b3e90f320e217344b8468385fe260a16cc05d29ca0a6439086330d06538c16c90351bbd1ff68fd937b145d1cbe14c8f968dbb539c36e805d29c64cec434873f023a1cbc5838af9137e2c12397c11d0532250c16c81cb103229d45508ab31dfa3c142fc8b028dbb11a4391833d023a350499d88630fee003c2758ddf11f60c9408481a9034a556c7a846c38d863b4a02ed4e700b91b361b485b8866710fc199405d80321b7c6ef811900b917be21f85272b4906ae0d5886e86e3050c8fa405180a20dc22efc62f0c422f32220c62708810456356811525b1110669884c11ab10a8e73884410545176e96f83b320c116de30e941e872b114401986b1072a12ea288c56729e610ac34142f985f2260a287c13f02b913d62918dee899717d4a0244c3a092418c10590b6889318bc58d4371845a19da08ec11d06e20e1e17f8a8086e3047454082f50015047608e92c529420bfc00540c18d5e169c2d480c08667134c819411dac16047215bc71f213108f67ea925f22b9047603786df00b901be00c800a80bb01bc08e800b0d7a08f499d88610f5e0adc02e8a9506660dc472382ab0dae0e4c46e8ea305a218dc29a812b03de12ec35685ee86674cec431882908d22aac199857f06ce2ed2199c3691f69017615b933b10c620a435e862b1da6017419982371daa3b5c39184ca86671af47698519267621843d7886326a620a49368e471e0a0aac46e82d102ca18dc29a81ef13aa04940ec8fb522fe0d942cb92b72b3a3dc202ec05d2b6229fc22f85510e46134c26592af26fe3dc215bd33b10c21af47d882b726de3b4a11eca69047a11a475e42b798ea2acc6a089a1154108f635e8ed303bb18ac287411d80de002c08e8333056e077411e837125723b547828f7086e32a547828ab4847b08f460141dd8d7a1b8c434872710c601bc005811d06660adc35a82c903ba172c54a8ff311222ad2199ca6b11f507769b495b309a60772164c62112ad0ade75e8a692572293411ecf3d11f5047609088b12cb501be15b806f09ea04742378fa11d0e5a0c2ef872f1bbe0d9c08489cc823b5a0c2378e871f4251cc96e853505924e4c1c3406fa8e60adc237811d06665a0c1b88ddf06ce29ac79e8109279e)))) (q (q (ReplayFast.packedGroup 6 0x37c82d80dd1dfe019c01b906b09aa415c135816d041a0a5a26ac05520d2037c06e8eff006e41ac26a853b04aa07142dd90708a773bfc77d89a52079135601b906b0812031c3a2874f24a619249c48437041b172432d95e283f3037c82d803720d6102406380b9041a10dc7b7865b20e241cc51d91cb03f2175c3aa420da026037477f803720d6031c10680df20b602e4135905707b600c411640e18a76135483483590f2e3d3406f80e08f2f41bc29d84d520d20d643cb8eff01c6038682d826f01c11e5e01b906b202620943a5860f07e641941cd8f8b20d91d4e1f48f4c89ab00dc83583e309a914ee01b906b20de102429d8f4d01ba037c82d860d1dfe404c01b906b018e083603087ef0fda4bf4106800300e9183601b906b018e10dc7b7865b20e641c42ec95e28a7700dc83583f309ab4194242c39d20e1119e1ce9064862700dc1f4906a83c30fa483441db81ba0e220a7c3e320d1039e0a78f9c81cb5974aee85d31cd503868e59072819b26cc7ed40938ec241b201bc0c701ce03940708f4d20263bfc01b95f5019a1d1c971905b1d16024c82b822f141506ae2858228819b1d1c971905b019a40f20c6c6b70c4a145a02bc2a1060642da009c057031a3e6c0d594f9002609fc99d886d0e924d5c26a41ab8026015c0c68f9b04fe1bf40ed81d72c6a3c2419587c726a606aa0edc01300ae06347cd827f03b613546f181810f964d5a0d5c057031a004c0ed923509a9015e0d58e2b00263e6c14080570dbe1be40f0805d10c621a40eb87570e7e0fd433341ab80ae1b7c68886f50026146400b8f3903c2218c4148f9b2b2a076a02bd4f926d21c7419e4049860224ba009c0131506015c78485191a221bd49b481ab0e3a46e479c95bd1c56076c74086c90c763e6c18084871f7a24bc232921f1c5a4bcc02440578a32344437a81ab0e3a46e479c95bd00ae38aa0d5d4f9035634449b485190df23a0462994e72ad2547c79c81d703be044c9c588a71c5906ae42a8c531e71004e0d5801283c34ceca7c40138026002ca7c401380262a0a0d5d2c526d1004e68883130025063629189cc80273e6c71580131e7218d40c68f09035648ec9308e2c8357063478486c91f3638ac9b486fd03561214a4641ab80263ce40f485191d021e9a0c6c0131e7214649b48e8105661b540f4818d02ee07840d58ae083d31804a8841e183c207a4570418d8daa119c0f0818d06c22432233c53b0c02544423395648a7700740d5c0971799004e715801300af146474093692c6a015c0eb81aa89ab148c48c40578daa58d4a0e82b300ae1d4a242c5352926148c37c86fd182a3312009cf091c563e6c36486f9090a221444488290e7e148c0ed863b13f6198c1438012890b38ac49481da887b1b24aa7431395064da428c95bd0d56292215ed24d13ed087e2988127090901de03b8cb882d70f4444b4077862633fc52b8b9702d6075c5878077180207646ca87dd018234bc9b686b91b421494724407782d6075c5cb831319fe0c5410f8d950d6e18ac15e87c7110a4d5c43282771b424d6c31980771cd236245639325118a355c7ae8c5e857b087c6ca862b0d6e2e5c1898cff062a172c56380771b420a1c43287cb0e7e58fc331421f961e05ac0eb8b97062633fc18a8a570fba0304697936d0d723684143952f290d05ae5878b97062633fc18a816b043e01dc6d08287057a14ec85594891a5d0af61898cff062a2e5c0b5821f00ee368443287c7105236549028d9e843f05ac5cb831319fe0c546c4843d1b421c9443287c70fee087c5d78d94843f295c31a81e721562a0410f80c11a5e35d487782bd260110f60b58a57208636543158d9502d60c4c67f831514ae367c2cd843d1a5e049c5fb8365158e1e6a21ecd95062633fc18a900282d72e5c1898cff180227dc13f87c70eae378c6cf407782d618cc38f83130f6a01da0b5cb0f02d63b3493c416b887a1c7c334816a887b1c7c319807780ee135214dce932b3101de189829b01860c8403b9279161d01de21e871f0e0a02642118076853742a438f8633161e14bc3cb8a57053606a43064797aa1a1c32306c71f161e10fc4ee4313862632e22edd0470f2d0c4e1898b0e8a771ae48558d2e862714ec1898c9718be295c0f384350bb617fc3648da1191a189cb1f91a4822b17fc08a4313992e0c4c6d08d951b3e187c62f8b970c0a58fc32886c912524b5c44482090e7e28a484743138fce11a46978d9f1b2a325c62f82ab0a761c843198cc30f76221c36487150e262c3c3068785062613dc6ba47e788d234bc6ca8d9f0c3e14ec65a8da1053218cc66187e7107e21f4a3e82170c6e09949408091087e4a3c56383fe99871d6cad44cb59b2a196c65a84691b3e1d6c69795a91b2932d66cf883f2c7e51f2656c6c9133514ee587893d1b12300464b8c5f1b3e32e4450830b1a5e1cec8e7888d0a762b6a64bd2c5161d324692a94e6991b10bc21990331b11176e06085da9913438c86d848b21c1320e97e882498ff14f498e938c8217042c0b74a25883a289263cc6ad0d5e041a638c77301124a92637c78124b21e0c94c80f12b0205bc24484f10abd31ae1f48f6887eb1bf41fa4c31821204ac0ae4661824230c43304c618e36459a62ac6292849257e0a58f14908f0c0c423450f8606257a26ec4dd0a1d033e36480cf05a1) (q (ReplayFast.packedGroup 6 0x2b6949905a8023494c937837f002204ca000d06b2026000483780e520ca3bfc08c80e91e9a0026412874b0c1e06c2000c0e520ca037c836906b00023e740a38eff01aa404c0cb8f8b0fbe00243c1848b25fa419c4129587073a3d3481e8801294900267c5860f001202b2000d06b01be41b4072906501ba000477f40dda0d60394832839f20ce03748094001815a03540ce800108261fc2072c0df20da41ac072906f202603fc7ce814725fe3bfa07fc19701b210242b8848d01fe153c27881031fb603c43e6410381ee040c0bd81a120c5040e0c1838881ff036432587872c310396809836501be03947ce81a7028e0f0c21384ad0acd039683580e5017103e67a680e9800a204a072c19520d6037c836822707e63d340c18c6f1fb50386038816081bf175c26a80de80f33bfc97e882500f23d34a5288012ba5037e0a58f9d202641ac0a98eff080e03640028e6320ca00f4a9e834110ce1d143a3926f07e63d3406f88c91fb5037e42f84930936018404180f10872124415685a30f21037606c857508261dfcb0c40b9800a0fcc05bc8131e9902ce0a38efe809f20943a5860f009e122c83790130af653747ed83e902e1013e0048645098e01062bd901280770e9477f403783ee2092002c20d1e9a037477f806101be416c002906f2026065c01b906b0aea0104204803b018e02dc0599057009e095477d8eb10e8a1d2c3a7860f0c9238c40db876d1fb609f43c440b380c2065c2ba8409010a09ac069967f052e183c97e81b7050e3ac2027c03b03a208aa020c4f1062600dc835800520de102401d80c7202615d40209063032e4084244854f0c961e1c0d94041806e41ac002906f202615d406e8eff018e3e74b0c87830efe4bf42098c090172119c8334005807600dc0638005202602cc0209065009e3bfc60487450e9606e430780e101ca3f6a070c04120ca00dc070803b20d6040c711814e81c30104832803720d6076c0708fdb0082419401d8005202602cc01b80c71dfe30243a2874b0372183c072c1b30ad62b2c83184f1204205bc0788f9c81c30104832803b000a404c059803720d6031c0278eff00c230241f992fd1e9a037c072809520b64c7c528905720d21014b3f404f836a01060708eff00820ed4836404181c23bfc06e8f4d006e41ac027804106a60782027c03720d6404c01d8005016615ec0708eff01ba3d34071905b009e2162059c19520c640847ce404181ba3d3401d86a50d6202cc7328041007e40f47be80f92a75038603880ff02c200ec03890130736419c07480df20b6018407f8f9d032a00dc8358407018e038497e967f2cba415a070c071007600dc83580c700ea14ec01c80e081ff00ec00280b701fe0acc0a2404f807608bc1208235207a415c0e3822a800b00dc8358489009e419415f8eff2a7a1d14929926f1e62419c25084ad20da3e740029062857f013c0dac3ed20c902e677f88251d623d3406f94a4815b1214833404f806e41ac027906d076a3bfc05c9012809f418c05684bd00761a9435880b3009e06d425b83510f5a480a0dac1b5007502b6831803b1dfe02b47ce81b585c2480a056c03720d6404c0ca800525321e0c1134005a0260654244803720d6031ca0c8563059a001418f8327015905c6afd906881c30afc7be40b989421d5483340ad8af64e3cafa403b806e41ac07080b9007639942058407080a41cc8339069094a12ac520403b817205c47a680ad20ca01541d3906d036a3bfc809803720d615ec06f905b01c2399401d92110cb6197c83990710fc20d542e9403b817212240569065202606d477f80e1006e41ac0598e65000a00e401d8f7d207a0d8c833885f1f3a12bc253835686c702e424480ad20ca05c47a6901301be06d477f80e1018e12b41ce8f9d294a06547c740b9806e0e9c0709063017202dca3888530a4e16543918320815b0e9c83681b51dfe05c47a69013006e41ac2bd80df20b603841b280e518121d2c3a7860f0c923dbc1f1907320d20d6430680ad06c60c9c8318837252220ac2ec83ca82e305c407041b5806e41ac06e8f4d036a12561f99064836b06d41cf9066836b03747a680812026038c82d83a720da038401b906b018e0fb483283e920d20d4cabd95fb09e23f6c0c981b51f3e05bc7be80f107ed06d620380670af61df43bc81b90c9212543bf928d04fa06d22bcc48f07ef051c7ce43ed81ba3d3401b83ec874f03841d38f4d02e300dc83583e920d20fcc9fb906481d33d3477f803720d6320c3aa80e90eee1e0c13b83f320ca05c40d8d4dd07d23f6cabe906882e300dc83580c71cc615ac2bc8acb09e20fa41fb90690a163f6c0c981b12b3205c23aac4890946217c7ce43a781c20e9c072906509ab0ecc83840e581be416c06e8eff006e41ac8338407018e00f4838886700ea17243a2874f25fa1924072865b0cbe1f8483940e5806e41ac9298f310912404c06f905b080e019c0638e6507c610dc834856b287a3f6c0418193208259fc83980e520ad038626a80e08baf419c1d3c3a720e1135601b906b20de15d480940e181c20c4e7a6820d841a0c4c834420d806e41ac05c83f327ce41920fcc3b720e105b63a2882481c30384833806720de00dc83580df20b6404c0fc9069010e05b4839826f0cbe0a5a0b6d069006e41ac83783e320ca41a40439013032e) (ReplayFast.packedGroup 6 0x3347a640a381a641ac83680a320de108c2858e1520ca00047be80df1f3a03b43dc876324a6407405b40df814606ac83740a381a641ac83683cd0ae2404c0cb80a301b206cc3bf87870c921db406f83da81a7032c837841920da404c1ed80a38ae600047be833f06a60d64832906708e6122c05140cb8a16068cafd80b9805e47da020d013008241bc004906d015b02b40d380b88083010483680cb032e15cc00481b307621e0c83292bf0eea0e9483340419dfe0324006d06d00023df477f8039008201d43a2925301a641943ba800d20cd037e9299069084210948339073091618f47d440d380823bfc836906b00023df401c80750e8a494c2b8840924221214833848b02fa0e141a585ce808300047be8eff007201d43a29253008241b4832877520ce00fe1d190708013037c77f80d300023df401f80ef1fb641ac1f4906906a657ec8378009202500fe0008f7d007e037c77f87651049037e0fc80d3892a41aa066c00510e6023c1a984871ccd00262ba80088173001445140b7a356419a056c001097a0572033c7750fa61ee202cc48b092e039c836400d890a003201dc1a701be3e72008c14f20d50036832906b07c64ce48344001800200347ce814700b23bfa000c005007600044098f4d0e96183c0068f9d0ad6404ca6e885b1fb5003609580671dfe0044833800d20ca00ec1d280ac80cf019c07040ad817241aa02cc03b01f1013e1f1906a806f00f4afa4011801a419401d800510263d341df80050076204c7a6837d00ce41b4000856b006e3e74247801115fa404c027959b1fb5013eb3994dc806f019c836800d20ca00ec0a38eff104a1d14929877520de03f407a40118076019c836800d20ca00042b5848f0fe61f5c8d086472b023f6c07b8e2320de06742a784f102fd00360338001001a149c2429067002241a41ec93e90b19004601d800510e63d34000806720da15ac20680111dfe051c7ce901301960392008c03b000a00344398f4d00ce41b40008037091641bc07f858520d50036033906d007600042b5848520ce003483582211e9a0044834804f1dfe209401b874b0916123c307906f1f3a069c80994dd0199013e00683b120d50046006957720d50036242906700ce41b401d8005080e00343f787ed25fa204c7a688251dfe051c7ce9013091e0654008400d890a419c02780d300ce41b42178059000215ac0068eff016e03fc7a69069104a0dec3a583c90c1e19142dd88db0992122c83795fb01d23f6a006c48520ce019c8368407085e00042b581471f3a3dd48098595091e00340ca80d9251a1c7c008877f241e09f405640d38076001406940ff816e1d4a07cc82501f1013e01d8005009e034e1a9906910e61d4a027c46b20ce07e477f806720da02dc0278f4c816f001401d881280cf13ac000403b800215ac01d8f4d0306404c7ed819300ce419405b906b01b206cc3c192fd2a7a3bfc069815320d9034e000803b1e9a019c83280b720d6404c0c18fdb032615ac06c81b30f064bf4a9e8eff257e034c07f90670af23cc207fd1ab029d034e0339065016e41ac01d8f4d2026060c7ed8193000215ac06c81b30f064bf4a9e8eff0f024964278957f07ed02de033906500763d3480981831fb6064c000856b01ba3bfc01e807181a249ca033c03b1e9a404c0c18fdb03260004033839900e202ce1d88efe80e315ac06881b30f06183c97e80712b0e40f2038d4bd1cca532412a825f20b6415c57e80d280cf00ec7a6901303063f6c0c98083000215ac83580d903661e0c3c392fd0c9201c48338067080e1f040598eff1d62561c21b827b207a200482d40b3a0d601c48338407202600042b580d902a603fc836407180e20e7c77f407180763d3480981831fb6064c000856b20d603640d9878325fa01c47589587207a20041ce94a4807700042b5803b20ca02cc77f9013016e41ac004c0c9104a00243a5906f0c1e17aa05bc0b71fb6404c0598eff007641940818133875a41b2081c08b000a20943a3874b25c6183c7c5906f20c61074394829520ae3a2c82d40b781220004297931a8167404c05b906b000200ec83280b302a641b42b5839f20ce101c07fc3f701cb0654b0c848f00221dfa05bc03b0762419201dc03b0167032c809403b800200ec83680b31f3a054c2b58eff2026586464187828167039401dc03b1f3a02dc05980f59fb600042b588250e96183c074d4dd202502de01d8f9d01ea067c80983eb20d2051c77f92ff06be41ba01dc4bd0076123c833812b07e641ac1d28160807703a43eb80b707e6419c83583eb20d246ac278803b1fb606643d9403b94a241bc80992ff007503a6000856b0c1e037eb0c9012816f0d041c1837f1f76172420a90692bbe41ca000c119000a204c00080b71dfe03761de9070816f3d340408001016e106406e9065000a018441280c90e8a4bf4929907107720e8c83690670eea41bc22386710cf219d4334905b20e609bc20a92c30fe606442448510816f02dc06f80e5829641b206fc0dd20ca41a406f83eb1e99037e00080dd20ca001405b81471dfe022480992ff20de10740d380c4816f41a400080051f3a41c41dc83a3077a41b48338eff091e037c01b80b681bf0374832803d07d63d340c190131fb60fecafa40dd800201061d79070800341ac06f906d0082039483281f90001))) (q (ReplayFast.packedGroup 6 0xd945cd8b9d0c7216845c1804d06521134408809114f61ea40b2883f0ff211e40848186809f571c08e800517362e7402080090dae132ca0791ff0b4a3aec1b78703005a117c5c18577107a1e745c54005800a00242bb9538805b226c5864005805a571c002402d8012013c328802c809f003400482a127d6195c0dd8f0e805b435c793821120a90036ae3811d0012544479090610c6a0d941bb83730b4a01dc102800d005a10d433b404daa5e2e6c5ce83290c7237cc308402d812254bc10b82511dfa2e6c5ce8b6b27ea1494421872d07fe10041e683290866215c5c5400d8c6a5444a844009ab8e002408e800d005a01060468089008218d41334041811202347388231127100b6004802d00820ddc1b78151119d0106004802d02a23a6a01fc5c30d5e23ea016c009005a45942e1402dab8e002408e802d1d7601dc000800d073e1944020402d801201ec26d802d07620e7c01f820109060b0a01fc00900f600b4acb82bb040d00b62e184cb0b520dc4103400d801221349b6839f06ee0ed43578f0d001a34f4449400d801221341da936d073e3c34318811d2b8e0234044826712720534a81400980963aec004800d004f02f432c400d804e00340268a6e8013009c006804d14de009c31880bf009a022c04780bb017a136c016839f074a376433e86ad0d4e1a84384836102ce50c49c08008805b136c31880bf005a19f41d88dd90d5a3c348f188ba805b136c05e80bb011e022c380870902ce12cc98c88ba804f012c75d95c7005a009c1b7800d0e6d009e0258ebb2b8e009c025802d83ce3d74374831f00de19b2013c4db001a013444985bf0e0e1c2c01383a50e6e4dac1e386e10aa2163a013c00d09b60f041c58736801b571c0258ebb001a00fc02c8071076a0e7c0268061076204e403e92b12aa21a94013865121061944005804b03ce399c0274027827200bc013802d08463854afd806680e301341cf83b500c2002c03b40678dd65412030c027005a24c2027d63f009e0fa47bd4059809a015617f803a809f42148a685cd22610106911910e807f00bc013802d009a390400683b5073e0dcc1d884632b8e04e403e91e32562554435286bb0a6a04e42de8463004e00fc160810703ce068c733874d2c02002c2be968327be013a006c00d007f013401dc02f004e00b4441400d89b60bd409c8463007612d429a8041074a0e3c017802d00963aec02695c7007e18c46ec95310d5e1c24390871f2b960b0400580131bba003403b94310d8a40c49ef857d009f2b74022c6b925b900fe0f3804b1d76571c01f403b80963aecae386a123a216fc31a82ff0016097401d404188c6012c75d95c702a204e48f195511e1a1a948e88ddd007f0bfc150800b00772a645db4009871612a445d813900660724004403998423394a218ce6801b02ec0d18c79006500262d49668800b0474b1f4001a02600e4835800d20d222e401d9067007200148358575032e00047be839f00123bfa01dc039000a41ac0cb800d20d20d1c01f9065007641b4245817d0fae183c113403f801a41a401c804e807700e4002906b0aea03640cb83b5076601e47794039800a065c006906900023df401c9065008a00fc01d83bb07423bfc83380d100ea4bf4480403b801a41a401c9065000a00047be906d00aa3f6c02084f1045200ea020c00d20d2021c01c9065000a103c0cb803f20da00dc77f80011efa11cc2b98059100a01042634059801a41a4043803920ca00142078197007e00dc77f88170082208a02ac0ef09ee1ee491e8f9e80830e941dd9067091641b201fc041000a00fc833848b0125010605080411dfe00047be803920ca01140069069000a103c03a87450e96494c32287f320ce0e8483685731c6501060069069007241941a1800500023df41d283bb20ce38348364039826600140cb80011efa15cc0598009807201c2002c00d20d20024206840520ce41ac002839920c90016837800d20d200240008f7d00823bfc201800507d60f3c7a6908d01123f6c0d180c4808300348348009081a419c20283a520d500ee000815c80130024831403780c2034493e803680130044000816301ba0044836906f001a41a40008f7d000a41ac004857b1e9a02243b9907300763bfc01c83e32bea484483287450cbe01543cc905b013a396c400822f20ae40f40de94d8807741ac006906903f222e2008c4d50ec24194008800d801a3d340338008801b404c033906b01b200342118058801b019c83590130082419400680011efa028c01d84890942128c8338f9d080e1fcc8d194de8077028c006800100763bfc40c80ad0b06032c0c440ad80763bfc40c80a3000250f40c4852b0ac206a4831403b8146404c0008f7d007615aca1e876b1fb500ee033906b00824194a9e874b0c1e028c80980d9011e001401d80c48147404c033906b01b2016683781970aea06cc0209065001a1e0c97e953d1dfe01641d4906680b30104832878325fa54f477f92bf20de016479840678ec20032020c4d5001b00340208067073e4192033c04106b210840518fdb015a41bc0cd80011efa03bc83687b90ec606e40854041815a41bc836906700023df40518fdb01de01047a68067019a4192006c0ad20de3bfc00680d1202502b605b9065202600047be906d01463f6c0778193245602b483540b78082) (q (ReplayFast.packedGroup 6 0x3f6009841b2b6103d619380f5195603f46518c53176a03cc31792b90026106c55840fd81ea32ac99d88631052582c0eb80f9a40a329a07ac2f701ea58d40eb93d119460bdc36a8b0b1952395c65240f596820bdc36a8b0b19520a1c1938a810c022502077c5f32989038e18194a08047008c07140ed8f5e209a074c0e901c62d02074c4e70c06016618182ee8047329c654863b00b2328c6548c6d050e329c2cd861f28a2198c0eb884b105216cc1b28ab1004656a400840598be60164a628bb5054231b413f831f2189039e0058caa81cb0c0c33040e39952304421e8ca480b30b6c3188059276d038627780df8606464a06ec117025229bc7a340d98b361e6a069c2872b31034630095c6819737bc2179570819351046de85ec801318c415b8008817f1ae475040278c862244aaa931680134e4c2ff8027001218c438f80bf019218c438f80c301a2032ca62953081970f740d480990192535c06540d1819218c438f867f298a273a064c0c9004e253c56740c98192009c00494710ee61c7c91040bfa8e20a3c3a640278c621c7c00480270aae10fc2ff9530804f15643bd85f10ab218c438f874d0d0e038c3ce400981a218c42ff80bf087e00243ce802681a302f405d8568819b295c3218a5e8197161438f91b92481032631885ff017d02de10d82448167188c95c40ad8c5e144a051c20f1e210286048896281270e4c36b84bb09321aa43568450800b00140f180090f4e138439b40458d8e14f4022408f835e53c406d832e811b07d4000408ba12a19b203cd33b10da1d2437d865d1c8d0136afb85cd146e1f62021ce81114d010641681e503be47a415986d51666043c02084ef27a21bbca838a3d06ba1c1c0a3813b00861cf444e833f078653cc5ee879f21ea4434815845522110106380830702a6479a008c041009a0bdc5978cc5166634840088bd5009a010417b8bcf1a362d8c009807880c31894a9b87c710c90136616806129c20134020830100fb2714000407b8c02105a030c0410092013202cc39b0ea101360308d21008217dc68e807b1a3600445ea804d00b101ee0088bd503ce018469080412c721a842fe927a80c330b4020801117aa01ec68d863503ce55bc030407b802633145b18079850e189435b959918f9018668e94e124d101360208c2d255a538418180008083013468d8d23008221543158c2d198a004c030849c809b348c0088c5317a90106691804d198a00445ea804100c201c600989ac809b2b4c15994268083314c68d401180f601c4662807900820bec68f80111a42004c31d82391a3659045b186511d722f22020cc2d1a3e00446908071198a004c31d804906022d8c32894e1138a39dc5e4401180262d8c0088d1b0c5a07640208d2300f21b0a020c071198a0c0458586d500820134616401180e2331403d85fd237630b402494e10412004203dcd230d7a004c3178ed300f30c5c63e4071a89a01c46168c7d0e86086c68f407198fa0c6400980711a4218a403c92b91a4501e60388d2105060c9c117801305ee0a8474789d280e301c45b18319002627cc9c18d1b1a3a01d62cc895280e3348c15e8b6280cf18ec363907e80b333140098c7d062a0164690954d031901665b180591a46582c6168f0518f9018618a8c7c80b358d46628c2d0c661adc009862b118a31f2027cd1d1a4218f40278e471a45013e02781d729ce0c0461689c529c20002027ce571a390136368862f16c653843018e73002600449d48cc480230c14180801080831b44104403f849a218a006c00d1d76001400483070cf6003400082cd00121224045808d00fe02240478f691e32429487d8ffd019209c409f803f1f5a443c0cc80f125f100fe05e800d1d761962006c0050912070c00685c90726055c166803f0116023c87d90f31ffa55e43eb91a1026e3eb417190e4807f00342d280050386055c0048307105d00368fe8005801200149b69349001a00fc0e795d2807f0034002936d0b524d24004803f040a3bf201fc00d2b8e0474002934900ee4db435386ad00120b7401f80bd14be19643218f0e807f00149a4936d0d5a1a9c16e80412b8e047403b8009109a18c41bb803f001a1a843578893028659941788331009a196478786431b1a0c840d48ef8809b00149b686ad00821a840a181fa80830034002936d0b521a8435786ad109a0ddc31893490012081c77e804d2b3e1c8414c80190082224c061843b071e1d3469e84ba80830134004800d000a4db42d49349040e3bf43578299003208ac390959f109a18c41bb803f0d420474ae380412a620314b32918902820752026c009001a00149b685a92692081c77e884d06ee0dbc26d8bc729da224c37594cc808318c4020808d011202ec1928267205e19b2020d36d109a0ddc44986a10d5a04e448f403f887e134c38f803e801b0474ae38005001a4db201fc0bf2b4254c2006c909018229ea002c11d2b8e54bc006800517362e74595804f00ee01042e3870b2b962dac01f83290f521cac5a583171bf900fe08e95c7000a01042e3870b2b962dac29286b90e0e170c2d38b9b173a013c03b8639001a2cac2a98b8b08663a7401f8b5c8083571c08e800517362e7402780770c7216840068b2b00820ddc1b9836f16d6013453d845f023a2e6c818852b112655944288165166e0c445a5404d8a4a) (ReplayFast.packedGroup 6 0x148c2bf8ed312ca177204cca8b0c5e4eb479b92b8802b115caaf965b01320db422b90790e1611f400a87c28133259404c80b1019a0db41b9845720f2133408881c9006604e476f81fb0b5e22a2088d1cf099a065409c81112a4e1414958839f02b506564b280cd06da115c83c894c829b31746c18cad1add03361b98365099a115c05d8e7911763b7c0a680cd0dd2002a0a6c4571d1a50c2066c6d3019a291c50d821d14bd02c64b28469063d0266266896508ae1c0c34f86a70d561bd43828ecf14c24adc51a836d279a02649789203239e39140a688130cee09a4add81cb0161053637a93cd013205340e18325016302c41cf8ba082e3583c34b8170809f0c04027417988c63de2027c71d0de6180c0dc81792c66075c0dd871d009e395c3798601051647944e28e75032a02345b8419582f258cc0eb81bb0e3a013c72b86f30c020a2c8f289c5036e11a40ca898b011a2d920cac08d170905e6b1981d703761c740278e570c7a1bcc3008e7523ca30ec0dc8c4f282e222439f8f24809f58cc027846902f21c7437981b90c0236020bcc1790e3a1bcc30081951a4d013e23481bb0b32075c38e86ef0fd607040dd859902f206dc14581b9009e112c09d41c18ad6004c315853682f306ec38e828b1cea479462089c5011a05e20ddc71d03761bbc352828b0382292456b41c18e3a1bbc35291c6837706ec38e8e7505161bcc3018d550c02352c31281b70dde1aec2928369015e3ef46a941bb836e1c74379828b089658cc301860103ae07046c98a9b0375070614581c10e3a1bcc30081b7131606e46be41c1836e58cc0eb844b0c4a06ea0dcd1e5001e3e440dc41bb86d250dc0b841b98e3a1bcc73a91e50b1a0ef41b541b78e3a1bbc352932e836712fc88241958e3a0c0437786a5058a04244c54159836e065426081b9097a06cc17f88e115b2056446d81d7032a1b049694159897a06cc0dc82ff11c20654260815915a906ce0ca84c102b2002c9628ad500160bd40e381950982002c9628ad8832b06ec00582b3038206cc685933b032a218a0d9c1c1037606cc00541c78b36187cb1392b4838306ec00592c502b22b8a0ddc159037212f417f88e115c606e425e82ff11c2236c0eb8ae70c424b220acc1bb037200242208159097a314c0de8289257106f639182a30d0506ee0bf81b9836e1b7c3b389c7148606e40058c23149e314c08e81eb05ca0154ae0813f21a106e69628dae836f04842348991001506c6962800a82b305640d881b5a58a24f400541b183622a8c0da81b102b212f40db86c11f6e39441b281211ec106de57381b50b36255c37c82c703ae4ad20dac1b1036a147c56f41b583620564260851f15de09cc56841b182b21e4c0ac81b11a82002477541b3a676218c4148c3283631be446d8f6d03ae4b220acc1b102aa004c25e81588363004c25e95590a46004c20d93db1ac61af41b28e51277d06be05e88bd0b0d013613a804c83570c543c5419f86064f420cecef1043d066e35b87a0832f180421a41958c5620a42928369115a4d0a0c9c2870285061e0ef8268826f079cb1a40b78c4602da020c2f70081045e0bc8b5b03262cd40c38b9d026e2e242778303022e2dd40ca8b690a9629e20cac98b1862200a0bcc187173a04dc5c48049238a2e545ba8195171e16642348b69097e05e20cac187232a2e720c3c18716ea04dca548b88830f29e40c38b5b026e473c7098195166a21545c786e710c245ac0cd8b8108be065a0cdc1372a5a2e220cbc11d03ce1b9c4319353165214ac6e08b48832b061c5ad91cf16d204dc70986df12060acc17986db29ce547cab48109022623bc5c086f508be288c68388b703921814328934b173208b494f4187830e2cd40c9d2c514f1061e09b82cd030e12f470991db08ae255c4f88b8e830f1b7c09b83270e4a2e246d48539170229e43c2861b05b22d220bfd2c5119505f628f8eca82f70bf426e41718a4a23aa0b7c5311591050618c814082cf147441c41638b5a276a037cea500dd00a6014881c82c3068471841539412004a0a7c6d70729053637a8430828b46ac2f441438c4e19ca0a0c62916b104fe0f58a6e8277149445a413794f24b14297813b027e2e7409b800a827f1c6c73d813282774b14297813706062e746f281190312059459a8b5b26a6534c5a4413789d625ec53c4133962213b48b495710b1e0ef41bc411787be0c0c96385fb172a39ec5c480d1171e1b4c16680e516d2045c8ee8885025320a4b15411787be1b4c0728b6901a214d429c8b8108be42f41ce8b8f064e0da44234115860658c2087c43309e9042e17b8b3280cf0a1c03340fda91e315a07cd5cd002103d63108ec281d318c408a40e786de261a070c3150c121cec36e94a71c02151c34d81c12322494201dd0bb06324acc3e34023804631b40708cab0076328c42a94e703ae4cec431882901f100ee0708cab023a07ac0858bb5004631b45a0897d05fe00ec5378ca92b82329a070c02318da0124652830116822cbc6088059938a0232011cb41064e03d407e8ca301ce32ac011860300b2038465240599682008c1ef8c8b0c0617242cc80e9002205e425e805881cf03d419386df01cd03f607e810b8c6a314c0f38cab0c0210d4081d51100a2114a07ec0fd16820c9c5da80f304fe18bc95c8cab07ce004407fc6b9230d))))) (q (q (q (ReplayFast.packedGroup 6 0x8c48783191ffe3dac7608185013e263c14182a52181027e04380850e3246344c0936f1312166c2918dca8007017c04680a5063e1624041808701020214700873b1ffe429c7b58ec1111a06140c18f7f205a000c88887150a121aec0e9400381060214700873b111a1efc39880870a6a000c4a884fd264a252ca558946800714d404180851c021cec44687bf0e621ef40c087bb0eba021c3648003124613f4992891d2956246a001c2ab062a027c0018081010a050405c80130ade11ac48a40b98c123a7c30d8df714b102960418087122625ac4d5893f062e49b43df873b0e62223427e91dd264a269c29a94ab1345023602f8083014a14d4062808d122625ac49f831724da4d548ee408d818a0c7c05c80a51c4a14d402f8083010e020404280e1011a3804a5887bd0f7e1a4c3648f3503021cc428092bb0282252caae896081c3020c04281bb121d031605c80a51c4a1b54112807f01060204a0e811305ee0accb1a8f3314b61cdc6eb40b9814a3894041808501720c7c7ef40b98106021417e8fdc8153060ca0e40a5814a02a40c180b9283a0c0c18f8085213902a605c8081010a3d54054831e8173017c91240a78da24b42052c05f244a020c0428feb014a02140418fef014e289c31d86431fbe28ac1f89383063d029e041808505ae017caff80a71fcd029604180851fd6017c31b82d701060214aff8fe7014a029e2ba8fd0814b020c04380851356008c4918a271c02188c759861480bf017c0528081010e21749b08f6a814b02e402f82d7010202146ea80a5014e0c7c0b086d515fd029e02f80a68173029405c832102e6017c04180811e6902e6052930c8153020404282fd1ea5029e04080851ea90296295805f0106020405295131e69029637a852b2b7a029405380b900be021c040817501520c847b540b98026020c0428023002228ac31383151c021ae43e840a98dea14acade81ca814f26f405c89aa814b1164a23405f814a18ccaae805f044a1c644208013014e073c3fa80a9134e25dc4e483150d72145c3108a1281531c64041808709fa14e4398888b015226748ee844d0a0e24fa054c083010e13f4398888b102a1cec29c80851c024774085893a814f020c04380851356281c011801126223802052c22f013e029405380a90106021c04280c5021a05ec4d58a070046189c28f8e0101c21efc3468a1482f7021c04081cf0fc63592086c1d11455031602f81c70a5604340bd89bd012a01fc0418085131e380439d888d264a27fc4ea855b0aba03120bdc52b0106021c219900b20020c844cf80c3290504366ff8afb1cfd02e6041808512d623643f192f5258a21e449f405f8106021c042805f0e3202e40868195031e26f44c781830106021470087bd0e761c3c446932511b227fca55853523ba05ec4b0410d8172017c38c8183045e021c0408229021a073c3f18d6503a3020c0438085137a263c50b91c11c01073e041808525ea073c4d38e0112ed073e4058083010e13f2086c09f0006029405380a90106021c4d58a2b140e008c313851f01c21ae471f8e05021a37c205cc05f0e32071c0e592ed07ae030c05c41cba672389404180850a1a063c4de898f217a38044ff873b173d071e0418087010a06564d58a27145636dc422873b1c02008a0c7c083010e02040428d650fc64bd40ca89891c0226e202fc183030a048c3ea949e803f005c0418087010a1c6c297801f024637a40c787d504b2017c7f28183293d017e38d852f0396048c99c8de904b214bcade805f010602148188a552bba142c9fb85550aa259347c18fe3010a020c7f091f309d238bc3288fe91fde123c3cf89ef13f211cc2368202831f14bc0e382d71eb6063c7ad871b03970f7437081ca838f13b438d852f0b1e020404381c710ba048c6f4825704a63dac2848e1d0daa09820e3c52f038e062a0e5c4e90b1507261ee8a54838f05cc0c7c50b14a905ce986817282470894a68822d044a485c04380851bf63a0c10c8d9d1d11007e08c852f031e13a4297957100fe1e3cac8801f0606048a0e0d5bf0dd906ee48586c9296102364b5893b281a238a00bc017011a06e6274804e836f0024522408d91aa06e404680170a5e1c8c043808108d2278452e81b70a4a18843f183fd07fe10bc1b489dd148a06a443d960523f208920dcc017126e2974483846913c206dc42481b914c618ec62a41b993d6005a0dbc083010e0214405869d10ea36dc4f48a1914c63094522408d802e0cec6da827705e6259c046893714ba1b244838087010a06dc52280092596298a0dbc623010202140ec89e91b8e091a046c0171b6a0bcc4b3846913c2241c0438081010a535c5318a5d2a5e14946db85e310860fc43968a8507fe0da45224017836e021c0418017011a056c50c846913c221d4398888b101e1fe403f82ff23ba259ca8f8bb102120a3450141b7802e02340ad853914310236518830100922cbc4e288f107e202344a84017802e056e277804e802f28c429188d50a561bd4043808514ba065453180171ae2291431991d902b624da0cac087010202146b28db31b6d056e18b899482230c5401140cd824e139421640b185b215b48f540998566539c179956b23dd00fe05888db03ae02640668a7315860c6413f803f2675033646d81d70c56148c4b840b18132255c3158a890d7a) (q (ReplayFast.packedGroup 6 0x1ce0af85f50b920e7c78c802d0bc20004166933921f602d488080d500e6413c1b9910723260e4c1c886550012290c50594a5214a20043428f6924b605b20afc5f5267243ec05a8101220102d62fa85a507325014ab990ed2b220fac7b4402d828a17d42d286d90bce4a5405a9339005a0e841cc9193280a55cc8e88e032b2249fc495929f180900b62fa9101071a4ce40af839b073e00b20afc5f521f604061f190ec805b16942fa85e71d6e464c1e5837717a600b43d3810102bd05160a2903702c105160a285a5023a17d40b1951921e605cc883817523a20a420bac5f5075a16f4880817521f6109498741758bea1724abc87d7234205d416f90e482eb17d475b8e2101d61e9c082c08918d503ae16680eb020204147d683ef1ff905ce2fa800d02b105162fa800d028905862fa9295028b0e441c6814522020564883839b21da0f6c1f190fa828b0e840ac910680cf0c5403341418db219542f240518542079c31a94a1059607a4028412383ca397208ac82110a5044e27581bc8193187c32180c881cb0394090887e80ab14e42a28c388037006c02a410d8bf221ba07dc7190bfa070207bc719272103866178ce6818b20c4b0e40b986d22d82052d429163e2f12043c1f5010b0c0c03e40838602012403e4081aa3e480a03fcd7d170a07d4627405f954a0024a9740258836235c09083731c160092019c6b90fc9007e31194628007000c431807e8007007c001803318a6017c040812103ae4d4c04287b71052020c04380150c5625d42dc8dbb06ca084c4bb408191b6000a019c0b926a602143ab80330102017c48788ff11c502160198083010a029205cc7570066000c0408085023a075c02f890f0486238a02fd35300be00ca00fc00300661ad405c80e10a4a03dc00f811d124e0c6431785ca803f020c3ab81d7018a4d4c0198085003d03de04193530066000c0428c53014903863ab800313a204740eb80c518a6245a062c0330102021418c95ce81731d6407b93530066020c0428e0112dd02967008980813f18742e54033806601fe99d80028067027c43188290eae1fdc90f80a500fe02e407080c513d2000c42a951f0212539c0eb95690dea18ac0b880331c0e27640f683f108b20ae2062d21f26a6021c0428981018a25541798a391922186485285f907e103de04380810c56373a070c86326a6000c07b885501c103de0418081010a0bcca8f8c911ea63f740c18a1e8173000c51f885529ce075c4c78081010a02e40ef84d712660c5c12540b9800628fc42a94e72ad207b4315803280ff218c07d80b9131e000cab48c5329ce547c0f1807e8173000c43180fb0eae0204042956918a6539ca8f81d703c601fc05c893280ff01fc50685ff01ee282c7f640fb8006314c3db93530eae020c04380fb131e1c843188009004613f44bb8785114903ee001811d03ae03ec062890a81f7020404280b9862e573a052c09f014a218c001885526a602e4070c95513020316041808510f102e60018c5310c6487c04380851b6e000c42a88630eae28e449686290006047447e81d70171029604f88631052029431280c50067048c03f8083010e0204ab482f30566539ca8f81df03ae381c2da83f10b2e1b6435980331ff63d9c0c1880680671b6407d8e27006503162d8808301020214ab482f329ce547c0e28f531fba292c0c1920c814b218c3ab8003018a314ca7381d701c2029449640e18102021431480b904960c5c47140c5814a28e205cc081010a1b2a052c003010e021494d933a813f027c4de8003010e021499d8863243e36dc4dc409f813e00244d7800313724cec4ad89e8813f027c0eb89ab1156000c4dc80a510c6487c4f4811d135d027e4d588ab000601fc04380851372027c4d780a510c6487c08e8c5303c607ac2ff8a0b141a3fb4858861902ee4f340a283f0814b000c37384c502b2473c4ce409fa40a37e44f4401f9c02243a00bc71b09da0452001c017000622ac04f88990102021444a827f003e1be401d401f8006005c455809f1132007c45986b9112a09fc18c91870c46231a00fc0a509ce007a052c01f000602944668719002e22ac44a809f113209fc18c82db23ce0fc444f881b114902a635b88f8813f029400f8003010e021446388cd013e1ef439589e90c3222fc1f885fd298902960018087010a231c6db88450e76027e0018017010602144528e011155023625f881e803f2354001c01f0f464bd400b80031382020c0428e011329007e001808d126e007c00b89c1010202140a08a630012291447f8906811b000c4ca80170006270400f808d25ea0c5404f8a03002a278435c85250a2e59ec31581b714c5027e00b8003138202343df8731013e286497a831500fe020c04286c7296214d4a4680a513c21ae429285172cf618ac53188ed14890296001801f011a1efc398809f2a02286204fc0030106021c43a89e1002a36ec501408d802e270402fc083010a380200fc003003e4b144b3401f802e000c4e08a31010a241c00f893704fe1d0c4ca401f8006005c4e0805f143214ac3648907010602040428995062a1d0c55c94b1050e14f42ba8a631406411cb2d8a4509a22782001c017003e000a02fc083010e13f4406952c8007000c17b8003011a020c04380811ece02a47fd4003811a017c04180870102162418f80a50006) (ReplayFast.packedGroup 6 0x11e02480ff00722bd40aa807b031a193c038815b1842590c671403981fe012403884e90e36479c06f852d020600e46b98c4b004e35da01cc10300f2365c03884e90e36479c027807b02ea011c01c410380f63dcc081417580f2365c03884e90e36479c03d8287007208dc9c38fb681bf01c4274871b23ce013c07f80490d6e01ec0c180cb02061894a9a80df0d9e338a065cd730d9e345a01cc04f0d6e063432780cb0072338a065c2870195040e35b81170a7e2df207fc0710c06040c07f83031621040e1808e1681ff01c407f80e50a6503fe3198603021637dc2c486e1279a46ac977404980e2012436885fb23e603fc0858a0f0c6614cc6fb858926b24bb207fc07123e6055453880710d6e47cc03d862b0b96212c576807101fe064c57a40ffa3e6012466f8ce7137e3392070c72f053217e4222801c80e301c457b40a58d6e18ac054918712da46743a08699152d020e05280e080f301e4855807915020c0c041807900e22f1c6bd40838c4e2b4403c8a851502060c038807b0d72172c42580ff0c022e0c03b863d0cc60a1c04140ff8c6a079c081407980e22bdc1f380790306056c07f86f102e903fe1f3818300f603fc5e28b51007a1ae45dc819f19c503fe1f38183014a0f9c03d862701fe2b420c1c52515a105d61508be9022e339c61793e327520c7c749407980e2026c57b407180e21af446d81d700f2060c0ba81251ca63dcc14086e31242218c3ab83f4830701c435e8175024a05547b9800918ea515c7db417580f201ec95c407980e201ec03c86f90d7a52149f1407980e2060c5f2407180e218ac03d92b900e24cec431882911b6075c9028fb680e3314c03d818718a6061499d886122d601c40ba8ce123d601e429a93931ad90616629807b12ae311c64c8e4712fe56340c2818798ea4ae20c2c6071ad501c6629807112ae311c64c8b7b1abe0aac78294a91ad234e400a83931a2613146d38e950a6a04ac958407198a62bbc03d896500e1060e629800902aa01ec95c862f150d020e17f8ce880f708ec03d8ac115de020c57b89572676539c43181d710524814579408394e22cbc0418049153a07d4578407b8476060c62981e7158201ec57b4183950e0c5c55740b3862e02ca0bad4e703ce05d20bdc2f3066e0c6c7238a532aa505d61798e171b2d05ce854871f0c6636e49a382b082db1adc35c8b91004a2daa0b1c6811a6504de65f863b197904d633780cc825b034c011410f9bfa0da437f89fa817717fc05d40fb842e2f2a05ec62119ed02eea8881e708a617042d386ea815b256409a409b860603da044c0bb017a159a00ecda5045a007404d818680e740c4476406d815a352c0448c5300ee2dcc0f3807303d20814181904b01f6014403683b71df502b631580ad1aaa01cc66b86b7025a042c0878077191e218499a831522d6144c56d8519016214d46a1871f087e1642096c089015a355431986b700e6335c61e86c9001601dc0968d4315ca557469d899b062a323a096c073266e022493c8ae4821f4cec0858076815b2dcc0398cd7050e02b49ab8c8e81ab222439f9448815b2dcc0398cd70c4a1f2c39f94490c76354a044cbdf00e6335c5b990bb0f8e2f7c0398cd704fe02246a581d906320932044c08902fe2b92044cbdf011201dc35e87c916e601cc66b89f7191d02265ef8ae500e6335c18c8b7304fe4b1461e80890c624204aae8d6081132f7c0398b731aaa0a84181807319ae09fc74786291a860c64087407382b627d403b80731a861c8c0448d4b10aa4cec430916b05e60ce418d8adb0e6a14d4a9f8ae4811301cc6a180091aaa01dc6298b7317be57046a9407388d201cc6a580770ad61ad46848013098a314c5ef86e7266a323c18b80ac80e701dc039857f1a1101ce4b28c2280832af4962816c807b00f409b8cc902da47cc020403d807a2f0409b8cc902da058c66682a126fa013617b85fb217d00f60b98cc702c633345e08629026e33240b682cd1332333c99d886310d2218441487950e7e1ffc5a6937d18aa07647da86670d7a190431f863722fe4d7410a85970d2e16742cf81ef01aa00f402681ff2b3a1e349818cc1011201cc2a6812d093d05ce0b6813702be332209bc163199a18f40ba8cc702da05cc66781371782058c6668b4d18aa55344244173a67621a439f8163199a05cc5e08c55169905ce0b9817582c63334362863d1cb24bcc5a6416d8016333c06fc4ef02da33242fd80de82db058c6668c1d24c22d320b1c1632cda05b47238cce82e7314c663416d82c633245a6810b010e30720b1c5f702c6331c0af800b199d058e6678c2302da058c416416da676218c41481d7240a332a0b1cccf05ea308a0b0cd150c76345a0afc2f50059050614c82f8820b3dccae08fb68007000c25c4037800600da080c0030f8103ae00189fc816b000c3b7408980061242039c0032585012e0019212805b20b42fa85a500e65464879802d0b92012c78c80b5083e04049f390fb2af21f6c3a780eb011220947b440eb8bea01cc87985c9005a02d420f810127ce43ecabc87d723420ddc1b785a502c63adc3d380eb113504062d291d1028102d62d285f500e6546402590f302c600b41e48175078901ce2fa933921f602d4880807307360402039c5f5005a4ce487d80b522023adc36c85a50bc2531c03981051c11))) (q (ReplayFast.packedGroup 6 0x33ec18a84f10136059401d863324f2017c4dd80670f8e0cac13b934702e606240a88eac80cf147c6cc8cfb062a487c2e586890d16019c07a403b97222fec41d8e8704fe00ec048818a813713c46cc8cfb062a026c033805f1376147c27f409b8a5e0c5434a86c7061a35449a987c7172251d44328d9a810733ec03380391b062c2418a852b154a024c6a891cf1a5200cc39d808281274c94046c88526a6020a033c51f011a13c467d831500ce360c098899b0e2a1a3444287b7137613e2033c4f1107633ec0498066811b18846cc40679722366418a8d9b00ce18ec14388651aa241fc3e38689011a027a049ca4701261b24363932b18ba234c6a840938e3e00e404983450e2a22143db8ae8812733ec18a801509a634a47d0851d00be26dc2978b08811b14745848e4f1a51021e67d8b9121761f148b587c726a61d2467d83190ad618bc29180330b9634a4344868f0e2a529c29a899302610216319878481074b1408c81ad18b901f687590e909ee3fe203dc06d16e21b3c5af404d80ae026c0268ff10106335466d807d00ae336403d804107f256a4219882719a645ac8f9922d00d9020e0268ff100fa065c02b407da196013602b804d19b601f40268cdb00ae020c2fb806c81072d3c0fa85c9059a021402b407d8216307a026c04d19aa01f46698b4f00ae47cc036895d0d9e2f0c020807b157d01f62198523009a335431286b70a2a1cfc9fe8cd8809b015c07280570136336c66c863b0c3a010435c85251bfa1cfc03e806d0be603bc0268b39282a334a03ec09f110a18ec72c405799ba2d3c03e8bc300ae33543178abf08360104292817f1b7e249418b8c6880af015c6f2407d8d7a314c66a8cd911ea05647e3405783b2015a038c373130a249428f803880af20a49028cd880a30accab494e705e60f849c24049951a224453e40478e420a6431987fd007b1e1401cc04900a21364027804707be339c0388ce100ae337c219803907ca00f41b492fb19c9015e02b804880e3012406880518092014402bd1f3008e13a40278ce30e36479c5a880871841014602380490abe01446688cdf0a7a039418184ef036600f2028c15b0091011e024819f008d01363689288808f011c0268049060601f402b8051055e311a028c049060600e41938047063e01440714057864e011c0248039063e0c0c071804d16f6014604d805103ce020c85b404d80724b140268c0f00724b140268057165a2e940ec80b71891015e01c92c500ad01860c5830f04c9015e01c804900f601346158b2d062a1adc19381fd0c56034c2e58c4b0e3218cc03083df0c0631140468c36809b0c9c1668049063e0134038808300ad01c60268049007218ac0388525012601ec5b081610159024e024803900f60732038c04901ca01c431586b70126034c053836918f5029e03892370c561adc06980ad0c76326c31b828700921b442fd9289014e4994414884b0286008a053c0490da217ec94485970d32029ca0181ef1dc2033a056c0d5262d024e038804d0d92345c1b480a5062a327a03dc12709c605bc22e946480e301c401c8365033a02e2038c62b0b622cfc18a8b7f12d9018693c81c90b11013602486030072012402686a51491013693d804980920134023800a809b0134024804710a90136030807b015a012499d8863243e4d4c038804d17d235dc10d830b003e312c0498d72815b012499d933500e21ad432d93e124be2f9c18b851308d2149468a409385e6051203dc06100e2012403d8c9d167e57045d9407b80c200e464f89791e7a509a038cc530091018601c893d007201844da8d6c80c3357c02486bd0dc621a439f89bf1ad501364da8038809300e4024804d278a046ca35404d80922fac6508317009a35bc5c181d90c561adc28a86ff030235e410d91d91b8a0fac1254049807201240308ca100922e0c0268d6f0c561adc01c852500e235ec06994e319d101c60238c4d0092328401c804d1ade18ac35b863329c62314674404980724b140268d6f00e234641b4946b03ae328431586b70072313436482ab009201ec41386ff22d6304c6748d790b3624a42678d7b06664e9203dc04d1ade18ac2dc4049989a01346b780711a320da40eb862b0092209c2dc4049809a35bc65080711a32359c03c8d3f05561b240f281df009201dc50d916b0f5e477416985350256024a03cd62d2c3901c601c8a1b0cdd012601c8b83194201346b7862b00e2075c70388270f5e52540244071970601346b7862b0d6e00e403888270dfe1ebca4a8c4d0566539c5b68ce928d6304a038c04d1ade00e4b158061825e3462026c039009a079c5c190470fba35ec68c946b0c4e1ae465080d319d22a14a73807724c23132026c06117d632846bc821b009a35ec31d831720a22e0c140802528d6184c6ed824910965002030c0390d72106c68c404d8012359c5f58a1b007232840748d191af22284024d2c51899011e962803980e2056c01c807100f229c45778ac1150e09fc0238a9d02160a8457a895d009a2bc2023ca7100722a1c13f807915de18b435b807100f6503439c91870a6a2bc48f980ad1f12004a01cc07915de01c403d804901fe00e40aa8047165e58d428781d701961adc06f80611396338a023c03902aa03fc02486b700f62bd431280df2a6a011a06fc6250d6e2de45be84331521) (q (ReplayFast.packedGroup 6 0x14ac0718c66808f4cec2ef86bd1221002e00e851918a6300c95c801d0016106c00e804318a64cec4358733001614ac0798bbd023e263401c400b803a314c11e40078362007408e81e301aa314c0218047000e2aa408e81e318a6002c95c91171c5204fa003c153000d011e36f872518061c3437a8aa902aa4ae2021c01d00121af40da80430096011c601805b024a041472940478096010c0da801d007e552c00586bd0012057c0238c0300b708f4769404b8d7a00fc00e81b50086012c0048c031da63eac35e803f003a06d4021804b0012300c76989430b6e3fca025c5190df21bf4004804b2b96137c0ac8070809722c47b195c11ed9011e45888c31e0e3d8a021cc53003b012c023801d008626a4053936f030d012e023801d0086029c2348f36808f007402180a71f62012c95c803f00860074023804b00ba029c02d8b05151657042f78b0680bb004c0538fb12571012e00e936e808f007402180a71f624dbc0ac8925014e350200ec01d014e010c582401d8086017400e80430c66011c070800a808f00740a08633003a0adc02180a71f4610fc63a92b90096011a00ec0a700862be40338633267621a43938043007e029c041800b15421c8414c8891160617e414e801c8107188405380431182019c99d886122d62acc04192b902f63e8a041c0a72b6a279405888711589019e021805da4be029c5834043836200fc021893d014e017465892c5014e360499d886122d6316c15591dd1e0a4b946a78d93010600e202ec0a700ba497c657405d836200fc49e80a724be35fc962933b10c245ac0538c5905563c14a9693251b2200e40418d4c80a70cf4a1394e30e021c2435886a500a61f3a025c0a7012602f2023c621195d010e96289b5001500fe01f804318a6106c534809b0ad6106caf88c532572445c1c08a4c807f010c04d856b014e011c234803f002a021a023c0a711ee04d2021c09b0ad6029c009806714ea2d0c5b2809b098a1af48a9886d0e9221ac399886122d6029c47980430cb60174492862f03ba011c5aa91eb26ae023c2a085430e2609bc025405d81361af48a9886122d6029c18a831716aa011c5914043814e026c35e915310d61ccc434873f0ad6045c54f948b0866279c16c831727ae28bc29a853d16aa2c8c5c6803916e201740ef86d7072614aca46845f03ca20cc25d84b100862fe2033c09b0ad6004c629806716762c5c26285d500ce026c59d8c53162e032c37d831914222cf404d84c50dce21ac39988690e7e04740f180d50ad6037408b843313ce4f5c517853501be2d1206ec8e5023a026c09f903101c62d1a033c0cb18a6047404d80dd0df60c5418b88df163613145088b1d00ce045c09f9031164e038e4a4803880cf1b9c435873310d21cfc08e81e301aa026c2b5843313ce4f5c517853500ce037e01c948d02ae14ac02140dd823a314c04d856b0026037495c9117089204fc26290312bd600e206ecc53013615ac0098a4d2571032e629809b0ad6004c5368a6914ce13142ea409b8136002c04d801b01ba047462981eb03c601bc506811701be2c8431484690026032c95c40df8036283417f829281bb0bfc0538b8513be29d204dc0a7258a29d404d951f0212539c234933b10c61fdc17a8c5303c6051480380dd16de004c07c40dd8012044a04dc09b258a029c53a409ba58a314c797809b04e600245268ebd2571026e9628a72800f004c06e8373000d024e38f83150136186c04940d583d60472065c317004502e60b295c3007102b628c847f0025029e0568469014d02b60058965014f308c99d886310521fdc0538a0102e1029e96288db2676218c41481d7240a2b6204dd33b10da1d249ab93a71c8d02560eb94e681274ae446e851925b5023631586cc810f2e14a548b7080cf314c5924031996600c467d8a471722019c04382ff09b62ec462e82ab00760e4c046813116123a64a13812b00d1023626d82ff0e46003c5d091a6810f019c6a88039006233ec2348d290a3a2c2419e81190e1206240b28e388107117c26d8059a6fe59ac305403b859a016403b403180622c245c8806700720c9c65983150076366c43287490106393c0538d290a3a1dc43044083972232cc1938031161200ec6cd828700ce35441a2964e80632c241938d83011a354496286c7264a3174442935319660c54041958c805300c401440679612021c67d852b1966019c046809280cf021c6598cfb0076019c04d40939aa2024c6c14087927a02546c180871965025604a852b29ed025617f809504b6538a04ac93d1b0602146cd8433148e121c19a803108ca02546ff83d51b32195431d9102812b02546c18d9b0866291ca4c8c711b3208b4512832c810b1c84042408797f6021c2918bfb1d0e4b1405684691f4102b662e86c90ad60c5c23d814d05aa4b740b2852b29de3542046d2c518ba32cc05691cf1f42004c05c80390a56117c046853507a60594936873b154a1822046c08d23b902e66c191cf1a522e4415580ad091214e4a96823f21023a644428279050a1edc72f83cf02cd02b618a8cb2814f393c7d0409ba6ae2e4414389f71b3642a45fd40679b3636643e2916b0f8e487c49493d30d8e0f3442b8d50807733ec5c883150e3e366401d8039010a2fec743827f217602dc4a2874903ae317401982b316da34a201dc52f0e3e) (ReplayFast.packedGroup 6 0x29ca4a80c0801f0424a8f84eb001e0bfc19281a502b900fe01f812709010606278853282f713c42b2417789e247da01cc397007105ce1a4803882d7142c01c414f8a5600e2093c529007104962938038823f117c01c411d8dea00e208dc51f02d5044e778866e82173a94045402587ce0092074c521053d038645e814e80c7088c742400380c6000a022c521008903562928ab6812312fc63f4073a9f613ea030c19f030e1e4c0b9405f85fe385a024c1770071011e093805f008e042c3374047824e011c018802500bd011e023811d00920494070828306320cac3e3874900be2ebc05481130a3e540401c4047824e038402f810b01d200c40c286b700c200e406a80470a3624d408940618216017c074818501c20354085805f01d200c435b80470a465404089405f80be05ec02f861b0216018405d81b280c3060402fc12700be038408f86b900c20354023c049024a0c642e587c713ee011a030c525023d017e08f8525023e011c024812501aa065402f80390a561ae408585cb0a2e461c3c580d3110a4bd413b811d00e618cc854803100c2044c04884d1258a15d48ee811a80bf047c02f81b703764b1409341bb82261ae4024811b0d9206544cd41b7836606040bd861b021602ea02fc05f01a90416442871480bf047c28e86b90092049418a81270a5e017c9908105008e51d4069811c82c70aac36483150b96145c96e959903561ec497a85490a8e035c16881bf22b1001e00381628077001c01d4031800e00c20b6c00702d904de003813680bf001c02f4025800e009207ec00701f9022e003808a80ef001c03b41b5800e302a0d9c007154906c600389d6833f001c547419d800e26c20cbc0070af9065600388ae8327001c18e418f800e1fa20c6c00708dd062e0038a98830f001cb414185800e3a1a0c1c0072c7d0606003952e82ff001c9e7417b800e4f7a0bac007278105ce00393b082e3001c468416f800e235a0b3c007145905860038a3282bf001c5024159800e278a0abc00714c9055600389c282a7001c6874151800e35720a6c0071885052e0038c948293001c6a44147800e31da0a2c00719e5050e0038d048283001c53d4135800e2c02098c007162904be0038a92824f001c5894125800e340a08fc0071a6504760038da28237001c6314113800e3632085c00714bd04160038d5a8207001c61440ff800e30d207cc007171503d60038bda81e7001c60340ef800e2fd2071c00717a103860038c0481bf001c6c740dd800e315a06ac0071979032e0038bbe8183001c65f40bd800e306a059c007190d02c60038996815b001c5d640a7800e3192050c0071599026e0038aba8127001c5a5408f800e2f8a044c00716ed021e0038b2a810b001c5ae4083800e2cda038c00715d501be0038aa680cf001c5b5405d800e2b7202dc0071a6901260038b13000e2e6c02d8049127a4b846c6942729c611a417f92c50d620aa40f38d3318c600c403c803b1d32356c095860a80b7001c589800708d224f40098d332062001c02480851b4624f46c6843314be012c17f811929c62a047ab81d7014200c2025c00706ca0da401881e70b8a03048674049800e2c4c0038b9b14be4b1417f942700a6318c41a803b071a17d42414047800e2e6a021d48d007100fe22c80388057051c4af402183c6239c00ec02f027e2e4a005c2f30059001e0038469003a314c01f801d001601bc003802b004204740f18ff30086261c383833c8087006c3d3403f803a002c015804300421af408e803d02b21b8c43187f70026001c492861b0592300c5ec89870e420d9401f91b7187d00f60ab81c31d75008692f804300260084015800b000e0c9c021801d007a008c0238c85023a078c50881571925011e00e8043004600ac0058013000e18c439093490be24edc9bc8a0b06ca4c3c02387851556493c0f181571559011e99d886122d600e429c91fb0c6e40dc1a7403d803a00ac005800700860c5c01e86310e4200fc5d38a7d00962e8a01fd3b70be218c499d88610f5e1af472382ab0c6e0b440f78e3c807b0c5c99d886122d600ac0058043003a2fcc08e81e3264a055c5f0402b8016010c0098007003a00fc08e81d7255a00ac31885db0e4217fc50580472676218c4348861243e1c9c8b5803d0092016c31186bf062e190c9ba8711112247ec70783cd0a6a303454a94ab0071016e00986bd00b618bc60b86bf03ea08cc9ae405b862e0522024c04917523c145dd4049a67621a43938863243e01243c2803907a2309a01ec05b17ae2ff44a4803d1519016e0098e910d7e0c5c4d08ab51902012e3c280e2808f1af401193fb008e36140598bee808f11d41a6402b80261ad499d88630056172c629804700460c5c5f8925f17e5011e99d88690e7e1c9c023962f1756012c7828cba809722445d54047934226fc65b8d2d175622845ff402b98a6300a005d2c5003a314c021800b2676218c00986b50056300c2e5402b9fe6497c7d5400b800e010c00e86310e42047415982f32a3e17fc016800d1d6e47f40ac870d05ce441ca13801b1366052c09f92a70a6600ac0448580800f010c00e80070c36002c08e81e301aa4ae40a980ac80170074003863118a64cec434873f008603cc63989bf1779001e00e8c530086001c3848519001617fc02392b918a62aa40798c730836)))) (q (q (ReplayFast.packedGroup 6 0x2c0534027804e011a00fc0f3003e011a014c047019e18d454281e700ee060c07d8262803f01dc00f802784360302001c003004e04c4014802700b900a6023802700c2033c35c863b005200cc0ce809f109651240494033828e00a602380cf004e1ae4030819d013e00cc6fe88850e761cac014863b12524f4c08d87170d2a1b1c1e68535061a02e40264029804e0184023819d013e221431d80cf01a624a49e9811b0e2e1a5436383cd0a6a529c0b28173023e0222013d2c5019e000c0138029017a03040498287008e04dc4274029828e009e0888003019e009c0a180410206021435c82ab0052010c071847b02ca04640c440438086011631d80468087498403b86c90dca1c4c444873f110a20a454286630062082c04640298a4a0102013c003019e009c05380ff01061ae429280d2804f009c009800302323f140b294d326a61f1c292805b2a92019a013c31f0006044406780270232033c01490ef1f4100a618a935f1d2d009e0c582a10535000e001809b008a000c04980b10166015c01889eb004600a496280bd00f2052c08f81190086009c09c8049020d010e067804500ae000c05989eb004600c41b492c500f2052c05e809305521abc021807700ea1b9431b85f9280501d60f7810c808717b407691ac804f047c08e960d116e01dc0138046805327ac01185390051000e00192c50006010c02280571f4200c431980cf00c206742e587c7110a02840b7935704ee4c840388075026a59e417a8077024629fa03ac7a528ea17e403a4003808a015c0218003033a3e840678031045e0174226806f00c20aac36480a102e246042cd81628007011402180571f4200c44f5800300820514081844d0a720aac3648073824e1da2001c013019e000c18a85cb0f8e01cc07c8101015101ce08c818902ca01ca021c04500ae3e8406780a50026010c020831500ba145c00192f5258a04640d680fe80af18cc05d4043808e0114052811d178e00c41b480b702aa02140a2805703ae077c0f28e4d20060314413819d22d61ebc96281030d920aac06491dd05a601dc29a812b0086038202bc045014a02dc0a280cf178e00c42cd83690a4a56a44b685d1104e067402b916b0f5e582c0428155020650bc36482ab01920b4438982b500ee07bc31b9663012e3f0a05bc045178e00c40678315021d029608e871f024a4822022c0cf02fe02940308197008a00c402e80b701c60da40ec80d8816f01147d080a5032e01840bf80cf0b961f1c05b812e808b029402e80a502fe033c085800900c2065c35c86090e76059c2ff8103028a011417a800d00ad042e0cb86b9025e01842e587c7016f27dc04d40a5819e000c0c780b7014a18c4004810b0bfe004c79e8881027e426c0be816502521ae411f8e97004502960bf8031030e3e8401880cf016e1b240c7817f0a4a182439d816706d202920b3c14701c60c2c02340b782ce05fc35c8fa102b203d4059804101fe18c42ff82b31102011c0eb80b682cf063c0bf81810062061c2928166830f03d4059804103b202dc0234181831e0024009816782ce4b1405e4167819e172c3e3819f02fe27dc0b3417f819e02140338087063200cc39d8141012605fc962808282ff48d4023417d8092426a05dc10b017505d62a2806c818b0104062804c829f0e4c2414129a8be0042093c59b008d04162cc818700b9036606c804681171c848d34015804a048422b84cd002a3b7c4b288bb011617e4093401581ca13348ed8015020a11a40cb410581ca13348ed8061006201dc2cc8015030a25b422b83652abd022e0908105099a039422b946500c2374c1b28309002a05fc23481970252022c0934129806223a403b4127899a37243828dd306ea259422b83931d5e3b7a082c4cd1b92049c38280e508ae374c1ba83091db225941ce8605262a58f436b8f01027205ec58681ae80e7146c29c831500e645cc34981048223000c067c621008d00d6008843300b5000e0a7852f0a62000c01a812902ea044406786b90d12019c07a871520f627da0bac041028a1ae46568167a58a040a094c0350006053c29880b30d72033a088c0350006053c2988111019e1ae4344805b00ce1c5483d88648223000c0a78531208e3e8401a80cf8a324b7434981288153004435c844d025100d6001852f029e14c428c8539028a008c00886b9006a18243a480f92752219407780df208e02a401840358c5618bc313803101de411c06f40038a5e053c08885390a5e0444298814f000602cc014d2c5017a54b444287b702fa011a001c52f0222063c0a78315000600c48238143107a011a001c3150a6201042978111031e1bdc0a7807500f201340428041089a055408c92c50052040c15586c91d3208fc06787690256066407881f10b3a241401a8002822304440a240a9829e1134315852f0d6e146405487490252040629c85490a8e059c0a281ab26ae09e414281008253460c023407580ee04a403b8519033a06c4315807506d223a203ac14100ea14b402e4075833a14640c080750c561adc362899b25ba03bc00a817483630674093805d0d9e01da094c519029e14bc2988129004602cc36285392c5621dc41341298c5604a40a281b1062a23a2094c6c50c561adc4cd9679062a22140948040833f4b140564195870e18140c1865105d5061e226813a82bb) (q (ReplayFast.packedGroup 6 0x6841ad817300fa001488590f9204e0eac208803718310016002805480373ebc886848d22110066001804f0b9208240008007143a49ac08a8018802f000c2e4801b09de000c003804f2732195c00b8bdd104210ac010401b80061724003801f003a013c9cc802324d6005c00d90e321c215c487283a321bd007e001801f09de008e00185c904120004003804f2732045400b8a1d21ca0e8ca5b401f80061724003801b2ada00749cc8017003e008c882910b0af60e8c87f40238ae615d488383a321f9007e815800327321724104800120520eac1d180ab003e0086871965f21c1007e001804f106e0c8c153819120323e340758ef6803b13bc001401b800617241048001000e5a148488603002e13bc000806b0ae640942e6902a803300040359091091a3e4a00bc06d1872351c9308b6e801f4f440014005800a07d40ba400d863e002e0ad800280132cbc001400780062c4400383bd076e003463086a51492436486f881907e63d92003c0031cf61c6c0998003000e03dc588860118c239ec54f8003024a14640728bed0da21fac990807a800f000c006800b01ee00240038c610da24ab42768e7b0002028c5a98652801b002c004831e801706e40014009a2d2000a003c017000500162a2853916dd000e0018025000a002c00380058366002401886b7000a000c00a800d00c206749908070801b044c001400b819a000a004c0030242139401f4007825e0014050818500c200c435b93a90281001623480038006001c002865b00120bcc007802d00ee18f400586b902da3ae475a80f52bc619ac1408e8e80170014004800305e6003c01680770c7a1b14003800d031a002c0678ea0801f000c003800929ce003400581d7031a00c40678fa10a261d6c046800e801300340378005000e00340c6800b001200c40cd801e801f003402e4009801201dc0018007000a196c00c8a6b05fe006c161873709e6039a004c0050c7a0024002800b000e1b140079261015a03fc18b86b91791003e004800b000e033c0438067062e02fa006c003000e0bfc02994e302320cf40f59601013a200404083348013000c00480230e460cf404d4009800a011c31d80b30d72002c00380cf0ad6002442585cb031a0014023800b001a001c0658ed1001e00c2004c007019600140498281019e0024332400f8126000c17f92c529c602f401e803a801b15ac002800b008e18ec059814b00120242005c061000624f40094007808e0014001800729ce079c01881d7240a20a4005951f021200347de400b800a000c00394e703ce00c40eb865b008e402400e8034800f002c002800703ce00c40eb86c925ae011a005c00703ce003c018400780162a140188007001f011c07f800500060fe421980dd127a01ba003c005008a002c0038021000624f4030800f0d922a1401880cf06d202bca3640218006007649e805c800f1b24002865b003a00d40038005019e469200ec0050016007400fc045110a4c5a00ec003150a00c41b48013019e25cc057400d8d221a4c09d400b8006001432d8194801310cc01140058016033c00f8009000a00341658109003a019c07c8a4301d2022200ec00300be539c00c82c31e7a00c4154800528e6008400e89828043033c03b803b01fe053405681b5144100762fc8808801b002c00f80090006017c0068019003a00840f181eb11050086005801f00120014009800300be033c7d08021010e03e40448b19062e024a010c00b003e0024001800d240200047d08031000a51cc02f802101ea023c05680ef1006112c29e82cf00e500860069201000200c4002802100ee03f401d92af1b860532010c005000617e47d0805f0026033c0298a0b031a011c852821b00462c640a5400d800a003496289ec801b0014001951f02120034009805f004e004407780f90292008422580312ad638d40148476804f0014009800300be033c01380f502a600847d08b19062e02ca014c7fb06361bfc957807700a219343af802a804f000ca8f810903ae0014009805f019e03a404780210062052c18b836908e10086001805f000a547c0848021001b033c0ac81610a0603a40af40058006006c26d80270bfe0014006902e804f000c26d805f0132006401388fb13060e2c034813d0115009e001805f0132014c0c680310026033c0eb8029004e01dc2cc85368053000c02f8053058a042426d80291c6a2e840d081a9072601dc017811f267205ca017c105006100a6001805f0132022a004c0030016017c004802901320d9a014c00b0006017c1b380030016017c00494e7172655a40e28047003e0254014803106f600bc047814b04360da484f402f808e002c00480310006003c22580d48053000c21f800900be056401480ff29ce55a400e81c50b26064c851837b2812427c1f190a08053000c02f82cd06cd009e2fc814e801704c4001800b00b6055c060831701e624f4a6d80df003e121c540802f0062012c96280c1022e029c155807900760544993838d0b561b5c230845b00b20ecc86c92f10caa564a00fc2ff0005002e023805b001600c4067810e8017045c02d86b9019e1494001800b003e03cc013917b0262075ca71401f819e016c35c85250c121d040018a8503ce01dca73815c801709dc02380cf00b61ae429285150e56182439d8003005203cc00f80c10616) (ReplayFast.packedGroup 4 0x548e280d107be004c00c807f19da361c312812c8033000c1ef84d9258e471400b80a3077a52da00bd0b9296d0046001800f1d4e00140038b31170e00448e280d109b20f7c5ab8b8d21c2045c3128063062a2d12008c003000e003c0028b8700da03942778e1116cd001600185c9041200040038005091247144b492c707be1c2400891d5002e1f848738a1d04ea0e3c1ce83a3095a05ec44790d921be3e9c063840b1cbe3fdc0b59660802f172406181910346069c5a986571fee3e9c81190b721ce287407880d704da0e8c05a840b21bd00460018005238a0c7c00185c9000a005c26c92c701a200541048001000e438450e90e3073a0e8c86c90df0ae200441b4807e802f000c4b4870107be13648e286d30912082400080652ace195c5ee80c310420e3c21290df21c2437487190b7260a12c42b880db04da05e408f844f02ee3fda002c0030b92005c00e804f2732001432b8821085610a464440058006007402780170b9208240008007003255b40028115084e159c87390dd0f56064481182750822436401b90e507563c42002c0030b92005c00e80192ada013c0028e1f24d63fdc86e90e309ee05cc01c86a30c2d001600b801d0032172400d800521c23e9c24690e2800b000c104800104ea55b4027800710420c8c0b487ab0322))) (q (ReplayFast.packedGroup 2 0x3dc001800f000a004c03680110002002c07284ef21c2005c25f90b700820a1c69640018006003c0028013002208240008065000e31440f881f302b6001c6c38ced050e42dc85c956716a63b8c15382a1049e437c8738567018e408c117909d08164bacb2390e28027000c008800f041200047538005000e) (q (ReplayFast.packedGroup 1 0x16002800f23f90016001800105661b5417482ed034a00241904001801a001400782090002001c00594a114ee130c9498442800f03dc00140018006) (ReplayFast.packedGroup 0 0x60c0c002882d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39811 : (runProg 6 (evenMask 217) (s39811,get4 s39811 0) p39811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h100 h102 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7365 u31 31),(R u1 Z3 1)⟩,⟨Z958,Z4614,Z958,Z958⟩,⟨(R u38 Z1950 38),Z5305,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u100 Z2706 100),(R Z6200 u31 31),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7604 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R Z4924 u14 14),Z1195,Z1195⟩,⟨(R Z2185 u122 122),(R Z5546 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2927,Z6468,Z2927,Z2927⟩⟩,⟨⟨(R u65 Z428 65),(R Z4178 u84 84),(R (R Z7761 u28 28) u52 52),(R u65 Z428 65)⟩,⟨(R u90 Z1433 90),(R Z5040 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2321 u61 61),(R Z5647 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3195 126),(R Z6809 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4399 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1788 u36 36),(R Z5169 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2480 u64 64),Z5840,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3470,(R (R Z7143 u31 31) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7443 u80 80),(R u65 Z25 65)⟩,⟨Z1044,Z4655,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5435,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6264,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4064 u14 14),(R Z7646 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z4960 u14 14),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2220,(R Z5564 u93 93),Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z6524,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4226,Z7808,(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5066 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2360 62),Z5771,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3305 126),(R Z6876 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4434,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1849 100),Z5209,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z7236 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R Z7510 u52 52),(R u1 Z41 1)⟩,⟨Z1088,Z4684,Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z5478,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z2834 63),(R Z6328 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4100 u14 14),(R Z7699 u31 31),(R u71 Z329 71)⟩,⟨(R u90 Z1328 90),(R Z4983 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,Z5608,Z2245,Z2245⟩,⟨(R u57 Z3021 57),(R Z6577 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z532,Z4330,(R Z7838 u52 52),Z532⟩,⟨(R u1 Z1663 1),(R (R Z5108 u84 84) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),Z5796,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3339,(R Z6939 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z828 1),Z4463,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1865 100),Z5237,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2608 u122 122),Z6012,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3596,(R Z7281 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7586 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z4722,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5503 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6408,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4134 u84 84) u93 93),(R (R Z7737 u28 28) u31 31),(R u71 Z364 71)⟩,⟨Z1379,(R Z5022 u14 14),Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z5626,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6664,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4359,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1704 65),(R Z5149 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z5818,Z2449,Z2449⟩,⟨Z3390,Z6985,Z3390,Z3390⟩⟩,⟨⟨Z897,Z4583,Z897,Z897⟩,⟨(R Z1923 u117 117),Z5282,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2658,Z6084,Z2658,Z2658⟩,⟨Z3668,Z7335,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7382,(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z4624,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R Z5418 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2729,Z6216,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,Z7629,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1201,(R Z4930 u14 14),Z1201,Z1201⟩,⟨Z2189,(R Z5551 u93 93),Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z6484,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z440,(R Z4184 u84 84),(R Z7765 u28 28),Z440⟩,⟨Z1464,(R Z5045 u14 14),Z1464,Z1464⟩,⟨Z2334,Z5756,Z2334,Z2334⟩,⟨(R u126 Z3202 126),(R Z6829 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4407 u93 93) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1792 100),(R Z5175 u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2488,Z5845,Z2488,Z2488⟩,⟨Z3488,Z7187,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u65 Z29 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4662,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5441,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2787 62),Z6280,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4070 u14 14),(R (R Z7658 u31 31) u52 52),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z4966 u14 14) u93 93),Z1235,Z1235⟩,⟨Z2230,(R Z5569 u93 93),Z2230,Z2230⟩,⟨(R u121 Z2959 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4235,Z7820,(R u90 Z486 90)⟩,⟨Z1620,(R Z5070 u84 84),Z1620,Z1620⟩,⟨(R u126 Z2380 126),Z5777,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,Z6909,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4442,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1853 100),(R Z5218 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R (R Z7522 u28 28) u31 31),(R u65 Z62 65)⟩,⟨Z1100,(R Z4695 u117 117),Z1100,Z1100⟩,⟨Z2083,(R Z5484 u117 117),Z2083,Z2083⟩,⟨(R u63 Z2840 63),(R Z6348 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4108 u14 14) u117 117),Z7713,(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z4987 u14 14) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5612,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6589 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z575 76),Z4336,Z7845,(R u76 Z575 76)⟩,⟨(R u1 Z1674 1),(R (R Z5112 u84 84) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2417 63),Z5800,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3353,(R Z6945 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1869 100),Z5241,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2613,Z6028,Z2613,Z2613⟩,⟨Z3616,(R Z7288 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R Z7591 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z4907 u14 14) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2131,(R Z5512 u93 93),Z2131,Z2131⟩,⟨Z2910,Z6424,Z2910,Z2910⟩⟩,⟨⟨(R Z386 u80 80),(R Z4140 u84 84),(R Z7742 u28 28),(R Z386 u80 80)⟩,⟨Z1389,(R Z5026 u14 14),Z1389,Z1389⟩,⟨(R u100 Z2285 100),Z5630,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3105,(R Z6684 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z615,Z4364,Z615,Z615⟩,⟨(R u38 Z1729 38),(R Z5154 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2453 u127 127),Z5823,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3422,(R (R Z6999 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z909,Z4595,Z909,Z909⟩,⟨(R u38 Z1928 38),Z5289,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2662,Z6108,Z2662,Z2662⟩,⟨Z3675,Z7339,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R (R Z7409 u52 52) u80 80),(R u1 Z16 1)⟩,⟨Z982,(R Z4633 u117 117),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z5424 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2740 u61 61),Z6232,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z247,(R Z3958 u117 117),(R Z7633 u28 28),Z247⟩,⟨Z1206,(R Z4934 u14 14),Z1206,Z1206⟩,⟨Z2200,(R (R Z5555 u93 93) u117 117),Z2200,Z2200⟩,⟨(R u57 Z2939 57),(R Z6496 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4200 u93 93),(R Z7784 u31 31),(R u76 Z470 76)⟩,⟨(R Z1472 u61 61),(R (R Z5051 u14 14) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2344,Z5761,Z2344,Z2344⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6839 u28 28) u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,(R Z4412 u93 93),Z705,Z705⟩,⟨(R u100 Z1797 100),(R Z5181 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2504 u80 80),(R Z5853 u117 117),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3503,(R Z7197 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R Z7463 u80 80),(R u65 Z33 65)⟩,⟨Z1077,Z4667,Z1077,Z1077⟩,⟨(R u38 Z2032 38),Z5468,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 Z2809 126),(R Z6296 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4082 u14 14),(R Z7676 u52 52),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R (R Z4972 u14 14) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,(R Z5574 u93 93),Z2236,Z2236⟩,⟨(R u121 Z2963 121),(R Z6556 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4242,(R Z7825 u52 52),(R Z514 u12 12)⟩,⟨Z1637,(R Z5097 u84 84),Z1637,Z1637⟩,⟨(R u126 Z2393 126),(R Z5783 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4450,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1857 100),(R Z5226 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2560,Z5976,Z2560,Z2560⟩,⟨Z3574,(R (R Z7263 u31 31) u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7559 u52 52),(R u65 Z66 65)⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z5489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6364 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4113 u14 14),Z7724,(R u7 Z339 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5013 u14 14),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2272 76),Z5617,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4343,(R Z7852 u52 52),(R u76 Z586 76)⟩,⟨(R u65 Z1689 65),(R Z5119 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z5805,Z2428,Z2428⟩,⟨Z3372,Z6971,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z4567,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1879 38),Z5245,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2637 u52 52),Z6048,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,(R Z7295 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7595 u28 28) u52 52),Z141⟩,⟨(R u7 Z1141 7),(R (R Z4913 u14 14) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z5516 u93 93),Z2145,Z2145⟩,⟨Z2916,Z6440,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u84 84),(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1393,(R Z5031 u14 14),Z1393,Z1393⟩,⟨Z2295,Z5635,Z2295,Z2295⟩,⟨(R Z3121 u122 122),Z6708,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4384 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1746,(R Z5159 u84 84),Z1746,Z1746⟩,⟨Z2459,(R Z5828 u117 117),Z2459,Z2459⟩,⟨Z3430,Z7021,Z3430,Z3430⟩⟩,⟨⟨Z919,Z4602,Z919,Z919⟩,⟨(R u38 Z1936 38),(R Z5294 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2693,Z6145,Z2693,Z2693⟩,⟨Z3696,Z7346,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R Z7434 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z1027,Z4643,Z1027,Z1027⟩,⟨(R u71 Z2007 71),(R Z5428 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2745 u61 61),Z6248,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,(R Z4055 u14 14),Z7638,Z294⟩,⟨Z1223,(R Z4956 u14 14),Z1223,Z1223⟩,⟨Z2208,(R Z5560 u93 93),Z2208,Z2208⟩,⟨(R u57 Z2946 57),Z6508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4216,(R (R Z7796 u31 31) u52 52),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1515 62),(R Z5060 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,Z5766,Z2348,Z2348⟩,⟨(R u126 Z3301 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),(R (R Z5187 u84 84) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2509 57),(R Z5858 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z7201 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7480 u80 80),(R u1 Z37 1)⟩,⟨Z1081,(R Z4679 u117 117),Z1081,Z1081⟩,⟨(R u100 Z2061 100),Z5474,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2826,(R (R Z6312 u28 28) u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R Z4092 u14 14),(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z4976 u14 14) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R Z5579 u93 93),Z2240,Z2240⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6565 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4248,(R Z7832 u52 52),(R u76 Z523 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5102 u84 84) u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2404 63),Z5790,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩,⟨⟨Z811,(R Z4455 u117 117),Z811,Z811⟩,⟨(R u100 Z1861 100),(R Z5230 u93 93),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2586 u52 52),(R Z5992 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3591,(R Z7276 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R Z7576 u52 52),(R u65 Z70 65)⟩,⟨Z1112,(R Z4711 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R Z5495 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6392,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4121 u84 84),(R (R Z7733 u28 28) u31 31),(R u7 Z343 7)⟩,⟨Z1373,(R (R Z5017 u14 14) u117 117),Z1373,Z1373⟩,⟨(R u100 Z2276 100),(R Z5621 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3059 121),Z6644,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4352,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5123 u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2434,(R Z5811 u117 117),Z2434,Z2434⟩,⟨Z3384,Z6975,Z3384,Z3384⟩⟩,⟨⟨Z877,(R Z4575 u117 117),Z877,Z877⟩,⟨(R Z1919 u102 102),(R Z5273 u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2645,(R Z6064 u28 28),Z2645,Z2645⟩,⟨Z3649,(R Z7306 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3876,(R Z7600 u31 31),(R (R Z166 u12 12) u36 36)⟩,⟨Z1187,(R (R Z4918 u14 14) u84 84),Z1187,Z1187⟩,⟨Z2161,(R Z5542 u93 93),Z2161,Z2161⟩,⟨Z2923,Z6448,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u84 84),(R Z7756 u28 28),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),(R Z5036 u14 14),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2316 u61 61),Z5640,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3191 62),(R (R Z6791 u52 52) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4392 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1758,(R Z5165 u84 84),Z1758,Z1758⟩,⟨Z2469,(R Z5833 u117 117),Z2469,Z2469⟩,⟨Z3446,Z7033,Z3446,Z3446⟩⟩,⟨⟨Z940,(R Z4607 u117 117),Z940,Z940⟩,⟨(R u38 Z1942 38),Z5300,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u100 Z2698 100),Z6184,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3710,(R Z7354 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7372,(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4615,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1977,(R Z5307 u117 117),Z1977,Z1977⟩,⟨(R u100 Z2709 100),Z6208,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7621 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z4927 u14 14),Z1197,Z1197⟩,⟨(R Z2186 u122 122),(R (R Z5547 u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2928,Z6472,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z430 65),(R Z4180 u84 84),(R Z7762 u28 28),(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5042 u14 14),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2323,(R Z5648 u117 117),Z2323,Z2323⟩,⟨(R u126 Z3197 126),Z6814,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R Z4400 u93 93),Z683,Z683⟩,⟨(R Z1789 u36 36),(R Z5170 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2481,Z5841,Z2481,Z2481⟩,⟨Z3471,Z7176,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u65 Z26 65)⟩,⟨Z1046,Z4656,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5436,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),Z6268,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4066 u14 14) u93 93),(R Z7647 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z4961 u14 14),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2222,(R Z5566 u93 93),Z2222,Z2222⟩,⟨(R u121 Z2956 121),(R Z6528 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4227,Z7811,(R u90 Z483 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5067 u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5772,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u126 Z3306 126),Z6880,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4435,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1850 100),Z5212,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2522 57),(R Z5869 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3527,Z7243,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨Z1097,Z4686,Z1097,Z1097⟩,⟨(R u100 Z2075 100),Z5479,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z2836 63),(R Z6332 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4102 u14 14),(R Z7701 u31 31),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4984 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2248,Z5609,Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z6580 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4332,Z7839,Z535⟩,⟨(R u1 Z1666 1),(R (R Z5109 u84 84) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2411 63),Z5797,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3341,(R Z6940 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),Z4464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z5238,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2610 u122 122),Z6016,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3613,Z7283,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R (R Z7588 u28 28) u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),Z4723,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5504 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6409 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4135 u84 84) u93 93),(R (R Z7738 u28 28) u31 31),(R u71 Z366 71)⟩,⟨Z1384,(R Z5023 u14 14),Z1384,Z1384⟩,⟨(R u100 Z2282 100),Z5627,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6668 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4360,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1706,(R Z5150 u84 84),Z1706,Z1706⟩,⟨(R Z2450 u127 127),(R Z5819 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3412,(R Z6990 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z899 90),Z4584,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u38 Z1925 38),Z5283,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2659,Z6092,Z2659,Z2659⟩,⟨Z3671,Z7336,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7383,(R u1 Z12 1)⟩,⟨Z971,Z4630,Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z5421 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2732,Z6220,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7630 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1202,(R Z4931 u14 14),Z1202,Z1202⟩,⟨Z2194,(R Z5552 u93 93),Z2194,Z2194⟩,⟨(R u57 Z2935 57),(R Z6488 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4195,(R (R Z7766 u28 28) u52 52),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5047 u14 14) u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2336,(R Z5757 u117 117),Z2336,Z2336⟩,⟨(R u126 Z3207 126),Z6832,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4408 u93 93) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1793 100),(R Z5176 u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2501,(R Z5847 u117 117),Z2501,Z2501⟩,⟨Z3498,(R Z7191 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R (R Z7452 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4663,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5465,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6284,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4071 u14 14),Z7660,(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R (R Z4969 u14 14) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z5570 u93 93),Z2232,Z2232⟩,⟨(R u121 Z2960 121),(R Z6544 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,Z4236,(R Z7821 u52 52),Z493⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5071 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2384 126),(R Z5779 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨(R Z754 u80 80),Z4443,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1854 100),Z5219,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2547 121),Z5964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7252 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7523 u28 28),(R u65 Z63 65)⟩,⟨Z1101,(R Z4696 u117 117),Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z5485,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2842 63),Z6352,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4110 u14 14),Z7714,(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4988 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2269,(R Z5613 u117 117),Z2269,Z2269⟩,⟨(R u57 Z3032 57),(R Z6592 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4339,Z7847,(R u76 Z576 76)⟩,⟨(R u1 Z1675 1),(R (R Z5113 u84 84) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2418 63),Z5802,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3355,(R Z6957 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z4562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1870 100),Z5242,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2630,Z6036,Z2630,Z2630⟩,⟨Z3617,Z7289,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R Z7592 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4908 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5513 u93 93),Z2136,Z2136⟩,⟨Z2911,Z6428,Z2911,Z2911⟩⟩,⟨⟨Z387,(R Z4150 u84 84),(R Z7745 u28 28),Z387⟩,⟨Z1390,(R Z5027 u14 14),Z1390,Z1390⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5632,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3118 u122 122),Z6688,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z618,(R Z4371 u93 93),Z618,Z618⟩,⟨(R u38 Z1730 38),(R Z5155 u84 84),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3425,(R Z7003 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u90 Z910 90),Z4596,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1931 38),Z5290,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2663,(R Z6112 u80 80),Z2663,Z2663⟩,⟨Z3677,Z7340,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R (R Z7413 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4635 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5425 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2741 u61 61),(R Z6236 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4050 u14 14) u84 84),(R Z7634 u31 31),(R Z268 u14 14)⟩,⟨Z1207,(R Z4935 u14 14),Z1207,Z1207⟩,⟨Z2204,(R Z5556 u93 93),Z2204,Z2204⟩,⟨(R u57 Z2940 57),(R Z6497 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4203,(R (R Z7785 u31 31) u52 52),(R u90 Z472 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5052 u14 14) u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2345,Z5762,Z2345,Z2345⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4414 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1799 100),(R (R Z5183 u84 84) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2505 u80 80),Z5854,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3505,(R Z7198 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R Z7467 u80 80),(R u65 Z34 65)⟩,⟨Z1078,Z4668,Z1078,Z1078⟩,⟨(R u38 Z2044 38),(R Z5469 u117 117),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u126 Z2813 126),(R Z6300 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4083 u14 14),Z7678,(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4973 u14 14) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2237,(R Z5575 u93 93),Z2237,Z2237⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6560 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4243,Z7826,(R Z515 u12 12)⟩,⟨Z1641,(R (R Z5098 u84 84) u117 117),Z1641,Z1641⟩,⟨(R Z2396 u102 102),(R Z5784 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3323,(R Z6922 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4451,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1858 100),(R Z5227 u93 93),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2581 u52 52),Z5980,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3575,Z7266,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R Z7564 u52 52),(R u65 Z67 65)⟩,⟨Z1106,Z4702,Z1106,Z1106⟩,⟨(R u57 Z2099 57),(R Z5490 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6368 u31 31),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4114 u14 14),(R Z7728 u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5014 u14 14),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u100 Z2273 100),Z5618,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3047 121),Z6632,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4344,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),(R Z5120 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,(R Z5807 u117 117),Z2429,Z2429⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),Z4570,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5268,Z1897,Z1897⟩,⟨Z2640,Z6052,Z2640,Z2640⟩,⟨Z3644,(R Z7296 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R Z7596 u28 28),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z4914 u14 14) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R (R Z5517 u93 93) u117 117),Z2151,Z2151⟩,⟨Z2920,(R Z6441 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z405 1),(R Z4165 u84 84),(R (R Z7752 u28 28) u52 52),(R u1 Z405 1)⟩,⟨(R u90 Z1421 90),(R (R Z5032 u14 14) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2302,Z5636,Z2302,Z2302⟩,⟨(R Z3123 u122 122),(R Z6712 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z625,(R Z4386 u93 93),Z625,Z625⟩,⟨(R u100 Z1752 100),(R Z5160 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2461,Z5829,Z2461,Z2461⟩,⟨Z3441,Z7027,Z3441,Z3441⟩⟩,⟨⟨Z922,Z4603,Z922,Z922⟩,⟨(R u38 Z1937 38),Z5295,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2694,Z6172,Z2694,Z2694⟩,⟨Z3706,Z7348,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7437 u80 80),(R u65 Z21 65)⟩,⟨Z1032,Z4644,Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z5429 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,Z6252,Z2772,Z2772⟩⟩,⟨⟨(R Z295 u102 102),(R Z4056 u14 14),(R Z7641 u52 52),(R Z295 u102 102)⟩,⟨Z1224,(R Z4957 u14 14),Z1224,Z1224⟩,⟨Z2209,(R Z5561 u93 93),Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z6512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4219,Z7798,(R u76 Z479 76)⟩,⟨Z1585,(R Z5063 u84 84),Z1585,Z1585⟩,⟨(R u62 Z2351 62),Z5768,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3302 126),(R Z6853 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1846 100),(R (R Z5188 u84 84) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2512 57),Z5860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7216,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R Z7482 u80 80),(R u1 Z38 1)⟩,⟨Z1082,(R Z4680 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2062 100),Z5475,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2827 63),(R (R Z6316 u31 31) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4096 u14 14),(R Z7693 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z4977 u14 14) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R (R Z5581 u93 93) u117 117),Z2241,Z2241⟩,⟨Z3018,(R Z6568 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z525 76),(R Z4315 u93 93),Z7834,(R u76 Z525 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5105 u84 84) u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2406,Z5791,Z2406,Z2406⟩,⟨Z3328,Z6927,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z4458,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1862 100),(R (R Z5231 u93 93) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2602,(R Z5996 u31 31),Z2602,Z2602⟩,⟨Z3593,Z7277,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨Z1114,(R Z4712 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z5496,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R Z6396 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4122 u84 84),(R (R Z7734 u28 28) u31 31),(R u7 Z344 7)⟩,⟨Z1375,(R Z5018 u14 14),Z1375,Z1375⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5622,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u121 Z3060 121),(R Z6648 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4355 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5124 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,(R Z5812 u117 117),Z2438,Z2438⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨Z880,Z4578,Z880,Z880⟩,⟨(R (R Z1920 u102 102) u117 117),Z5275,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2646,(R Z6068 u31 31),Z2646,Z2646⟩,⟨Z3651,(R Z7322 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3877,(R Z7601 u31 31),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1189,(R (R Z4919 u14 14) u84 84),Z1189,Z1189⟩,⟨Z2162,(R Z5543 u93 93),Z2162,Z2162⟩,⟨Z2924,Z6452,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4173 u84 84) u117 117),(R (R Z7757 u28 28) u52 52),(R u65 Z422 65)⟩,⟨Z1427,(R Z5037 u14 14),Z1427,Z1427⟩,⟨(R Z2318 u61 61),Z5641,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3192 62),(R Z6796 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z647,(R Z4394 u93 93),Z647,Z647⟩,⟨(R Z1763 u102 102),(R Z5166 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2472,Z5835,Z2472,Z2472⟩,⟨Z3447,(R Z7036 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z941,(R Z4608 u117 117),Z941,Z941⟩,⟨(R u38 Z1943 38),Z5301,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u100 Z2700 100),Z6188,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3712,(R Z7356 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7376,(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4616,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),(R Z5308 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2714 u84 84),Z6209,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R Z7625 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R Z4928 u14 14),Z1199,Z1199⟩,⟨(R Z2187 u122 122),(R Z5548 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2929,Z6476,Z2929,Z2929⟩⟩,⟨⟨(R u65 Z431 65),(R Z4182 u84 84),(R Z7763 u28 28),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R Z5043 u14 14) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2325,Z5650,Z2325,Z2325⟩,⟨(R u126 Z3198 126),(R Z6816 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z687,(R Z4403 u93 93),Z687,Z687⟩,⟨(R Z1790 u36 36),(R Z5172 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2482,(R Z5843 u117 117),Z2482,Z2482⟩,⟨Z3472,(R Z7179 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R (R Z7446 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z1047,(R Z4658 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z5437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),Z6272,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4067 u14 14) u93 93),(R (R Z7650 u28 28) u52 52),(R u7 Z307 7)⟩,⟨(R Z1232 u87 87),(R (R Z4962 u14 14) u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2226,(R Z5567 u93 93),Z2226,Z2226⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4228,Z7814,Z484⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5068 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5775 u117 117),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3315 u127 127),(R Z6881 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4438,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1851 100),Z5214,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2535 121),Z5886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z7245,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3809,(R Z7513 u31 31),(R u1 Z44 1)⟩,⟨Z1098,Z4687,Z1098,Z1098⟩,⟨Z2076,Z5481,Z2076,Z2076⟩,⟨Z2837,(R Z6340 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4103 u14 14),(R (R Z7703 u31 31) u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4985 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,Z5610,Z2254,Z2254⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6584 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z545,Z4334,(R Z7840 u52 52),Z545⟩,⟨(R u1 Z1668 1),(R (R Z5110 u84 84) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2413 63),(R Z5798 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3351,(R Z6941 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),Z4554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1867 100),Z5239,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2611 u122 122),Z6020,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3614,Z7284,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z4724,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z5506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2902 u64 64),(R Z6412 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4136 u84 84) u93 93),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u71 Z367 71)⟩,⟨Z1385,(R Z5024 u14 14),Z1385,Z1385⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z5628 u117 117),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6672,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨Z1712,(R Z5151 u84 84),Z1712,Z1712⟩,⟨(R Z2451 u127 127),Z5820,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3413,(R (R Z6992 u28 28) u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z907 90),Z4590,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1926 38),Z5286,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2660,(R Z6096 u52 52),Z2660,Z2660⟩,⟨Z3672,Z7337,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7391,(R u1 Z14 1)⟩,⟨Z973,Z4631,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5422 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z6224,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R Z4932 u14 14),Z1203,Z1203⟩,⟨Z2196,(R Z5553 u93 93),Z2196,Z2196⟩,⟨(R u57 Z2936 57),Z6492,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4196,(R Z7767 u28 28),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5048 u14 14),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2339,Z5758,Z2339,Z2339⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6837 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4410 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1794 100),(R Z5178 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2502 u80 80),(R Z5848 u117 117),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3500,(R (R Z7192 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R (R Z7455 u31 31) u80 80),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4665,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2024,Z5466,Z2024,Z2024⟩,⟨(R u62 Z2790 62),(R Z6288 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4072 u14 14),Z7668,(R u7 Z315 7)⟩,⟨(R u57 Z1250 57),(R (R Z4970 u14 14) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2233,(R Z5572 u93 93),Z2233,Z2233⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z506,(R Z4239 u117 117),Z7822,Z506⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5094 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2386 126),Z5780,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨Z768,Z4446,Z768,Z768⟩,⟨(R u100 Z1855 100),Z5220,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R (R Z7255 u28 28) u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R Z7528 u28 28),(R u65 Z64 65)⟩,⟨Z1102,Z4698,Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z5486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z6356,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z337 7),(R Z4111 u14 14),Z7717,(R u7 Z337 7)⟩,⟨Z1341,(R Z4989 u14 14),Z1341,Z1341⟩,⟨(R u100 Z2270 100),Z5614,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3033 57),(R (R Z6596 u31 31) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4340,(R Z7848 u52 52),(R u76 Z580 76)⟩,⟨(R u1 Z1677 1),(R Z5117 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2420 63),(R Z5803 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3357,(R Z6961 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4564,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5243 u117 117),Z1871,Z1871⟩,⟨Z2632,Z6040,Z2632,Z2632⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R Z7593 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4911 u14 14) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2138,(R Z5514 u93 93),Z2138,Z2138⟩,⟨Z2913,Z6432,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),(R Z4154 u84 84),(R (R Z7746 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1391,(R Z5029 u14 14),Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z5633,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3119 u122 122),(R Z6696 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4382 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u100 Z1740 100),(R Z5157 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2455,Z5825,Z2455,Z2455⟩,⟨Z3427,Z7017,Z3427,Z3427⟩⟩,⟨⟨(R Z913 u84 84),Z4598,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1933 38),Z5292,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2664,Z6128,Z2664,Z2664⟩,⟨Z3689,(R Z7341 u52 52),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7418 u80 80),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4636 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5426 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2743 u61 61),Z6240,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z287,(R (R Z4051 u14 14) u84 84),Z7635,Z287⟩,⟨Z1208,(R (R Z4952 u14 14) u93 93),Z1208,Z1208⟩,⟨Z2206,(R Z5557 u93 93),Z2206,Z2206⟩,⟨(R u57 Z2941 57),(R Z6500 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4214,(R (R Z7792 u31 31) u52 52),Z473⟩,⟨(R u62 Z1504 62),(R Z5054 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2346,(R Z5764 u117 117),Z2346,Z2346⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6844 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4415 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,(R Z5184 u84 84),Z1805,Z1805⟩,⟨(R Z2506 u80 80),Z5855,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3512,(R Z7199 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3786,(R Z7474 u80 80),Z35⟩,⟨Z1079,Z4674,Z1079,Z1079⟩,⟨(R u38 Z2046 38),Z5471,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u126 Z2816 126),(R Z6304 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4084 u14 14),(R Z7685 u52 52),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4974 u14 14) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2238,(R (R Z5577 u93 93) u117 117),Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6561 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4246,(R Z7828 u52 52),(R Z518 u12 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5099 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2401,Z5786,Z2401,Z2401⟩,⟨Z3324,(R Z6923 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R Z782 u14 14),(R Z4453 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1859 100),(R Z5228 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2582 u52 52),Z5984,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3579,Z7267,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R Z7566 u52 52),(R u65 Z68 65)⟩,⟨Z1108,Z4703,Z1108,Z1108⟩,⟨Z2105,Z5491,Z2105,Z2105⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6376,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4115 u14 14),Z7729,(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z5015 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2274,Z5619,Z2274,Z2274⟩,⟨(R u121 Z3048 121),Z6636,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4347,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1694 65),(R Z5121 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z5808,Z2431,Z2431⟩,⟨Z3375,(R Z6973 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z859,Z4571,Z859,Z859⟩,⟨Z1908,Z5270,Z1908,Z1908⟩,⟨Z2643,Z6056,Z2643,Z2643⟩,⟨Z3645,(R (R Z7298 u31 31) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3874,(R Z7597 u31 31),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z4915 u14 14) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z5518 u93 93),Z2157,Z2157⟩,⟨Z2921,(R Z6444 u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u84 84),(R Z7753 u28 28),(R u65 Z415 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5033 u14 14),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2304,Z5638,Z2304,Z2304⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,(R Z4387 u93 93),Z629,Z629⟩,⟨(R u100 Z1753 100),(R Z5162 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2463,Z5830,Z2463,Z2463⟩,⟨Z3443,Z7028,Z3443,Z3443⟩⟩,⟨⟨Z926,Z4604,Z926,Z926⟩,⟨(R u38 Z1939 38),Z5296,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u100 Z2695 100),(R Z6176 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3707,Z7349,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7441 u80 80),(R u65 Z22 65)⟩,⟨Z1038,Z4650,Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z5433,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2774 62),(R Z6256 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4062 u14 14),(R (R Z7643 u28 28) u31 31),(R Z296 u102 102)⟩,⟨Z1228,(R Z4958 u14 14),Z1228,Z1228⟩,⟨Z2212,(R (R Z5562 u93 93) u117 117),Z2212,Z2212⟩,⟨(R (R u57 Z2948 57) u61 61),Z6516,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4223,Z7802,(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5064 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u62 Z2354 62),Z5769,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),(R (R Z6854 u31 31) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4431,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1847 100),(R Z5190 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2515 57),(R Z5863 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z1084,Z4682,Z1084,Z1084⟩,⟨Z2064,Z5476,Z2064,Z2064⟩,⟨(R u63 Z2830 63),(R Z6324 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4098 u14 14),(R Z7694 u28 28),(R u71 Z326 71)⟩,⟨(R u90 Z1317 90),(R Z4981 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,(R (R Z5582 u93 93) u117 117),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6572 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4316 u93 93),(R Z7835 u52 52),(R u76 Z526 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5106 u84 84) u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u63 Z2407 63),(R Z5792 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3333,Z6931,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4459,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1863 100),(R Z5232 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2605,Z6004,Z2605,Z2605⟩,⟨Z3594,Z7278,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z87,Z3841,Z7581,Z87⟩,⟨Z1115,(R Z4715 u117 117),Z1115,Z1115⟩,⟨(R u121 Z2119 121),Z5497,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2882,Z6400,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z361 71),(R Z4123 u84 84),(R (R Z7735 u28 28) u31 31),(R u71 Z361 71)⟩,⟨Z1376,(R Z5019 u14 14),Z1376,Z1376⟩,⟨(R u76 Z2278 76),Z5623,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3069 u127 127),Z6652,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4356 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5125 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2440,Z5814,Z2440,Z2440⟩,⟨Z3386,(R Z6980 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z885 u26 26),Z4580,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5278,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2648,Z6076,Z2648,Z2648⟩,⟨Z3663,(R Z7333 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3878,(R Z7602 u31 31),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1191,(R Z4922 u14 14),Z1191,Z1191⟩,⟨Z2180,(R Z5544 u93 93),Z2180,Z2180⟩,⟨Z2925,(R Z6456 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4175 u84 84) u117 117),(R Z7759 u28 28),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),(R (R Z5038 u14 14) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2319 u61 61),(R Z5643 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3193 62),(R Z6804 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4396 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1765,(R Z5167 u84 84),Z1765,Z1765⟩,⟨(R Z2475 u64 64),Z5838,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,(R Z7097 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z942,Z4610,Z942,Z942⟩,⟨(R u38 Z1948 38),(R Z5303 u117 117),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2703,Z6192,Z2703,Z2703⟩,⟨Z3713,(R (R Z7360 u28 28) u52 52),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7377,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z4623,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z5310,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2723,Z6212,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7628 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R Z4929 u14 14),Z1200,Z1200⟩,⟨(R Z2188 u122 122),(R Z5549 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2930,Z6480,Z2930,Z2930⟩⟩,⟨⟨Z436,(R Z4183 u84 84),(R (R Z7764 u28 28) u52 52),Z436⟩,⟨Z1455,(R Z5044 u14 14),Z1455,Z1455⟩,⟨Z2332,Z5755,Z2332,Z2332⟩,⟨(R u126 Z3201 126),Z6817,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4404 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1791,(R Z5173 u84 84),Z1791,Z1791⟩,⟨Z2485,Z5844,Z2485,Z2485⟩,⟨Z3475,(R Z7186 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R (R Z7450 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z1049,(R Z4659 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z5439 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6276,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4068 u14 14) u93 93),(R Z7654 u31 31),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z4964 u14 14),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2228,(R (R Z5568 u93 93) u117 117),Z2228,Z2228⟩,⟨(R u121 Z2958 121),(R (R Z6533 u28 28) u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4231,Z7818,(R u90 Z485 90)⟩,⟨Z1606,(R (R Z5069 u84 84) u117 117),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z5776,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,(R Z6883 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4439,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1852 100),Z5215,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2541 121),(R Z5918 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,(R (R Z7248 u28 28) u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7520 u52 52),(R u1 Z45 1)⟩,⟨Z1099,Z4688,Z1099,Z1099⟩,⟨(R Z2080 u102 102),Z5482,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2839 63),(R (R Z6344 u52 52) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z334,(R (R Z4107 u14 14) u117 117),(R Z7704 u31 31),Z334⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4986 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5611,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6588 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4335,(R Z7842 u52 52),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2415 63),Z5799,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3352,(R Z6942 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),Z4556,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1868 100),Z5240,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2612 u122 122),(R Z6024 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3615,Z7287,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z4904 u14 14) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5511 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6416 u31 31),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4138 u84 84),(R (R Z7740 u28 28) u31 31),(R u71 Z370 71)⟩,⟨Z1388,(R (R Z5025 u14 14) u117 117),Z1388,Z1388⟩,⟨(R u76 Z2284 76),Z5629,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6680,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z612,Z4363,Z612,Z612⟩,⟨(R u38 Z1718 38),(R Z5152 u84 84),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2452 u127 127),Z5821,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3415,(R Z6995 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z908 90),Z4594,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1927 38),(R Z5288 u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2661,Z6100,Z2661,Z2661⟩,⟨Z3674,Z7338,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R Z7393 u52 52),(R u1 Z15 1)⟩,⟨Z976,Z4632,Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5423 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,(R Z6228 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3923,(R Z7632 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1205,(R (R Z4933 u14 14) u117 117),Z1205,Z1205⟩,⟨Z2198,(R Z5554 u93 93),Z2198,Z2198⟩,⟨(R u57 Z2937 57),(R Z6493 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4199 u93 93),(R (R Z7768 u28 28) u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5049 u14 14),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨(R u63 Z3228 63),Z6838,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4411 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1796 100),(R Z5180 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2503 u80 80),Z5850,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3501,(R (R Z7193 u31 31) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7462 u80 80),(R u65 Z32 65)⟩,⟨Z1076,Z4666,Z1076,Z1076⟩,⟨Z2030,Z5467,Z2030,Z2030⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6292,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4081 u14 14),Z7669,(R u7 Z316 7)⟩,⟨(R u57 Z1251 57),(R (R Z4971 u14 14) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2234,(R (R Z5573 u93 93) u117 117),Z2234,Z2234⟩,⟨(R u121 Z2962 121),(R Z6552 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R Z4240 u117 117),Z7824,Z512⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5096 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z5781,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,(R Z6915 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z778,Z4447,Z778,Z778⟩,⟨(R u100 Z1856 100),(R Z5225 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2556 u117 117),(R Z5972 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R Z7256 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R (R Z7529 u28 28) u52 52),(R u65 Z65 65)⟩,⟨Z1103,Z4699,Z1103,Z1103⟩,⟨(R u57 Z2093 57),Z5488,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6360,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4112 u14 14),Z7723,(R u7 Z338 7)⟩,⟨Z1355,(R Z5012 u14 14),Z1355,Z1355⟩,⟨Z2271,Z5615,Z2271,Z2271⟩,⟨(R u57 Z3034 57),(R Z6600 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4342,(R Z7851 u52 52),(R u76 Z581 76)⟩,⟨(R u1 Z1678 1),(R Z5118 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2423,Z5804,Z2423,Z2423⟩,⟨Z3359,(R Z6969 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),Z4566,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1873 38),Z5244,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2635 u52 52),(R Z6044 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,(R Z7292 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R Z7594 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4912 u14 14) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,(R Z5515 u93 93),Z2141,Z2141⟩,⟨Z2914,Z6436,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),(R Z4162 u84 84),(R Z7750 u28 28),(R u1 Z392 1)⟩,⟨Z1392,(R Z5030 u14 14),Z1392,Z1392⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5634 u117 117),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3120 u122 122),(R Z6704 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4383 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1741 100),(R Z5158 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2458,Z5826,Z2458,Z2458⟩,⟨Z3428,(R Z7020 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z917,Z4599,Z917,Z917⟩,⟨(R u38 Z1934 38),Z5293,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2665,(R Z6136 u31 31),Z2665,Z2665⟩,⟨Z3691,Z7342,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R (R Z7421 u52 52) u80 80),(R u65 Z19 65)⟩,⟨Z1023,Z4639,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2744 u61 61),Z6244,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z290,(R (R Z4052 u14 14) u84 84),Z7637,Z290⟩,⟨Z1222,(R Z4953 u14 14),Z1222,Z1222⟩,⟨Z2207,(R Z5559 u93 93),Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z6504,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4215,(R Z7795 u31 31),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R (R Z5059 u84 84) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,Z5765,Z2347,Z2347⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6845 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4416 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,(R Z5185 u84 84),Z1817,Z1817⟩,⟨Z2507,(R Z5857 u117 117),Z2507,Z2507⟩,⟨Z3515,(R (R Z7200 u52 52) u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R Z7478 u80 80),(R u1 Z36 1)⟩,⟨Z1080,Z4675,Z1080,Z1080⟩,⟨(R Z2055 u36 36),Z5473,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,(R Z6308 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4086 u14 14),(R (R Z7688 u28 28) u31 31),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2239,(R Z5578 u93 93),Z2239,Z2239⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z519,Z4247,Z7829,Z519⟩,⟨(R Z1654 u94 94),(R Z5100 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2402,Z5789,Z2402,Z2402⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R Z783 u12 12),(R Z4454 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1860 100),(R Z5229 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2585,Z5988,Z2585,Z2585⟩,⟨Z3589,Z7268,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R Z7568 u28 28),(R u65 Z69 65)⟩,⟨Z1109,Z4704,Z1109,Z1109⟩,⟨(R u121 Z2112 121),Z5492,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6380,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4116 u14 14),(R Z7732 u52 52),(R u7 Z342 7)⟩,⟨Z1372,(R Z5016 u14 14),Z1372,Z1372⟩,⟨(R u76 Z2275 76),Z5620,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3058 121),Z6640,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4348,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1695 65),(R Z5122 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z5809,Z2432,Z2432⟩,⟨Z3382,Z6974,Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z4574 u117 117),Z864,Z864⟩,⟨(R (R Z1918 u102 102) u117 117),Z5272,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨Z2644,Z6060,Z2644,Z2644⟩,⟨Z3647,(R Z7300 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z7598 u31 31),(R Z164 u36 36)⟩,⟨Z1182,(R (R Z4916 u14 14) u84 84),Z1182,Z1182⟩,⟨Z2159,(R Z5519 u93 93),Z2159,Z2159⟩,⟨Z2922,Z6445,Z2922,Z2922⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),(R Z7754 u28 28),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),(R Z5034 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,(R Z5639 u117 117),Z2310,Z2310⟩,⟨(R u62 Z3190 62),(R (R Z6783 u28 28) u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z632,(R Z4391 u93 93),Z632,Z632⟩,⟨(R u100 Z1754 100),(R Z5163 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2467,(R Z5832 u117 117),Z2467,Z2467⟩,⟨Z3445,Z7030,Z3445,Z3445⟩⟩,⟨⟨Z938,(R Z4606 u117 117),Z938,Z938⟩,⟨(R u38 Z1940 38),(R Z5299 u117 117),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2697,Z6180,Z2697,Z2697⟩,⟨Z3708,(R (R Z7353 u28 28) u31 31),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z7442 u52 52) u80 80),(R u65 Z23 65)⟩,⟨Z1041,Z4654,Z1041,Z1041⟩,⟨(R u71 Z2013 71),Z5434,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2777 62),(R Z6260 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4063 u14 14),(R Z7644 u28 28),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4959 u14 14),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2215,(R Z5563 u93 93),Z2215,Z2215⟩,⟨(R u121 Z2954 121),Z6520,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4224,Z7804,(R u76 Z481 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5065 u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5770 u117 117),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 Z3304 126),Z6870,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4432,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),(R Z5208 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2516 57),(R Z5864 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3522,(R Z7218 u31 31),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R Z7499 u52 52),(R u1 Z40 1)⟩,⟨Z1087,Z4683,Z1087,Z1087⟩,⟨(R u100 Z2073 100),(R Z5477 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z2833 63),(R Z6325 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4099 u14 14),(R (R Z7695 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R u90 Z1322 90),(R Z4982 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,(R Z5584 u93 93),Z2243,Z2243⟩,⟨(R u57 Z3020 57),(R Z6576 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4319,Z7836,(R u76 Z529 76)⟩,⟨Z1659,(R (R Z5107 u84 84) u93 93),Z1659,Z1659⟩,⟨Z2408,Z5794,Z2408,Z2408⟩,⟨Z3335,(R Z6938 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),Z4462,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1864 100),(R Z5233 u93 93),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2607 u122 122),Z6008,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3595,Z7279,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7584,Z88⟩,⟨Z1121,(R Z4716 u117 117),Z1121,Z1121⟩,⟨(R u121 Z2121 121),Z5501,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,Z6404,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4124 u84 84),(R (R Z7736 u28 28) u31 31),(R u71 Z363 71)⟩,⟨Z1378,(R Z5021 u14 14),Z1378,Z1378⟩,⟨(R u100 Z2279 100),Z5625,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3071,Z6656,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z596 76),Z4358,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1703 65),(R Z5148 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u127 127),Z5817,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3388,(R Z6982 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z895 90),Z4582,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5280,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2649,Z6080,Z2649,Z2649⟩,⟨Z3665,(R Z7334 u31 31),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z3879,(R (R Z7603 u31 31) u52 52),Z194⟩,⟨Z1193,(R (R Z4923 u14 14) u93 93),Z1193,Z1193⟩,⟨(R Z2183 u122 122),(R Z5545 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2926,(R Z6460 u31 31),Z2926,Z2926⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4176 u84 84) u117 117),(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5039 u14 14),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2320 u61 61),Z5645,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6808 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4398 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1787 u36 36),(R (R Z5168 u84 84) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2477 u64 64),(R Z5839 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,(R Z7139 u31 31),Z3469,Z3469⟩⟩,⟨⟨Z943,Z4611,Z943,Z943⟩,⟨(R u38 Z1949 38),Z5304,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u100 Z2704 100),(R Z6196 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3716,(R Z7364 u31 31),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39811 ok39811)
