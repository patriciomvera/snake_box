import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s39178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8560289140584953397286) (lf 57349)) (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7822338331533634011208) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 828759097855049740) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 109960827576452) (lf 3375445) (lf 118759604551760) (lf 109960827576452)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 1117018059967332438) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805324288199) (lf 111063023042580) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 1507492) (lf 8486457122796149047324) (lf 1507492) (lf 1507492)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 7969714100451206758426) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236557) (lf 1116987273641295883) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 9150611975841031946284) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955625001034) (lf 8560181037701221892104) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410315186392) (lf 747687703466000420) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1204357) (lf 3244331) (lf 891813893100847152) (lf 1204357)) (node (lf 15369281669) (lf 136349911810076) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 1117002666804428872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214430691488) (lf 7453376395475658784780) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 112709673787525) (lf 3490139) (lf 8560262132181328658494) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 136354877866086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 765696606900404250) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 828747003898052630) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 8560009900915381501960) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315529777) (lf 891813891624452122) (lf 7315529777) (lf 7315529777))) (node (node (lf 87971467575436) (lf 1035927979182309430) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 8412634131997808754742) (lf 1597507) (lf 1597507)) (node (lf 6510321755) (lf 747674506507747340) (lf 6510321755) (lf 6510321755)) (node (lf 210014640652350) (lf 101166076264484) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 909823887121399856) (lf 2483101701)) (node (lf 7046750245) (lf 119858981978166) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874309) (lf 981896874993303628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 82468740972564) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3424615) (lf 8560262136579375169606) (lf 647185)) (node (lf 16040468655) (lf 8043600157037493141532) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 5534653800828964536328) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121032777) (lf 8560036930209727168534) (lf 8121032777) (lf 8121032777))) (node (node (lf 10256777044238822162438) (lf 15033171979) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 7527172396562072010796) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 8191102041038283653128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 6493992592248802672672) (lf 1859763) (lf 1859763))) (node (node (lf 10805829787) (lf 1026930675532202056) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7969786164642314584102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3342663) (lf 1071961177267748926) (lf 188423)) (node (lf 10994520702000933650442) (lf 13422477384) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107668906181) (lf 1117009263874195540) (lf 128107668906181) (lf 128107668906181)) (node (lf 1044961022799544484) (lf 972865486348091412) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 900805693153017884) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 101164196724744) (lf 16040714439) (lf 16040714439)) (node (lf 130857723248842) (lf 891795194960723990) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 102815008792731) (lf 1008892087766876188) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8265096202707324796972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987481672) (lf 101164197216264) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986667575) (lf 999900283084193824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1297089471455674384) (lf 1117009265149542484) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 117111747322053) (lf 8043735281518988918842) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 6272613637970259607564) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 7969876236634862157862) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3244321) (lf 8560081977201117233194) (lf 548869)) (node (lf 12013854883) (lf 1117018061242564708) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 8412634141893413404744) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212121) (lf 792710505600253964) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 352267) (lf 3490133) (lf 999917876880851032) (lf 352267)) (node (lf 90673421238057828838834188) (lf 15301640278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 131407143526567) (lf 891820483057057812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 1026906483659030556) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 8191029983444245594120) (lf 5839151123) (lf 5839151123)) (node (lf 7449927727) (lf 6272640667264605274138) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888187405) (lf 900819985864507399) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 8264979114614571089974) (lf 12819243169) (lf 12819243169)) (node (lf 12765570287405265141786) (lf 8781559980984648679432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058409375531192) (lf 6494019616045590200356) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1335431) (lf 3391789) (lf 999900284157935664) (lf 1335431)) (node (lf 3691372583) (lf 116559775957036) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (node (lf 6778806307) (lf 909804095912099852) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3318163) (lf 972885277557784644) (lf 95118293049477)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 999887086058979360) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121032807) (lf 8191048005539336503318) (lf 8121032807) (lf 8121032807))) (node (node (lf 46731190509587) (lf 13691314252) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 8043600165833586163756) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573217476) (lf 828752500516749320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1657384043480219696) (lf 7453340374375221149722) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 120957017759884) (lf 954865384912748602) (lf 120957017759884) (lf 120957017759884)) (node (lf 5570617411) (lf 8412670160794827784246) (lf 5570617411) (lf 5570617411)) (node (lf 6510321749) (lf 855760899175251980) (lf 6510321749) (lf 6510321749)) (node (lf 2105569) (lf 7969885242734605287460) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8781560002974881234992) (lf 4630618117)) (node (lf 3288637449) (lf 136351656640566) (lf 3288637449) (lf 3288637449)) (node (lf 57730333810761) (lf 8412697194487219961932) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304280644) (lf 101165404733460) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647199) (lf 3375473) (lf 1044953867785797712) (lf 647199)) (node (lf 12819226791) (lf 9150404801462079504412) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899593) (lf 792716003158392854) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 86871553228934) (lf 15436144742) (lf 86871553228934) (lf 86871553228934)) (node (lf 11584834534455804051498) (lf 8265042159511796252716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348821) (lf 7453250292487068925960) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 828753601639006240) (lf 958565) (lf 958565))) (node (node (lf 10671579287) (lf 981896878281670732) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 7822320309438543102010) (lf 55531042054213) (lf 55531042054213)) (node (lf 8265136760400524181660) (lf 6051225687487578062860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3195211) (lf 999906881764573252) (lf 1237127)) (node (lf 12550774955) (lf 126457259802696) (lf 12550774955) (lf 12550774955)) (node (lf 1044953874296258756) (lf 9150566961834990714964) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61029942616135) (lf 909817289648668692) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 8486403079600620503068) (lf 1532083) (lf 1532083)) (node (lf 5436465229) (lf 909801896485748744) (lf 5436465229) (lf 5436465229)) (node (lf 130857051963562) (lf 972859988790345750) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120409073885339) (lf 819749699509993516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1423171021246398492) (lf 981879282807259180) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 136904298930377) (lf 1071957875511640072) (lf 136904298930377) (lf 136904298930377)) (node (lf 136356019617974) (lf 7453340377673756033056) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10805813393) (lf 126453166162006) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853765) (lf 981886979388653626) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160269373646) (lf 7453205258689818394636) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326229) (lf 7969885243834116915238) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 1044936280029069354) (lf 286731)) (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8043735289215570313288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490593) (lf 101164465651724) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1400971) (lf 3178841) (lf 1071984267011932264) (lf 1400971)) (node (lf 130304007577771) (lf 125358956118106) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162635) (lf 9150621011627589025888) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407143297191) (lf 1044943972181000212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 10470088732) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 8486484144393913319452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569923) (lf 7453178234893030866952) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 8560036932408750424090) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129505521677) (lf 954863185889493046) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248493745) (lf 900819986804178998) (lf 17248493745) (lf 17248493745)) (node (lf 122610245066907) (lf 8191327221019652587528) (lf 122610245066907) (lf 122610245066907)) (node (lf 761917) (lf 7305703376888051138596) (lf 761917) (lf 761917)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7453340386469849055280) (lf 1597579)) (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 8486529204579442917448) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876195) (lf 8191327223218675843084) (lf 1876195) (lf 1876195))) (node (node (lf 6346382602072256233604) (lf 3473761) (lf 909835981749305414) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8264916049926136627228) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 999895882152001584) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032805) (lf 720658409120333846) (lf 8121032805) (lf 8121032805))) (node (node (lf 1243039678052057092) (lf 14227767307) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 7527109346167288709164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960776315076) (lf 8560027915313891016712) (lf 120960776315076) (lf 120960776315076)) (node (lf 811091) (lf 891797393983979546) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 1008908577555300363) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1026920777310191670) (lf 14161584323) (lf 14161584323)) (node (lf 6241820701) (lf 76971182817292) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 8560289139485441769508) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 8781623053369664536624) (lf 11074084997)) (node (lf 1333122667527847972) (lf 12482953274) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99135754527523827993837576) (lf 8486511192379956658252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 107598678076773038304034852) (lf 84667764260884) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1187975) (lf 3482023) (lf 8781695132953935151192) (lf 1187975)) (node (lf 3288719405) (lf 837755298369716252) (lf 3288719405) (lf 3288719405)) (node (lf 7449731147) (lf 7969624018563054534664) (lf 7449731147) (lf 7449731147)) (node (lf 1117020816129425608) (lf 909828289865531414) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 7822338316140471222316) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 7453277314084833198088) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 8560036935707285307424) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 1117004865827602443) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338139) (lf 828747003226963980) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 972878685722574886) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899020805) (lf 3391821) (lf 108863999836230) (lf 4899020805)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 1044953874296242312) (lf 8486529211176512684116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108203214782563847118798918) (lf 891803990382395412) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8043699236229295472668) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395977) (lf 1044909887320129544) (lf 53331750395977) (lf 53331750395977)) (node (lf 892973) (lf 8560289131788860375062) (lf 892973) (lf 892973))) (node (node (lf 120409073868947) (lf 918828891043889196) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309039) (lf 8265123224305089069100) (lf 4228309039) (lf 4228309039)) (node (lf 136354006204616) (lf 7453367386077380771848) (lf 136354006204616) (lf 136354006204616)) (node (lf 1693419988264583256) (lf 8191327234213792120864) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1008894837821505680) (lf 1026940568519524363) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 8412697184591615311930) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269275294) (lf 7453223273088327909388) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277079) (lf 7969903258232626429990) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3457321) (lf 909820588586516522) (lf 548899)) (node (lf 15369281699) (lf 10469687324) (lf 15369281699) (lf 15369281699)) (node (lf 113812943986883) (lf 9150539933640156676168) (lf 113812943986883) (lf 113812943986883)) (node (lf 1013431976714764448) (lf 7231979437793722482700) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 80999653353768227677749252) (lf 3342681) (lf 7969885257028256448574) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 126458870415456) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1044909888193232904) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 122052099571732) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422740499) (lf 12214919222) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 9150593952646429409308) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076869) (lf 828750301493461000) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449944145) (lf 828759098794573850) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127663780156267462668) (lf 1008906381149601846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750240546992) (lf 9150485880549023481910) (lf 140750240546992) (lf 140750240546992)) (node (lf 999920078253801626) (lf 675616911396077580) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1941725) (lf 8560081973902582349860) (lf 1941725) (lf 1941725)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7453376415266868084784) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 109963377180726) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 8265096220299510841420) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504007363) (lf 720658405899026452) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 999907975236288582) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 6863008536317934354460) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 111058526797898) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121032805) (lf 7305658333195195957270) (lf 8121032805) (lf 8121032805))) (node (node (lf 47832446984211) (lf 704523) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515703) (lf 8264979109117012951084) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8781559990880253329434) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 1035930178205564986) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8486484158687564480566) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 1071933684510261260) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 828759099599880230) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 909831590682116158) (lf 13221798021)) (node (lf 32438613270563) (lf 126456320278586) (lf 32438613270563) (lf 32438613270563)) (node (lf 110514274869385) (lf 9150621000632472748108) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474179749) (lf 765699900402040852) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302667) (lf 3539315) (lf 1302667) (lf 1302667)) (node (lf 401425) (lf 8486340029205837201436) (lf 401425) (lf 401425)) (node (lf 13893198023) (lf 720650709317615624) (lf 13893198023) (lf 13893198023)) (node (lf 16040878283) (lf 7453340372176197894166) (lf 16040878283) (lf 16040878283))) (node (node (lf 85231410240267290920763402) (lf 918820095219302428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 8486421102795223040044) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865737) (lf 855785093397463048) (lf 66526426865737) (lf 66526426865737)) (node (lf 974935) (lf 882806692772347936) (lf 974935) (lf 974935))) (node (node (lf 53328528777233) (lf 1008922871206674443) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907571876035) (lf 8265060181606887161914) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338079) (lf 7453178237092054122508) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 7453340380972290916390) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900799099506311300) (lf 3211601) (lf 111063023091786) (lf 900799099506311300)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1117012562409111638) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643239) (lf 909820588183601172) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 9150503880653881835548) (lf 12416606373) (lf 12416606373)) (node (lf 6510223433) (lf 6124994647185017716744) (lf 6510223433) (lf 6510223433)) (node (lf 1941733) (lf 828750302701420570) (lf 1941733) (lf 1941733))) (node (node (lf 8043618171440365453450) (lf 1008900883591462956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 52233044189211) (lf 7453376393276635529224) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956185305) (lf 6494001601647080685604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2886000675) (lf 1026943867054456843) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 8486511182484352008250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018337) (lf 747674509326467084) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 999890383050244134) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 828759099868315690) (lf 90117)) (node (lf 12013838499) (lf 1117015862219309152) (lf 12013838499) (lf 12013838499)) (node (lf 43435608825923) (lf 918844280918343752) (lf 43435608825923) (lf 43435608825923)) (node (lf 12986944728738600452128) (lf 7010555458514021908492) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1138699) (lf 3391829) (lf 122058139484240) (lf 1138699)) (node (lf 33538393350157) (lf 136353669906516) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 8412724223781565628506) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 12348686356) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 7453160220494521352200) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 6272631660065350516762) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537319477275) (lf 1116987274916986924) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819308721) (lf 7379535399074901999670) (lf 12819308721) (lf 12819308721)) (node (lf 12765570287955625000986) (lf 909801896888844296) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1153058410315186360) (lf 7969741127546529169444) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335429) (lf 3260715) (lf 909828291610361904) (lf 1335429)) (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 8265123239698251857992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859683) (lf 891789697402585100) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3162463) (lf 891820483728162884) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 6715389547731715719196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 84670247731226) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274597) (lf 7010456384819777716246) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013756563) (lf 12482723851) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237843) (lf 6125057697579801018376) (lf 121510599237843) (lf 121510599237843)) (node (lf 7047094321) (lf 909828290133966874) (lf 7047094321) (lf 7047094321))) (node (node (lf 120957017759898) (lf 1116992771199516683) (lf 120957017759898) (lf 120957017759898)) (node (lf 4765294659) (lf 8486421108292781178934) (lf 4765294659) (lf 4765294659)) (node (lf 6241869909) (lf 765688905285664780) (lf 6241869909) (lf 6241869909)) (node (lf 210014640521278) (lf 1044936279626416164) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630585349) (lf 3211583) (lf 7969903263730184568880) (lf 4630585349)) (node (lf 3288653833) (lf 123157516910646) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 1008918473160179788) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930162520133) (lf 738675003700232212) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 253963) (lf 3457383) (lf 8781650087062056714310) (lf 253963)) (node (lf 11745452199) (lf 8264961085922410414108) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 5903588682303826657288) (lf 1695823) (lf 1695823)) (node (lf 136904835916005) (lf 7453250300183650320406) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777044239291965446) (lf 15033524320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638710399003) (lf 7822320301741961707564) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151126) (lf 8560036922513145774088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 7453223284083444187168) (lf 1728691) (lf 1728691))) (node (node (lf 10805829783) (lf 1035937874786959432) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692867) (lf 8486529194683838267446) (lf 46734143692867) (lf 46734143692867)) (node (lf 14832804045) (lf 7305586270103599759372) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8191147093527231856678) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3457353) (lf 891820490707484740) (lf 319495)) (node (lf 11745468587) (lf 119860189937736) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 8265123246295321624660) (lf 119310502109321) (lf 119310502109321)) (node (lf 1062975421309026468) (lf 747687700647411732) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 855758700151996424) (lf 16040845519) (lf 16040845519)) (node (lf 130857723248810) (lf 7969885235038023893014) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 120407194837147) (lf 1026906486276390940) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124077) (lf 8412670155297269645356) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493385) (lf 972878683709308936) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130791) (lf 1044936279357980704) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455658000) (lf 119855827861590) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125907840344261) (lf 8265096210403906191418) (lf 125907840344261) (lf 125907840344261)) (node (lf 105784551419033653416149022) (lf 828750301761896460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 8191237165519779430438) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 909828291207708714) (lf 155655)) (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 47834057990211) (lf 8486421118188385828936) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025212065) (lf 882806691430170636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 614411) (lf 3359063) (lf 1044953873154637912) (lf 614411)) (node (lf 90673421238059478307602444) (lf 15435874390) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 127008828350631) (lf 107757508788244) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 1105931) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1116978477548617756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 8559964864919107715080) (lf 14698586323) (lf 14698586323)) (node (lf 909391) (lf 828753601236353050) (lf 909391) (lf 909391))) (node (node (lf 33537319477269) (lf 900819985864507403) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248542897) (lf 8412553067204515938358) (lf 17248542897) (lf 17248542897)) (node (lf 122610379350171) (lf 972852292208951304) (lf 122610379350171) (lf 122610379350171)) (node (lf 958557) (lf 7453250307880231714852) (lf 958557) (lf 958557)))) (node (node (node (lf 1597575) (lf 3440941) (lf 1044936280431722544) (lf 1597575)) (node (lf 6912598055) (lf 11543429164) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 8412724213885960978504) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913024067) (lf 8560199054298754662412) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479093893) (lf 3342687) (lf 999906875724660804) (lf 112710479093893)) (node (lf 4228259887) (lf 7822194192156302082076) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 101166210785318) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274569) (lf 828750302432985110) (lf 7047274569) (lf 7047274569))) (node (node (lf 46731190509573) (lf 13690830859) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960776315090) (lf 738665111048454152) (lf 120960776315090) (lf 120960776315090)) (node (lf 958547) (lf 8191210137324945391642) (lf 958547) (lf 958547))) (node (node (lf 1302559) (lf 102263910219834) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 8486457137089800208438) (lf 6644359235) (lf 6644359235)) (node (lf 6510321741) (lf 882782497342128140) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 972867685371740196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 972874282441506864) (lf 2483200005)) (node (lf 7046832165) (lf 109963645616186) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852041) (lf 8486484170782192386124) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678076773038304280612) (lf 855768595756695572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647215) (lf 3408241) (lf 1071975465952673872) (lf 647215)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 7231754255613330292744) (lf 7449747535) (lf 7449747535)) (node (lf 1117020816129425608) (lf 855785094336987158) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 100065692762246) (lf 15435874315) (lf 100065692762246) (lf 100065692762246)) (node (lf 11584834534455804051482) (lf 8412616112101741101100) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48934106603593) (lf 7969759126551875895304) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 7305658338692754096160) (lf 958549) (lf 958549))) (node (node (lf 12819095707) (lf 1008918475777507404) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 8043681238323460374586) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1044942878038360132) (lf 1368199)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (node (lf 972888033719779464) (lf 8412724220483030745172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029942616103) (lf 90165322481684) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 9150485866255372320796) (lf 1466531) (lf 1466531)) (node (lf 53331750412361) (lf 74772159561736) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 999881586957221910) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776339) (lf 837764098019508268) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1008900880974135340) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 7453340364479616499720) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2039929) (lf 8191264183819008819232) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938193) (lf 136348502523990) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 1008908577555529786) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708908190) (lf 7969714092754625363980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 8191246172719034187814) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 7453340383171314171946) (lf 548875)) (node (lf 6778363941) (lf 109961632350236) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 999900281742016524) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1663115) (lf 3211609) (lf 7453367415764194721854) (lf 1663115)) (node (lf 95119232770189) (lf 126458467762266) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9150621013826612281444) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 111056043720724) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 10470121500) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (node (lf 131407076245678) (lf 6494019610548032061466) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 33537050976269) (lf 100064618528822) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248493729) (lf 8043681236124437119030) (lf 17248493729) (lf 17248493729)) (node (lf 122610245001371) (lf 8560262102494514708488) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711431637323710524) (lf 7453277329477995986980) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335443) (lf 3522871) (lf 7305793455477668479024) (lf 1335443)) (node (lf 819750800901554310) (lf 126455380754476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 9150611991234194735176) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789635) (lf 8560262104693537964044) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3490145) (lf 8191264204709729747014) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 122058139672670) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047258185) (lf 7453223278585886048278) (lf 7047258185) (lf 7047258185))) (node (node (lf 1243039678521843716) (lf 14228217940) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076626847213796245654) (lf 7822257251347178405932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 6272640657369000624136) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 8191246166121964421146) (lf 811059) (lf 811059))) (node (node (lf 6375612447) (lf 1008908580441292858) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1116992771199778870) (lf 15235326147) (lf 15235326147)) (node (lf 6241755165) (lf 972854491231715340) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 6494019617145101828134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8560289146082511536176) (lf 13221568645)) (node (lf 1333122667527831560) (lf 119859250413626) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 99135754527527676485861384) (lf 9150593979034708475980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 125909316706469) (lf 972862187813158932) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 401455) (lf 8043618171436002656284) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 8559919828922833928200) (lf 6375989319) (lf 6375989319)) (node (lf 136355080093896) (lf 101165136740374) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 32437673631771) (lf 16644137080) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8043699245025388494892) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 7969786148149640167432) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 7453250305681208459296) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966841503) (lf 1117004867103031372) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 7822338323837052616762) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338135) (lf 7010456379322219577356) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899086345) (lf 3457357) (lf 972886383511928902) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 123158993305676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 909818389160312852) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 1071931485487005704) (lf 5436448841) (lf 5436448841)) (node (lf 7315693645) (lf 6051252716781923729434) (lf 7315693645) (lf 7315693645))) (node (node (lf 6862900449933387776138) (lf 918828887084204043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309023) (lf 8412697176895033917484) (lf 4228309023) (lf 4228309023)) (node (lf 136354476007624) (lf 882780299124572168) (lf 136354476007624) (lf 136354476007624)) (node (lf 1693419988130267224) (lf 8560262115688654241824) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1335331) (lf 1026940571136852058) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8486484160886587736122) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177917086) (lf 828753600296828940) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326231) (lf 8191264187117543702566) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 8560199070791429079082) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 123155772080156) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520195) (lf 981894675970048072) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397716005191840) (lf 7453340366678639755276) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 909831583702794302) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 136354475212896) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140365) (lf 7852392468) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 127550328799252) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570256915) (lf 12214255627) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 8486529180390187106332) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 7305631303900850290696) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449944113) (lf 7305703371390492999706) (lf 7449944113) (lf 7449944113))) (node (node (lf 88521223397517) (lf 1008906381418037302) (lf 88521223397517) (lf 88521223397517)) (node (lf 140750240546976) (lf 7822338321638029361206) (lf 140750240546976) (lf 140750240546976)) (node (lf 990912328639266970) (lf 693631310173995020) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17181802716) (lf 855785095276511268) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1089541) (lf 3506491) (lf 891809488611885104) (lf 1089541)) (node (lf 8486322024707295297670) (lf 112162400469046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8412670172889455689804) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 882787994900283412) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 3424613) (lf 1044943972181082182) (lf 139275)) (node (lf 11879702699) (lf 7379517370382741323804) (lf 11879702699) (lf 11879702699)) (node (lf 1062962225558880396) (lf 122053643190352) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032777) (lf 7453232285785140805654) (lf 8121032777) (lf 8121032777))) (node (node (lf 47832447049751) (lf 14630838362) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 8412553061706957799468) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 7453232278088559411208) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 999883785980477466) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 1116994970222805003) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 9150566945342316298294) (lf 14161633475) (lf 14161633475)) (node (lf 14832853149) (lf 5682272791614206427148) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696314450053) (lf 3227975) (lf 104465953325118) (lf 882795696314450053)) (node (lf 90067113590792198824411146) (lf 136351925076026) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906183) (lf 981901273039814740) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307497435301) (lf 855771894291628052) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 738665108095533064) (lf 14966972619) (lf 14966972619)) (node (lf 16040878251) (lf 8191210135125922136086) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590831888008332066826) (lf 954848892238331932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 9150503889449974857772) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769417) (lf 882806691161735176) (lf 66526963769417) (lf 66526963769417)) (node (lf 974903) (lf 891813892027105312) (lf 974903) (lf 974903))) (node (node (lf 1297054836638056464) (lf 1008922874092453972) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289283) (lf 8412634134196832010298) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232909938767) (lf 7969687071156861091852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 7305793449980110340134) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900799099506311300) (lf 3244369) (lf 999910180299456586) (lf 900799099506311300)) (node (lf 24741897609229) (lf 14227783764) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1026943867054456918) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726957799) (lf 909823886718533652) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 12349489316) (lf 8043735265026314502172) (lf 12349489316) (lf 12349489316)) (node (lf 5436416017) (lf 6493929528659879837704) (lf 5436416017) (lf 5436416017)) (node (lf 1941709) (lf 7010483408616565243930) (lf 1941709) (lf 1941709))) (node (node (lf 8043618172539877081226) (lf 1008900880973791243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 8486511174787770613804) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905947) (lf 891787498379329544) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956185273) (lf 828753601907441700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422871587) (lf 1026943869671735392) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 9150593969139103825978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332689952801) (lf 8560036924712169029644) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 1044926379995037734) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7305703380186586021930) (lf 155653)) (node (lf 15235063971) (lf 1035953267949748324) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 8043699260418551283784) (lf 47833655337027) (lf 47833655337027)) (node (lf 12986944728738332016672) (lf 7305703363693911605260) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 106507) (lf 3424597) (lf 127555697705040) (lf 106507)) (node (lf 90673421238059478307651620) (lf 14630469718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 8486511200076538052698) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 122058139484180) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 981870486714236956) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 675614716265152520) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 6493992588950267789338) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 837769590141796363) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 7822257256844736544822) (lf 12819308705) (lf 12819308705)) (node (lf 12765570287955624935450) (lf 8191264170624869285896) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1153058410315055288) (lf 8191102056431446442020) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1597573) (lf 3309867) (lf 101166881570864) (lf 1597573)) (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 8412697192288196706376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6913040483) (lf 7969885229540465754124) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3244383) (lf 7969885260326791331908) (lf 112710479126669)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 999883787524096026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 7453178242589612261398) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 12483387450) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 7822239236948668891180) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 6272631650169745866760) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657385143260479568) (lf 101165405175834) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 990879889489084556) (lf 1116992772475125814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 6241869901) (lf 792710503452540940) (lf 6241869901) (lf 6241869901)) (node (lf 17249018081) (lf 7453340379872779288612) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 8191264192615101841456) (lf 1409392645)) (node (lf 7046832167) (lf 125356540198966) (lf 7046832167) (lf 7046832167)) (node (lf 48933166948361) (lf 1026932871938097228) (lf 48933166948361) (lf 48933166948361)) (node (lf 55531981545509) (lf 747682203089190932) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 3539303) (lf 999910174259544138) (lf 385035)) (node (lf 12819226795) (lf 8412535038512355262492) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 6051162634893771505672) (lf 5436465227) (lf 5436465227)) (node (lf 128108608659657) (lf 7305703369191469744150) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 900814489246040108) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038389123694614) (lf 6494019600652427411464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135255098540210) (lf 8560027928508030550048) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819112095) (lf 954875280517398604) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 7453160222693544607756) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3490121) (lf 909834889216999492) (lf 581639)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595131529) (lf 8412697198885266473044) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 792723697592205332) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 8265042150715703230492) (lf 3691405347) (lf 3691405347)) (node (lf 44535523156041) (lf 882780298318872584) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723052202) (lf 8560181045397803286550) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 102814874558611) (lf 1116978477548142603) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 8486457131592242069548) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 999900281473581064) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 1071957877122252832) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829789) (lf 123151745466379) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 8486457139288823463994) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025195727) (lf 7010483400919983849484) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 7453376409769309945894) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3293473) (lf 101166478917674) (lf 548871)) (node (lf 12013887651) (lf 94568469331996) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 9150503904843137646664) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345490649) (lf 891813890684928012) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155211) (lf 3424599) (lf 1044957171689521246) (lf 1155211)) (node (lf 97318390292645) (lf 16643981398) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 108857020432404) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 100064886702087) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 8265123215508996046876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (node (lf 909359) (lf 7305658335394219212826) (lf 909359) (lf 909359))) (node (node (lf 51129505521685) (lf 900819990360948790) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248542881) (lf 7527172402059630149686) (lf 17248542881) (lf 17248542881)) (node (lf 121510733373595) (lf 999873890375827464) (lf 121510733373595) (lf 121510733373595)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1071957878195994672) (lf 1204363)) (node (lf 6912663591) (lf 119858310889516) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 8486511190180933402696) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024035) (lf 972854491232206860) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552835717) (lf 3408225) (lf 1044942872669454404) (lf 112711552835717)) (node (lf 7449485359) (lf 774704903586414620) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 909818392046288934) (lf 112713566560397) (lf 112713566560397)) (node (lf 860263) (lf 7305631311597431685142) (lf 860263) (lf 860263))) (node (node (lf 1243008891726479364) (lf 13691347020) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 8412535047308448284716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118761551708356) (lf 7969732104954111623176) (lf 118761551708356) (lf 118761551708356)) (node (lf 974947) (lf 7305793443383040573466) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 981886982677020730) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 6510321693) (lf 891789696731086860) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 1044925280483409956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8191327243009885143088) (lf 4630683653)) (node (lf 7046733833) (lf 112162668904506) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678058756990325784612) (lf 891797393312530452) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 1044957166320730192) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 7527109337371195686940) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 136355080093924) (lf 882806692101259286) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 100066162565254) (lf 15436177510) (lf 100066162565254) (lf 100066162565254)) (node (lf 11584825526706189451290) (lf 8486403088396713525292) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 8560054936911655288840) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 7453232291282698944544) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 8265042167208377647162) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3260747) (lf 1071964475802632260) (lf 1630343)) (node (lf 11745452195) (lf 116561923440716) (lf 11745452195) (lf 11745452195)) (node (lf 1044945627757707400) (lf 8486511196778003169364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 57731273252903) (lf 792724797103849492) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 7822338307344378200092) (lf 1466515) (lf 1466515)) (node (lf 5436465225) (lf 972852292208459784) (lf 5436465225) (lf 5436465225)) (node (lf 893029) (lf 1044917583902015510) (lf 893029) (lf 893029))) (node (node (lf 120407194820755) (lf 900814488306286599) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341815) (lf 1026915279752052780) (lf 4228341815) (lf 4228341815)) (node (lf 123159866671304) (lf 7969849198544423469064) (lf 123159866671304) (lf 123159866671304)) (node (lf 13872496543863466164312) (lf 972865486348484640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813469) (lf 1008926172627337306) (lf 15100813469) (lf 15100813469)) (node (lf 125908377247941) (lf 1026922976333447226) (lf 125908377247941) (lf 125908377247941)) (node (lf 123160269373598) (lf 6493992581253686394892) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211543) (lf 8560181054193896308774) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7453367404769078444074) (lf 286739)) (node (lf 11611185315) (lf 112160655638556) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 8412670170690432434248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441441) (lf 1044936278015803404) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155085) (lf 3227993) (lf 7453376422963449479230) (lf 1155085)) (node (lf 97318390243469) (lf 136354072559706) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 675614718748180488) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 1071967769371164692) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 8412724189696705167388) (lf 105015777091751) (lf 105015777091751)) (node (lf 981901281160872082) (lf 6125039683181291503624) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7449976937) (lf 828755800259641370) (lf 7449976937) (lf 7449976937))) (node (node (lf 51129237020685) (lf 100064886964278) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248428193) (lf 8265042165009354391606) (lf 17248428193) (lf 17248428193)) (node (lf 999920078253867210) (lf 8560289124092278980616) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105581) (lf 7969786163542802956324) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7453367408067613327408) (lf 1597587)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 9150620998433449492552) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789603) (lf 8560289126291302236172) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 8781560015069509140550) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 104461457031230) (lf 130305886822541) (lf 130305886822541)) (node (lf 860261) (lf 738672807629848598) (lf 860261) (lf 860261))) (node (node (lf 1237015) (lf 704519) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 837764094462738476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 6494001586253917896712) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 909811792493494298) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 1026922976333217803) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8265123229802647207990) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 999876089398591500) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 882809992917844030) (lf 11074117765)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 8486529206778466173004) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307766132933) (lf 738678302235164692) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 401453) (lf 8264979100320919928860) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 675614712372822024) (lf 7449731143) (lf 7449731143)) (node (lf 136355080077512) (lf 999900282413105174) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 50031738724379) (lf 819740903416971292) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 8191147077034557440008) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 7305703374689027883040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 116557561380948) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 918836584336949306) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 7231817308207136849932) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 1044936279760633894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 999907981276201030) (lf 9740205138888510980100)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 1026940568519524438) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777123) (lf 91264834125844) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8412634117704157593628) (lf 12550824099) (lf 12550824099)) (node (lf 6510223437) (lf 5903633718300100444168) (lf 6510223437) (lf 6510223437)) (node (lf 7315693613) (lf 6125039693076896153626) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043492070650799079562) (lf 954857684640038923) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 8486484153190006341676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117015867454554312) (lf 7969876220142187741192) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775456473) (lf 8560289137286418513952) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9150566947541339553850) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 7305658327697637818380) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8560199068592405823526) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 8560262121186212380714) (lf 1106053)) (node (lf 15369347237) (lf 125354795368476) (lf 15369347237) (lf 15369347237)) (node (lf 127007486189767) (lf 1008916274136924232) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 7305793435686459179020) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 8560199081786545356862) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 122053643190292) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1044953867785797652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 12214951990) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 9150611967044938924060) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 7453205256490795139080) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449747505) (lf 7453277323980437848090) (lf 7449747505) (lf 7449747505))) (node (node (lf 121506840682651) (lf 1026920777309929483) (lf 121506840682651) (lf 121506840682651)) (node (lf 140750240481440) (lf 8043699250522946633782) (lf 140750240481440) (lf 140750240481440)) (node (lf 999919527894007962) (lf 720652908340871180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 7449862207) (lf 891813892295540772) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7969885249331675054128) (lf 872488965)) (node (lf 3288653861) (lf 116560447045686) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 8486457149184428113996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859779) (lf 891795194289242132) (lf 1859779) (lf 1859779))) (node (node (lf 253969) (lf 3506533) (lf 1071965570347958342) (lf 253969)) (node (lf 11879702695) (lf 7527091322972686172188) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 130849736343632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 991337) (lf 747680006884605974) (lf 991337) (lf 991337))) (node (node (lf 10256632915856606773254) (lf 14630871130) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 8486340038001930223660) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 747672310303211528) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8191327230915257237530) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 1116994971498381370) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8412724203990356328502) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 5903633720499123699724) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7453277330577507614758) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3260743) (lf 999903583229689918) (lf 1105927)) (node (lf 10994466657705893576714) (lf 112163608428616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125705) (lf 1008922871206690900) (lf 119310502125705) (lf 119310502125705)) (node (lf 1062977070778040516) (lf 909815090625380372) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 7527172387765978988572) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 747672307484491784) (lf 16040714443) (lf 16040714443)) (node (lf 16040681643) (lf 7305793441184017317910) (lf 16040681643) (lf 16040681643))) (node (node (lf 85232590957989897477251082) (lf 981870490002604060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 954857684774584364) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691792317210438565960) (lf 891813890416492552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986798679) (lf 909828290536620064) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164884652048) (lf 1026937272601968724) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 8486421110491804434490) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087639) (lf 6051252709085342334988) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 7453367402570055188518) (lf 3293455) (lf 3293455)))) (node (node (node (lf 109960357789828) (lf 3260753) (lf 1044946176573243466) (lf 109960357789828)) (node (lf 33538124898317) (lf 123159530176596) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416455883) (lf 1035951066443415638) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 96762392346644) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 1507506) (lf 8265096193911231774748) (lf 1507506) (lf 1507506)) (node (lf 6510223377) (lf 828744803935240200) (lf 6510223377) (lf 6510223377)) (node (lf 1941677) (lf 7305631313796454940698) (lf 1941677) (lf 1941677))) (node (node (lf 1286173) (lf 1026915279751708683) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 9150593961442522431532) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909840411) (lf 7969885227341442498568) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956054201) (lf 7305658340891777351716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6644129827) (lf 1035951068926492768) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172895966150788) (lf 8486529196882861523002) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 7231889365801174908940) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293467) (lf 8191327237512327004198) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 7453277332776530870314) (lf 286725)) (node (lf 11476983971) (lf 1117018059967332363) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 8265060189303468556360) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 7453277316283856453644) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 221195) (lf 3473749) (lf 130854232637520) (lf 221195)) (node (lf 90673421184014633310388236) (lf 15033172054) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526599) (lf 909831583300042772) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1008892084881113116) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 7969669054559328321544) (lf 6107619411) (lf 6107619411)) (node (lf 909415) (lf 7453223280784909303834) (lf 909415) (lf 909415))) (node (node (lf 33537051025429) (lf 837769595577647158) (lf 33537051025429) (lf 33537051025429)) (node (lf 17248542905) (lf 8043618185729653817398) (lf 17248542905) (lf 17248542905)) (node (lf 12765561280206010400794) (lf 8560199052099731406856) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531562716496056) (lf 8560036937906308562980) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1204359) (lf 3326251) (lf 972878686393663536) (lf 1204359)) (node (lf 3691307043) (lf 112161729380396) (lf 3691307043) (lf 3691307043)) (node (lf 1035941177349128326) (lf 8486484168583169130568) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806339) (lf 8560181039900245147660) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3277151) (lf 8560181070686570725444) (lf 112711552868493)) (node (lf 3288719403) (lf 7379472334386467536924) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114897932) (lf 87968782614560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274597) (lf 693636811356061718) (lf 7047274597) (lf 7047274597))) (node (node (lf 945853788618670227) (lf 13422878792) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802505322663) (lf 819749695953223724) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 6493992579054663139336) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657385143260479536) (lf 999900282681540634) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 120956816408716) (lf 918836587893719098) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 101164465160204) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 891802891542118436) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 8560199074089963962416) (lf 2483134469)) (node (lf 7046750217) (lf 126456051843126) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 8265123241897275113548) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139018789) (lf 765696601867108372) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 3285391) (lf 999917870841004112) (lf 385055)) (node (lf 16040452267) (lf 8486322014807327686684) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 6124949611188743929864) (lf 5436465223) (lf 5436465223)) (node (lf 136904835915977) (lf 7453277321781414592534) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 819742003734659206) (lf 15301959780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 8043681230626878980140) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 828755799051681800) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 6494001599448057430048) (lf 991349) (lf 991349))) (node (node (lf 14966595743) (lf 112159246434380) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 7527172404258653405242) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832738461) (lf 675616915288408076) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3162443) (lf 107764488208452) (lf 1122439)) (node (lf 11611234467) (lf 125357748158536) (lf 11611234467) (lf 11611234467)) (node (lf 128107668906121) (lf 8486484175180238897236) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 891802890870751252) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 8412616103305648078876) (lf 1499315) (lf 1499315)) (node (lf 53331750412365) (lf 891787497707831304) (lf 53331750412365) (lf 53331750412365)) (node (lf 129757540335786) (lf 909809593470238742) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 120407060603027) (lf 1116978478823964700) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 9150539918246993887276) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 1044936277747367944) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781943) (lf 7305766425083811184672) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813471) (lf 126452897726550) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 9150539925943575281722) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 891803991053746214) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 999900283755282474) (lf 155659)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 954873077937373256) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179297) (lf 909828289194442764) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1269899) (lf 3490135) (lf 1071978769453793374) (lf 1269899)) (node (lf 97318390292621) (lf 123159932829786) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 972886377069330452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 792721505079361672) (lf 100064618266635) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11437512780695877238806) (lf 8412697168098940895260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916691) (lf 828747002958528520) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 7453232287984164061210) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477261) (lf 918834388870463542) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416589985) (lf 7822320307239519846454) (lf 12416589985) (lf 12416589985)) (node (lf 122610245066955) (lf 1044909887320621064) (lf 122610245066955) (lf 122610245066955)) (node (lf 892989) (lf 7010555471708161441828) (lf 892989) (lf 892989)))) (node (node (node (lf 1335435) (lf 3359031) (lf 7305766433879904206896) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504023779) (lf 999876089399083020) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3440993) (lf 8560262135479863541828) (lf 112711552966797)) (node (lf 3154468903) (lf 8043555121041219354652) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 999890384593862694) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032807) (lf 7453205264187376533526) (lf 8121032807) (lf 8121032807))) (node (node (lf 10182981046450943836164) (lf 14228185172) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960574963908) (lf 8191093033839028895752) (lf 120960574963908) (lf 120960574963908)) (node (lf 974931) (lf 7453376403172240179226) (lf 974931) (lf 974931))) (node (node (lf 2214846487) (lf 1008908577555300359) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1008906378532274230) (lf 13624713411) (lf 13624713411)) (node (lf 6241820749) (lf 909804095509004300) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 8560262117887677497380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8560262124484747264048) (lf 9463472261)) (node (lf 7046832137) (lf 116560715481146) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745161) (lf 8412724216084984234060) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076771388835266596) (lf 909811792090447892) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187979) (lf 3457393) (lf 8560289168072744091736) (lf 1187979)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 630578719991365640) (lf 6375989323) (lf 6375989323)) (node (lf 128108541542600) (lf 891813891356016662) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 819742003734659206) (lf 16644104312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834533905444192282) (lf 9150485875051465343020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287348809) (lf 828759097586614280) (lf 53332287348809) (lf 53332287348809)) (node (lf 991351) (lf 747685504442744864) (lf 991351) (lf 991351))) (node (node (lf 12819095703) (lf 1026932874555457612) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 8412616119798322495546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034767) (lf 6493947545257412608012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 101166210482214) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3342667) (lf 909835988728627270) (lf 1122313)) (node (lf 12550791339) (lf 13690912844) (lf 12550791339) (lf 12550791339)) (node (lf 1044953874296258696) (lf 9150593983432754987092) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61029808136231) (lf 101166210138132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 918820091662532636) (lf 12550856883) (lf 12550856883)) (node (lf 6510223439) (lf 999873890375335944) (lf 6510223439) (lf 6510223439)) (node (lf 893005) (lf 8560262110191096102934) (lf 893005) (lf 893005))) (node (node (lf 120409073901723) (lf 900814488306286603) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 1116987273641639980) (lf 4228341791) (lf 4228341791)) (node (lf 136354476007636) (lf 7305793433487435923464) (lf 136354476007636) (lf 136354476007636)) (node (lf 1693419988264583272) (lf 1044923081460154400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15100813457) (lf 1026940568519524359) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 8265123232001670463546) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926708908190) (lf 7010501415318493364236) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 909818389563260966) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 7453376411968333201450) (lf 548883)) (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8486457146985404858440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942040) (lf 1071957875780075532) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3277145) (lf 891817185193279550) (lf 42334217805837)) (node (lf 130304007577765) (lf 125359358771296) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 909801899371872264) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394278) (lf 118753162035220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 8486511165991677591580) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 7449976913) (lf 7453250302382673575962) (lf 7449976913) (lf 7449976913))) (node (node (lf 85837127663781805736280076) (lf 981884783653765174) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104465954111648) (lf 8412616117599299239990) (lf 104465954111648) (lf 104465954111648)) (node (lf 999920078253867162) (lf 8781695088973470040072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105565) (lf 8191147092427720228900) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597603) (lf 3391803) (lf 882802289357127728) (lf 1597603)) (node (lf 1035927981061849222) (lf 102266795671606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 8043735291414593568844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892579) (lf 693636807732150292) (lf 1892579) (lf 1892579))) (node (node (lf 7527046286980976582794) (lf 3375461) (lf 972886377069412422) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 108859503542342) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738633) (lf 828753600967917590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 47830836371475) (lf 1106006) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 8043618180232095678508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 828753600028393480) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 8560199061995336056858) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228112411) (lf 1026922978950807610) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 1044912086343385100) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 7453250308979743342630) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 891817192172601406) (lf 13221601413)) (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 9150611993433217990732) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132901) (lf 747685501624123412) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (node (lf 3288702993) (lf 8412553052910864777244) (lf 3288702993) (lf 3288702993)) (node (lf 7449862223) (lf 693629111150739464) (lf 7449862223) (lf 7449862223)) (node (lf 16040960171) (lf 1071957876451164182) (lf 16040960171) (lf 16040960171))) (node (node (lf 50031738740763) (lf 837755301926486044) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 8412634126500250615852) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 8560081958509419560968) (lf 66526963769429) (lf 66526963769429)) (node (lf 974951) (lf 7453277327278972731424) (lf 974951) (lf 974951))) (node (node (lf 53328528793629) (lf 981901276328181844) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111478853827) (lf 8043699252721969889338) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338127) (lf 7305604284502109274124) (lf 6510338127) (lf 6510338127)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79174032212100) (lf 3178833) (lf 1071965575314260038) (lf 79174032212100)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1035947767908483158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 1044926379994693652) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8486421093999130017820) (lf 12550824083) (lf 12550824083)) (node (lf 5436448785) (lf 6051207670890045292552) (lf 5436448785) (lf 5436448785)) (node (lf 7315497005) (lf 6272613645666841002010) (lf 7315497005) (lf 7315497005))) (node (node (lf 8043618172539944263818) (lf 981879282806915083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 9150566939844758159404) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 6272640672762163413028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 8412724206189379584058) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018385) (lf 7453232280287582666764) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 972868784883367974) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 855785096081817648) (lf 1138821)) (node (lf 125905692565637) (lf 126454307012636) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 1026930672914841672) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153045214564909216) (lf 7453367388276404027404) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 81000834017453136398098442) (lf 3440987) (lf 8781560010671462629438) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 136354743648356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132458639373) (lf 82471224475670) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 5903651740395191353366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 12482723847) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 6863008545114027376684) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 7969714090555602108424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315726417) (lf 882806692369694746) (lf 7315726417) (lf 7315726417))) (node (node (lf 121506840682637) (lf 1026920779927552054) (lf 121506840682637) (lf 121506840682637)) (node (lf 140749837828256) (lf 8265060179407863906358) (lf 140749837828256) (lf 140749837828256)) (node (lf 1810525) (lf 738667307118788620) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 909828290805055524) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1409359877) (lf 3309885) (lf 8560181059691454447664) (lf 1409359877)) (node (lf 2617548809) (lf 12214517814) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 9150539935839179931724) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859747) (lf 909809593067159572) (lf 1859747) (lf 1859747))) (node (node (lf 385041) (lf 3359079) (lf 8191327255104513048646) (lf 385041)) (node (lf 12819243183) (lf 7822239228152575868956) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 630578715964833800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860233) (lf 8191102048734865047574) (lf 860233) (lf 860233))) (node (node (lf 10256777031044682629126) (lf 15033491552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 9150422824656682041388) (lf 2039993) (lf 2039993)) (node (lf 65426780905495) (lf 7969741112153366380552) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 954873081494143048) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 828744804203675660) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 792724799251415078) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3293511) (lf 1044939579503476798) (lf 73735)) (node (lf 10994520702001000833034) (lf 116561655005256) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128106595147913) (lf 1026937269984608340) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062977070778040484) (lf 87966299193364) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 7822320292945868685340) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 792708304429285384) (lf 14966972615) (lf 14966972615)) (node (lf 15235375275) (lf 882787995705966614) (lf 15235375275) (lf 15235375275))) (node (node (lf 85232590957989897410068490) (lf 1008892087498440732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 8043735273822407524396) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691900407449987498056) (lf 909828288926007304) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798647) (lf 101165807829024) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 954865381355978810) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087631) (lf 6125039685380314759180) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 882796791798988838) (lf 3326223) (lf 3326223)))) (node (node (node (lf 109960827576454) (lf 3342673) (lf 1071967774337515594) (lf 109960827576454)) (node (lf 59926403964941) (lf 125358553464916) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 1117015860944044118) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777063) (lf 108863999754260) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 1458340) (lf 8412670146501176623132) (lf 1458340) (lf 1458340)) (node (lf 101553310987325458780586000) (lf 7231799291609604079624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 7453205266386399789082) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236565) (lf 1035922479140667399) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 8486529189186280128556) (lf 105015911309471) (lf 105015911309471)) (node (lf 50033349713947) (lf 8191246156226359771144) (lf 50033349713947) (lf 50033349713947)) (node (lf 136904835801273) (lf 7453232293481722200100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 1117015860944044039) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 9150611983537613340730) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944728738600517712) (lf 7453250294686092181516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 8560262118987189125158) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p39178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f404e5265a4ca051a933c0690292499601091748103014c040523b825a1f9e46387e68fb3017c066805f0fb2236c3f7923b0279498e1b68a4aa4c3215c3df47b580be022c3da9244a4bf48340f0525d874e11ea92dc74721c921a64768868a4b3024415d80eaa35304340f8485b819a46a409f47d5819a1f543ec88eb11b61efc42d80750012104292bc06b057a03aa92ac44309fd49360db80872499494e06b925181d20b7a927c9010f3d493608b8307239d492e130801502b1492601e809ca48b131402f83a72489491e02f9245886e104a3efc7df0199490e2fa81e0a48309d416f523f80be04fa91ec0d301ca0b7a91dc303046548e63e1887aa46f0f7433152358faa033246bc8f311ae1cda919c34506e948c62fa85e8908b231c422522f852a0b7a40ac0cd102a0782916c2bf23cd48ae08b81b501120d141838159243246ac3fc519b8746131c00d80cd23361eb2914c8a91049489e03481d1029148960db80872449214646d885090c32124430522586ea056442388a90ff946f68de80cca4471f5c066519d868a03348ce8158a20b033427f91050fa9488601f805f01ee05fc03a921f8fc604b28d2c1ff2349487602f80ef013201d490dc7c30f99486608b813c84b70d1412d52178b42141c2e68582a2f301ac8bc52158112096a909d1f304a2206447251f38e8e47ca908c901106f23cc41b520f80be03dc0d781db027a48368d58808a417231c411520986720cc2903c87f10921f4a902c25d24070264900c82511521f428ffc08d020e0a548e251fd84220bfa8fdc2bd046547e63b791f78f26237c47988f09033234440c47b98f7222228bcc2bd22f147d68a48600a3e71d3c3b751f192022276479889ca3df46ac41048e191c623823eec7dd019947b644788b5120d220e4798882a3d707b41ce51e98eb2174c3d151e783960e028f2c6a521e9478e171836d06951f8e3f188ed0f8146ee08191baa31701a40e7918aa3c30ce41c051df84ba03348cd881e903b23ac40e51dd8daa1a5a89ec0512279476e0e985f2a3b307e4337822ea3af236c40951d5839e0c5c0a651d390121f0e46d87c2829b01a40a651d1820601da8e7c061019a46a40a2483591fe20d28e6c0e707011f2e47687caa1f31cdc3c990f911a9472e47e87a2a3931d1c8b588fd8f2643e447e51c7a1be22da8e2c0550161204640891c391da207a8e0c1ed073d46fe0d68181019a026c8dec7d511d61f228ddc08d009e02c23dac861019a1ed43ef51b98fb203328dbc3a3236b033420987d92367236c42d4817902e22a442f51b1874e14f420b51af822e469a8d6d1a90199469e8d380cca357236c3f751a98fde236c3ec51a78fb644c409e47eb91d61faa8c0c0cd23021efa8d2c2c900d60c5411951a3918e1fea8d0c1b50279467e47687f690af23ac42b519d8fee466e47687d6a33320140ee519781fa076c0668815a30220120bbc08f02ed1fc63f888c7102946563f588eb0f7d464e0ed9191825a463e403918d91da1f8a3d9c7b3102d462e18b8146a3130afc8c3c10705bd461640b80cd0f661f728c1c463119d05ee047811d02f5460647587d4a2ff034c8bec0d5070145ee03582c922f307fc11948cf80ce01f23dbc7b7119d45de3a787a121c21db28bac10900ed45ce047817aa1cb1d3c872483387c2170c29447bb8f7620ca105c20904161d128acc5c722b145c6112830aa2df1b1c3c047b98f72239a8b6c0a509811ef646e87bd11fa45ae3a787a2a2d30b9c17e515f8f26180c8af88f0a2cf1d943d3833d0f0922be300874b0a0622bc442851ea2cb080402a8222a2c71d6c3d1482f91fe20ba8b0c0e90be1457e47988ac8ee31d1c3b8515d8b721e6a442c8e31109456e45088b51075226e47f889a911723fc445515983d202940d25157858a09ca8aac5c30dfe0fb425b51538df645462dc8485096d453e3cf872511fa23fc464514d8eda452e2ff914991c2238c45751478cba1e6429451458e96152c281851ca287008401a83f6a283080c100835ea27f019c0858076a27b019c233807c8bdb0ed42f644398872362c21a8d7c8f131e943c444398892363c21c8d7aa2771e9436a513981a6035c2f7513789be07442f5484191d6210289ac0d701ce07c2224c4490866360220fc06d083d000600480050002131c2198539082204fc899c85d2263231c3f8512f884244b633b86810e8944ae17482faa25303740718038a24f1bb43a48651224b1e4c45d88e311e9448e10182050e89448603684d9083d447e3bf8574a23b138c075511b8b7e12f288cc1c70bd5445e3d387888f0f1d8c3c351158212070c0f8511382124446033807680f30424033846300f1228e47588a2a21f16fc260510d8ad21e22885c7030f35442636a86cf0ec61d12883c06708ca01ea882c8eb10ed440e16087128bdb024c26c848a8bd317b407385e8a203088410c8038a1ff171c3cd50fd8b0243ee3c9889b21f323fc47750f7840e09ca87ac7470ede192c879c8df117323cc45c50f1850a43be3c9882d11a223da876c70321d716fc3cd50e98b42160a873c7470e9e1a6c34f86a10e0a43963b790e38f42438646e90df91fe23f286ec12502e9436e39f873b0d361a541658232a1b31d1c3aa8770a1af14342878038a1ab16842e690d38a0e1602250c6ef0b5612823b6c7470ed9) (ReplayFast.packedGroup 6 0x1eae3d5801aa02f0d140db82b106e93a9608b80612341209603591fa903f02448ab448b8126122a05cc08d017102d604680b4846701ac119423b80d608ea11bc06b046d08d60358234847301ac11c4273812209ca3ebc09121ed10860368420829f01a40a7407f80ce01fa059c08d016502c604680b0816f023405b414980d2052203dc06700f5109604790dc82eb023c0ba4173811e05ca0bcc08f02f1108e0368422881b01b421240cd876a448203cc05300f101de20680771fb240c4794901300c60aa404381f91d4a3da40d680fd202e386c13c818104ba207c41288ed11521f5c3e880cd013200ec01e804922ea35aa80bd03123a24a5276cc80903b53a9680981f91e52021c81882a91d0e3a9470d80f304f201140c292049d4b051c94b47fb8dfe1e6a0a3c0691d4901de20680770ff6051c78e8fbd200e381c04381b7056a0d140fc8261104a22a43fe901724324aaa0a3c14725323b6494d81f904864a3e1558d1d251e333276cc08705563edc69d8f4d1bee0d1407c8181007a09e476c4147a552051c94cd2a11e1d051e0e182ab00d206dc1a29299028e0aac0fc81112496090c674818519994a660448df71ce609e408a818504be482c0ac47fb881a1fec78e8fbd200e021c0db8345056a07e4130882511521ff494c92ab9eae4aac73d414b80d2052a955c087022a05fc0ac529980d2070c0a3802102224a623fdc0770ff64aa694d8fb6a54f18f401c482d91a220b23fdc0770ff64a9c95092a9055607e408a924b02fe090c68e52a9848633a2953c2ab1a763c3c7a680f9036e0d1473992a582fe4a8e3fb81da8ff701dc20687fb03f2070c1558069028e008408892992543090c688529f87261e6c37f8222a5330414046924b02fa4a623fdc40d1e1e070c0348147022200841a281b701120aac94f817d02b21fec463882305aa097a94fc105011a4a6605980b10fde07c2875c7a921d501de20680771e3a3ef48038087036e0d1415a81f904c2209445487fd23a2381c80b92191eae060492581151cf5486603481c3028d405e043811102b2061473d4077881a0aac90c80772406474480b929180a208f47c5501780d201f66ff8f5301fa3c5c04380631cf20114122807d2036117c2329019202e40542638499237d01de03182ab00d202240fc920323a201dc6ec8eff01e609e40d8825d103e23b43eb80cd047a09147838f3700a201f422f8f35098e3cba947c0f304f206049324077855607e49478069047a051c06980772516014492581151cd14a3e088924b25174a2c0c0817f1b5d4a2e6f481851cb94996044834504c2209445487d12496001404c524b811206dc1a2928f02b148661558fb71e1e02240db834524063d3407e91d11bee09e40c0825f104a22a43e887fd25211fde044880b100e231c47688230fee492a8e8c04f00d24742901c0690386499276cd20304bd1fbe3d490ec881b10343f78fd920623ca48098ed900c60aa404381b503f23b0c7b480fd24e6386c13c818104ba207c41288ed11521f5c3e880cd013200ec0249175a126019c03e84592136131c84a4ec3847a3abe9388fa49d4b013c8ba47ef8fde3c747de90071d8e021c0db8345056a07e4183929e8fdf49cc90c87ef1e2e3b0c6ff80f3047a3e2c9388f53030206dc409920d03b51fbe155808903f21fbc7528dc5036e0d14079827904c2209445487d10ffa4a2c7578181252302640028158a51749c411e8eb28fdf07e40448063055606ec183928b1bb209e412e882111b61fbc9408e4ea5170c1c0dd81f901120aac1a2929ea4330aac7db8f0f1d7637dc04481b7068a045c13c825f104a22a43fe8159030a39ca409c1b700c60c1c90c440da53210349458fbd1f6e34ec7878ebb01120d140db81172522057c0ac88131fe74a4c7a6481382fa15dc07c805f01120aac08291c5103e23b43eb8813019a3fcc261929c9027207c47687d710254716044808d04c2097c0fb8275238a3dfa948c117036e03e41a2808905561fe43fb87fb11b623b446387e5100e208c130825f000e07dc13a8f7f25223d340ed929382fe39ca948c055011a04140588e7302fa04b2945d28b252138fe043817d02b2045471f5291a5220ad404381b725424a6c80352338c2618543cd44e9838e183c0f8440da53210349458fbd1f6e34ec7878df7055602241a2805f01f206dc13c825f103e209447688a90fae1f44066924909d23fba409c0f900be0aac2ef80cc881b4a4c94c8087036e10347de8fb71bee0aac1a282792466097a206c1b7010e018c15a92a31aa2401c7638e07068a07e408b80ef007a0984410881f11b623b43d788130fae006c11780cd0742103433384c32072109e0368426a5470ad40db808725364a861a281f9253f0984919c81f11da210c919529d838e17ca94dc2431a914a667ec9297a0624a561218d6aa5273c3c948cd1104863c72947d20b04c14a3637e829ea417482c3fd528b860e3b1c1218d02908f22a44235289a0464a1e1218d5ea50b2dc4941c5d316d121be424886e8feb23ac3fa5281822604f293fc10d057a0b7a93ec1c301d549ee0ff8222a4f3034c06b85f2a4ef019c028807aa29f1aac8a747db8fb6033293ac04f222549ce027806723a149c60289112a4df014489f526d809e44fa915c063245549ae22f807aa4d300a40118076a37b)) (q (ReplayFast.packedGroup 6 0x462c46781111c41466e7148051035a021c08b88cf1c43119422f8e1f23363882925cccd008a33a28bac0fd0302412613c8f2e8da301dc36883851dfd1b4603e8fef22ea3d4a03ecf0f00fa3eda0fec07724e607f47de8f1d1aa20e147ab90411cf608fc1238f93208e015436888eaa08717f40ee503588ae107a7a6c0750f7e219c3d584c3098e132c1d09039209219f421346d18852110c21b844b206a40e482186590efe1b447a686770d02149417c8744a49304fc00dd1310035491e32c923f8efe1b520fed27303fa4aa2910c29b0f35478641a88d883fb48840fc927300ee07f406a80d3020a090c6888d1d19d206b4153817f022a46fc1a091e0a3f700dc1fc41fda44207e403182a7011249cc0468077048634446c18fef035a04040fe91faa46b1dfc2b95123a246088a906c5f90a6e0774906813ea44301f4787521d8a7a0512902c8672331476628d812ea3230b3438941fd8986132426384cb1b0a35e46c481d300da07f27f8d19103b93fbe03e81f9054e01dc7f791d91bd209e4079825d24521f447f851d983f20a9c1c28e0f1d0209e40798185008a3cba7f7c2431fde0e148ec51fb8fba48a416a825ca3b349d494451d185d20d7a8e2c667084d46fe0ac920b04c146f61a08158a363014488851578cda44861d18412a0631bf414e4ff19bd24a2c7f88e5c9feb13840754ff1808a02627f7d2731a393f7637688b49eff02d42e381a29e9b0eb422b83fa9a771bec3cd43c38dfe43fa0fec2cd01d501f603b807d1e9a40c48ab8d3b049e3fd41248f7f01fa0a9c02a81fd1ce6017c0d6808902fe045401f912103b6096440488050f561f0c3f283a100ea04bc21483c30a2e3f747f2c65907f507f6739929303f93aee3f0812c83fb3f340fe91d51d7532b60e7814c83fb00fc08a8fcd00be06b4656808906d623ac21481fd1fe23fbc3bf8443086e46c47ee8fe510ce0eb4261841ea3631f84402812f03ba145c2fa857483fb00fc08a81ad03fa1f84402812f0aaa07720fec7eb03fa3a928abd273206144be0d687cf2127202c0ed503181fa37dc13c81811ce60454022876181321cde3e687e5025914ce44d85cf0b010d1e1d683f883fb045c3f5881d118e097c12e87610a660d1c0fe830b0f761cda275c4eb03b93ce602381f71e5f0264900825c87670ecc1d887449d87015414d84b50169210e0dc886680fb01dc1c28fcc80ef01dc181912f00fa210a19ac185066901f6818912f1d863cbc03e4f3791e222cc2ff407da5360aa4033929100f93cbe761912f055240c40318077060602240fc9157104248a48eb822f047a090c122866721263ca477f8dd91e0e344479b80f103621f7479a870b0986131c79c87131e5e03548d0c45f24ed424e8978077060607e4154903122ae0914121823d24521f4441188451d86424c9478d6aa12746840798279202e3da47d2909d0302014404c88cf0092119484951a1a02e386a8abc25d22ae09e46ec4ec3a25e3b0c8bac23d04863e2c9388d489d8744bc818807706063b0c11e82431e0e49c46884ec383f20aa48ab8823108a090c80b8ec31ad5455e130825d068a09e470d5031a25e01dc8ab8303108740c478e9007068a0ac40fc8842a2af49cc897929b225e49cc03b929503f20aa418182431a220d14421d01704c2470c4214335822a23e2196c32d0e7a0cd240bc817082544be03b83031e1e3f647db8fbd068a0ac48978df704f2097c4118845202d44be7878fd91f6e0ac41a28fbd00ee0c0c9398d3b01f244bc7a691211ce544be7398f0f068a06dc897817d05620454912512f820a0ac48e28823108a0dd23ecc06b0fb144860d692a4a1ef0ac493250dd810a46f247fc0f1237d23ee036912e8f6b13343da48f98562492a12dc08904b523de07d925491eb022c92e48f3856a4932477c06523b123b626791b091d7045491048e3810a487221cc6a10871236e0d7928091a301b493548c7835e48fa461c4c7248d230604292488893112c224407580be01d2326c7490c99193e3a4864e82b3021c0ac409d810a027212ec08904b9056e043815a82bf021c0af441380ca104a04cc085013111e6045847888230194208441780ca105a20ac06508290576043815c845f018c117414580c2051209fc061027d05060308140828701840a1413d80c204f223bc08b08ed026e042809a813f021404f44a189ea1282290c74b0a41147e3a5851e84c30224130447b811611ea3b7c7470edd1dce3a387728a3b1d2c28e425f8112097a328c7490ca119263a486488c971d2432548bf91c62302446c8e3111920c647188309177238c45d48b591e623ba438c8f310e120a647988288f5f236c3d7489591b622523f2c8db0fc9219e47592348f5723ac3d5484b91d6219a41ec84b1079206e425881a9007212c40148b3916a22ca450c8b51141223e45a888e911322d44444875916a21d2432c8b510c9200645a880091572344461487391a221ca431c8d110c51ec647f87b0915323fc45f4849909222aa44cc849113121fe424887e90ab212442a436991520da2453c8c7114d225e46388969017231c40547ad91da1eb2427c8ed109d1e4e47d879291e323e43c948ef91e21e4a46cc8ef0f25235647b8792907f23d43c9473791b21cda3d8c8d50e6d0da641f836880371ec400d47af8f5e006a3d6c7ad0035) (q (ReplayFast.packedGroup 6 0x35c0868f5d20f2060471586d120ca09d402c8659044600dc72791b911fe1f0c246807508520fe2727c4cb098e41fc837867d192f115c21047d1857e0e247ae818124821b42299c4c910cd13ae03481cf01d5139608382bf047e0e0c9178f9e82bb01dc0ae8f2909ca06c42998efe89cb046c0ae80771ce6139c2998eff1bb200f427280750f8a202c64b81da89cb3bfc6ec803d055e02240318e4f0312076c40388050f96219c04d84e51e69139e0838533047e139c783415d823639cc03b815d01ae041c086911d09d6386c7b4909b03f20abc0318247213a1f447434e2b807a110c24c80751047486c04d47d1830200f404481151d76219c3d584cb098e0e84715909f212a01d433e8429084113ae88e82af03f20224031834504c2208441191c30f86468c405922325164104002811500ea39742758e9282bb01dc0ae81b7223a0e3c82c415d823639cc11f807702ba1f4482c8e1b071e3da474381811c7f00f408a91928fa301dc739811b047e057415781f9068a0984410882324521f0c8d1880b0fa238fc9459041000a045403a8daf1cba026c0ee84f11d2538fe73981f900ee046c11f815d066b0e3c19a8e0e82bb05747d29059108b47fc14a8055016a171c1c781a282bb0abc0fc808900c60d1413088211046470c8d591a3108a488c4098e3f1d2a39a4820815d02220d147ab90170bbe0c0c7b58f0f83a2053a734c17d23fe3d0c0bf8e689d670e443cd4e9580d2130c04681c301d60b04759817d2082045474a84cb1d253ace8ff838f1f3d38fe1a28eb31c7e47fa3bcc7790da93abe37d86e6866b0cd474044e7a3fe0a5402a8f7e823739cc03b811b09ce38a61c18f2289cf139c2e7c3831abd139e2e784e69b0b462c3fbc0212221173e1c482af0706173c71487f69a3b18c432e47f7a4de3e7a2e7c1811eb9139e93983831c1d046e73982af03f2022403180770236042c083810d1a2235ac68e8ccd223a360c1a281810fee46fc130904503ba00148e187c92446139c04d411b9ce60abc03b811b1a2214cc77f926d1bb2173c64bc1891c9d173e714926f1e0d14ce1c78f22823739cc15781f90112018c03b85cf1d5e44747878d85192e35ac68e834511f243dc82287f704c2001408d827d04fe1f240ee88232386026c2d591a324462364299815c9b0b0abc7148d8524de3e926c2c2af1c523612787c09525153abe0fc8d791d5e35ac19a8ce89d5f0abc7148d851d5d362616082de9b0b07e419a926f1cd135e60c2838f1d01173e73982af03f2022403180771e1e466c88e901b1ad6333468e8345245602343fb82611a06077441191c300d217d48d1922302ba130c2bb85cf1b0a074489b80eb1af20b0426a8d88a03739cc0fc901b208d466e7878e7303f2466c8edcd6b11f20454674519b9e1e39cc0fc9275208f386c47c81151b5d3f6682c81f911f204547404f0f80ee39cc15781f90112018c7879047223a466c6b58ccd068a02347ec8261053220848e191ab2446204c2618d0300d203ac0e88d8509ae3fbc6c4519ba4da4a2a823cf0f1ce60abc0fc808900c6411c6b58ccd068a06dc04682611042470c8d592231026130c681917580d249f2823ce73055e07e4044806300ce49d470d8345036e098441091c32356488c40984c31b8a070c075835d12493c3e0be80771e1e411a88ec1b7035a3da2823c2db1fb24a2a811c8211fe746ac4094fd982fa46ec7dbcd1d02fe33a2787c07705b60e3c70791bb1abd39ce03b8e7307063f32739cff31f6e3c3c7ec90471e1e3edc7ec8ff31ce604548228eba9fe73c3c7f9902300ed424e1c5879aa093170c3cd5047800a001c47c5045868a0ac43fa881d208200541305041868a06dc0ac5023871e3f3280dd26d00ed40561bd80eaa00f074c7034fef8e263ef631b86e69f2717f427f4f57835a4a8a7a6c3a3082101f637e82a080ef01dc03e90229e73077404d8f1d8f96201a03ec07700fa402a763c3b307f539ee27191909c0f0b3488e4d5189be10322edc6310dcd07f63f287cc80fb01dc791807d03f20aa40fe827904ba48a4079808900c601dc7f781ad030245d43ee86d1007601246af906520f2131c8378459119d100e91c84fe83fb01dc707807d00ee49cc943409fa3a6077203bc07703fa027c7de8f1d200e381c1c28f570bb635442018e7a88171fd40ad4403855e07e40c0803d01e206b40438063022a091c8238ebb0fd61eac433840b08063b1a715c0f121261f12201c4c3074223ac8c584290806048408f88fb2071102e26183a1118e102c81c841f08523d3482045db9c0e3ef41578f1d1eae06040788e291cf601147de82af035a07e408a91bf06823e4c028808700c63aec3f587f510ce056c71585db027e3b1c0e7917d2221176e2bb84c30bb6476c8224e2b86060c5c09e8ec69c5309ec79c46d1807a03bc797409f83fa01dc03e82a90da2027c78b8dd903f2393c710c0fd03120114824409f8486027c6ff8d491c4200ec0249015119e1194122901a9c43027c6ff8d4901fa08f41228f8b2036014480c8181119e119489790151be3126404d409f83f206b404380fd0552018c11e82451be2492c71082790302011412e8823238648a440592230fa2077404f84e71d25388601d8e2b1b5e013470f8465119d37c60d6808701fa45d46668e2b1be20144714919b1b8a) (ReplayFast.packedGroup 6 0xbfa6e9c08d011e37946e947bb8eaa1eea6f2d30d1cb606146f24dd39ba63bea724c29705bd23a6046808f1df237440c48e488f770c343b887bb11d14c6e0aa91e106954c5e04980910dea4c5a8e4c5cb06da472298cc5d10b05486e01e80752436230298bc5db133d4c564c8855713354c4e3dc851ea62300b406c814ea61f036c06782dea4ab1edc46a500ba01620fa7abd2550a39392e3a38f569ba7392c0c48dd2a61b05fc0c08da89bd706146f5530b8586081c11a5309a32a04f2983c2bd26014c1602b80b4a6071cb43988540841f08341078744a60307fc11a52ff8c1e17c297ec06303ea1eaa64bc3ad192d4bee3378414a5f3093c7ea52f7856a06fc8dc52f58642053a70dc48f0932386a979c107051e02d2978c1cb06aa05ca977c7570f414bb608692eb838a03aa974c5bf09561e6a973c10d25cb071c07552e389c21032970c2bb051a4b7e1008272a5bb1bb495052db8d621944879876ea5b3124c2478daaa5af1c9c96ac7b711c9393e7278410a5a747c42c152d18dd21bec24547e3825a1f8c03a52cf84863682966c03d0926026a965c57d08ed480613c809924024852964c8b311e1476602691d8a58f024416280eaa58b1bec37152c3859208ca95fc4450a364afc03a52c18226045c6cd52bf8fc604ba95ec3ad00ae12d405a870107f9216e030885aa577016401c46398c721d9c3a252b985ba1c0c053829ea56f0a9c0fb827704b94ad626a866908254ace0e4811d029d0ffe26c83fea35b06bc8d68142a5630d5440f429985324abe08380b4a55b0ddc1778358a5570db486c90e10f454aa62e380af03514a9e15f8380a54b138c88152a3a1be1e7a457c7910a9222ba950c6250c954a6e28185490a3d4a6633988a9116d22162818884a52f1e442a492958ba647a4949c601252322cc48348858a9247a428f888512054a3e2de879aa51716f478e52898b7a14a2943c33f25030ba417e527d8a521cfc32e48338a1620ca93ac50b0a510ffe1da842087eb0fd401283fea4db23543db8728a4d71e9c3cd526580ae12b4930c3af07ed49763a08662a4ab2224478524d8df21e6a925c5d12483168430052398b6e142c295522b910622e432487310a3916262ee8588a3df0f048a951db8a1614ba8dfc21d05fd46ee10e919d85d20bfa89bc5b90e9e18c42428595226e1b828cdc7050f3d451e3d48616a26f1c142e5879ea26709a41af511d8b96165a883c6b10edd43de31886e0a18b16d478e509f8f5207b41cd509d86d60d6a84dc5b9090a165284ac5bb208d41fe45685fea08f05a42cb501b87ce451a80cc6350071404e38c879e8b0b17442c2500b910a147a7f9c74f0ee13f661f184c09f6f13d47d2c6ef09453e7e31a863300713e2e2ab851d078213027bfc50b0b293c1e2d18f069ed7238486c4f698dd61e6a7aec2690dc53d5e8fb876c9ea709a41ac4f4384d23cbe17483589e57022c04284f509453ca690b889f1e4723843b84f1d8f521e6a78bc2e306da0d3a783c5050b0d3bfe162835523cd3b6e04584d110cd3b46046810501d53aee2dc859a9d530eb422a841e9d47015c0594e879d4606d47434ea39d523a8c0de8f2a9d5306ec0db81bf1d513a5647c8ea89d0f06e40db8eda884b1f2c42c41eb89be0704212859103d617aa476c0610a7a23b489981449d03062404c437585560dd273cc6370dc139ce15587dd108e0dd2734c5c10351397602184310826393e93080749c7f013c0594e29839204740b9461f8e0612fa212c5910849186630f87970c3137fe04c8f1d03b937a609182e902e537660858d7980a6441a6b5c1bb060e04f26a4c65907f20ff423085b70a55344611182eb05f9340e15781f91e5d23fe07a8049093202722edc6f90bb523e60b98177024a1652368c1d30be11a3631f92a68d0f1a1c26484d321611a1e86284c72165139e343868d0e890ee62e2879a866b0c1c80b415d87720edc3a2411b81120ac48ce40778236057403b8d4901f6406203bc15d023601dc19a8f5301e249b46ff433582ba046c93a8dff01ea40620aec11b1ce601dc0ae80ef066a139c6ec43358236057407780f71ce601dc3688de9066a0e2470d433583f20cd2368c11b02ba01dc47c80f70da123e608d815d01ee39cc0fc80bd017e01dc47c8f691cba0d1408a91bf02fa47fc11f8f4291f3057473981f9023602f405f8077047e0e3c82c8e811f3e0d1408a91ff02fa46fa2e7c3950f35057608d807702ba34449368dd901ea3cd20aec11b00ee05742e783830712383c0788f5c8b9f49cc2e7415d9ce607e408d80bf00ee05748ed88ff24da340c08a88f91c3603c47b44d039cba03c46d748ff9ce601dc08d80bf02ba3f641c7807682bb0574945926d1f6d05760be8d79071e057470781471abd05760fc815d03f235ac6818345102647bc130415d9c1e46ec13a825d104241647f98ed0823701dc08d88ff02b92116282858082bb046c805811b202639cc0ae8077047e3c5c0db8f171f1621146ff8e79030a0e3c71f8f52908b041c422415d823601dc0ae88ff8706402a272c2e705f5057603b811b1a92404c8058f1724da37fc73c8185008a04540db838f23263d4a08dce7300ee046c0ae8e2909ca06b4368c3830da11f4626f84268da30e247ae44e5855e07e4044806309ca08fc12383831c1e3e7c83e803d0fa2)))) (q (q (ReplayFast.packedGroup 6 0x23c0a985db12b627744e286f5012e16cc6e8815513ae47242cc4153922e247413b894300ee15fc2d8875506c61d1c04980910bb6256c4e486eb116a237c0a99107139d054e018801f012602442ed895b07fa09dc046808f012e37440aa81530b36095e3a182fc82a7025c2d883630e8e22d446f88f110ea024c04885db26220234041808f13e60f2c86c8dfd1b82129c70f8dd50a9a095c08b84c509ee054c42d49c985c61d541b1874701260234048808f0dca1b9c382873f0c46166c4e486f7012e374446c8155263e273686f87a092b7024c04689628aff09dc049808d12b615fc4ac89638df612f22bfc3630b5e024c04885db12c60f2c358912704220c0203bc917123a09dc4a189cd0b7e16d42cf879905c61d541b1874700ee024c04889d512b6257428286e70c4643e203bc2e306c61d543a380db01260234048802f011e176c37386230c6e08ec03b89c90dee025c41f90f91ba222ec2bf89d713e61ac41e5864893933be44e290f90a0a27224edc3cb1ba927362cf879905c61d541b18747012602444ed89cd0b7227b428285db0dce27ec31186f521f1273613b8961139a025c4ed8093011a00c400f80910bb627ec1fe83cb1c15250e0d289429267222428e491d922e247477d893293ab024c04889d49df737dc48949d58dea251e2ed8962926709dc4a389d51df616a44994efb9266155c1b187470126023486c88df116a1bac37b8ef91cb7171c25e49d584ee251c4ad85a90aae2752699c0dd01b6024c04887951df527561b18747012602442ed89630dea3daa4a3c5f506c61d1c98b89551bee4c544c885a911e22224459808d011e251c0ea81a0928f16a4049808d0c0e4c8c2e385bb131e265c28289470a39247648e8d330b5a245c1b1874704ee396c37a88b511be3c0c86c855113a93c0e13b89171a661d1c2d683631cb61bd43c9883d05c63c141b6834b02aa24f274fc7130dd1396e04980910bb617d406e80d9011e277478289f30bde05542e88f269a6716b448b83630e8e024c04885571b9e24743aa877111be237445a90df0dd61bd43728d331c8f1c143d04e0f916a374e46f87729b7b0d8c3a388e711e2436498b49478932123c7074277a6220cfc4a982771b7a251c48b49a78f2620f48f14947811a02444a38dd3133e1bb44d3895506ca38dc2d885a713223c144cb4e378e9e39624a3ce1b01b600bc119838f070637844d386fd0eaa024c0468091054208444a388df117209ec4b186b10dda192c31186e69bc302340488dd38e024c7213dcde11ba60d1413d4e1b811a02449464def8ac614a24a3c76f0d62251a6dec27712d64c4419f8953130e269c4ab875501b60234048802f011e08cc35e932d11ca20644d582110dfa0a7c1678383071e09446e9827b060e38dc0bf81851b7926ae046809100f9269e0468091011e06840d3838f0f320a7a13bc33f12a64c4406d802f04ee261c1198def034a26cc4d58df711be269c4d44df7811a023c6e2c5c5034d0696046808f0349269e4418093011a023c4d585a90aae239c4598e47135a141428e81a1034e07541c285c70c0e269c24784991c3637141838df69c8f023404785bb034d37be701874712ae0d9c6f789b30b5a47dc4d5d0d90aa226aa701c09301221bd42ed89b69bdf255c1b387550e8e1ea470189a90b6237bc4d685b50f3626ac3758e398a9a34326f7c2751bde396a701c7a90eaa3c142de89ad0f3637be2d383670dd639626f6ce550302367a6e7c0930122176a6a2c74706da4392699c36d133d09ee046808f1d3e374a13bc27b04ed34963aa875113413436791883e84f71e6413a8e5a84ef0cfc4a982750126007c048802f1bda0e3c88982771b9e036c01782330122023c7848f130486343213bc01f22260e3c06d802f0466024413b827b1a4a351469982491f65351611f823d1a89349606d802f046602447bb8f890486349213dc27707261e6c00f838f005e09d4111865701221af416a900884ef0e141c782750126023400f8091005e0d1413b91e11bdd09de13d82771c0537b619f89532656391c781827501b6033c99082df261e37b43aa8e3912a937b604980910bb6037406d8ded265e1bec77d532f92b205544e44ded8dee4cc46f689f2a61f037406c8093011e17c42cc4f8f8e860bfa781c2750126007c048802f1f1e4c3c6e7cdcf23c23c0a7c7cde11225373e046808f04f609dc6e74def9bde09e47c74e598e8e4cba723c7a904ea036c06c80cf05be0e041ce4de18122391c6f08181030a39626f0ce47011a02446d1817f1bc137b6046933112ba025c16a82131bd94cc61b187470b4a4cbe8fb932ca61f09d4987532d8d7a1dba0d2c5c103da0692995c27526461e6472d5329907e4c9e4708ff29cb7024c00f8091005e396a7b5cf6b107d3be604980910dea3be2992c5050a3d3c16049808f0b6e4c9271cc155132d38de71b8d99030238e2781c08d0122023c6e48f0304f23c12992c50b0b354c8e046808f034d4c86049801f012200bc8f0c5db04453bde2ed8a089d3f3bdc1838e371d3e06246dd46758cea1d1277bc08d011e3bd472281891b953286048808f069a32848f04e47811a02440478dcd1dee0624723531f86da265a98ec21d05414c3606e80db0126024477dcfef0dc923f647e87a09df3176c4e74e5b8bb61b9c1118de58e82) (q (ReplayFast.packedGroup 6 0x1a4173833293af08fc6c749d580da01ac4e9c62f0d35273e03680671aba08fc7ce49c980da019c6ae89c5848640824e1c46700fd26f68888023046526e63e2885d086e10440048074936f1b7436f869486eb06c41ba49b3839205224d6c5bb035126ae1d1842d0821258e02789629353014c8c149a5898a123c23b83cf13432144435499f89c210824cbc685260126562568991875e122a4c6c115030a056a2c8c59122e505661058232800f0d1413c800702b2001400a898c800f1ff48d192290f9e096c0038098931f15f40af498d854e48024c3c061037a1f724c1c38506b125ae1de874492d3164c2f64967855e08ba4b1c10300f525760358235005e03aa4adc8df117219224acc7510ed9255e2e0861c92ab071496348858b5222124a6c7990345251e24284be927b18bc4a3492d90ea22f248ec65f0cba0164930491785da0bfa462c5a10ba21602454c703015e0a7a40dc3d907d600e21e3c0570171065e04980911f7904ae13b8077025622a43d3881b134223144cf81970c4a1bb4046809125ba192410882a10e060bec4c7873d078e0f2c3c2898d0ace26420cbc077025622a440d88c5133e1bb40cb87a71172232c13b80db01b20e04489c39911d30b3c39348c59bc201da40dc94d00ee04ac116875f0126023404886fd0dce0a7c15086e50c460b3c10887050ce6231440d8250915301dc4548de10d9922a64548d25025601dc474876f11be22e4049808d0122176c37e86e7140a0a8431186ed0422192a474c12b01b600bc119807704ee024c04888030bb623a4376899e91d3065c049808d0122176c37e899f053e0a8416782110e4e4b74466c8bb1199065e04980910e0a065a454c12b01b600bc119827714162694401c22d1fa9065e37e86e482571af440186a1025609dc06e80db01b21afc3568a0b1342270c3d3910d13d20e042f889fd0ba6065a401c0930122200c3b186bd0d6a3bda401c6bd04ee1a8413d80770d6a3784504412b84ee04ac35086ad0d7a26e44de827f8ec609ee3d38782825704ac1088077130e024c0488de1136e1bb437e86e50dce1c1431186370c9626e445b875f045a22a4339412b935601de03b827f137a09dc4c38755265a04ac3a3896b1c06237c45a896b01b6033c046809105be0b54700827d200504ae13d89b3034a255c2d385b1025509ee2d485a1025726a478289ac8107222c2a140778106200c03b8917034a244c13b87a90256055413d891d0f0909ee047808d1ba2025c474861312b624b2095c2770f5204ac48e878504f616d449e491d81ba036c04980910e721d8c74f427b927a4c4406d80d90126023c2cc83810c1e09ea03bc803034a020c03b82771306259c48e89438b7e1ea469d491d81260234048808f13a6025c2ed891d128627da48eca0913a6036c06c808d0062007c78289e107fa0e041e5836d1c31200e03b827f04ee200c48e8f0513ee260c046808f12aa37144b3495593a602340478097128705546e8491d812602342e18962900701dc13f898306c6280c04182e313c21d2c2d48803123a1bc44a149478d8a19724a1c09301221bec37386230c6e43e43af8a0a923b024c04785010a0a3aec4fb490d8cbe1d0417d480384ee01dc13f8a0313a627840498031003e024427a85db14120ff41e5906688eb084c328427f8f4e09dc06d80d9019e0e0416f8398832f0db482e412b81b600bc119412989ea3cda041c07704ee024c04789a512d2020c4cd8129132e3c144c889950256172c12b859c82574c5c1b185a90e9623c4444808d011e1524281815303aa147c0d0895502fe23a2094c08d011e04a44aa8dc50255054e9648600825704a44aa87a7011a023c0d3899b132a17342bb80dd01b217ac3cc812b0126024439c86e6825725a406d80cf003e00bc3c187850ada1b2416f8223133e084c16a8f96825305544cd85a10aee25a498b836301ba036404785eb132a485c2e688a1194a23c2041c077134a1e9c13b931101ba03640498031011e06944aa80830aee05544ca81290aca16f43c28763084e17cc2ee8e951e7a14e47994129834a25540aa896901260234018801f0122023c4c881290b7e263c04b85db133e0ff44ed41298f4e06944aa815502a625a2041c7a704ee037406d80d90126023c4cb85b50b32166c1c0873b0f0a4bfc1cd407784ee4c44049808f0e8e245c1b1891d128601dc98b8955133609fc4c885b10106265c2da85990b3626542e585010e761cfc3a9854d1b7a236445a888f21be237c2a0879f0eda100433487050d421a544d04083932216c498b890d06c61d1c04680830122023c0aa879311b2200c44d8f07128e263c04b84751b9a36ec0cc819704b204ac094801b8036236a4a3c5bf12b509fe3d48f050b7a265c0aa8153811a023c6e880971a76263a03bd31104ee245c48e894300ee3c140a9894704fe4a2c4f6427f8e8e036c0468091005e023c2d3815505c60d8c78a8dd11d4209fc3c9883d06960c1c1198f0a928f245c48e931104ee250c03b815305c60d8c3a3808d011e1bac3ca89470b4e05543c98ca11ba23a8441e827906963c641b58307073649fc785494780ee3c1449e457f85be0e7a0a9cf0512c234cc4ae928f13aa1d541b187470126024437d89590b4a22d446f876f0d62251a03bc917123a09dc4a180770afe0d8c049808d0122) (ReplayFast.packedGroup 6 0x33660338ce519d533563ca87990c391a7666c844319aa1a72670c2810139336666a845319b13376121903299b301b47444cd588a610c466c900300d238ea229ccd91cbe01a4229843720063902229c45300ce397c66c806919aa14f44e3806719b713cc67544539cbe336c2298efb19b9337e42c886390d211e2229ccd91cbe3a3c6708cdb19c614f41e085470d421dfc66f845310c623943b989ea99bf3a3c6708cf319bd39966d08e6384863692679c4290b7e1dfc67484290daa1964679806b048609247314cf380d639b411f8e6499d33c0c7594ce380d2390266fccdb1cbe33847478cdd087a3a6c214877f19be39f47818eb30a4e447a66fc06b048639d266ec06719d5336e66c8e5f09a633840338437086a33c4738806719be196466d84fb19b9337e042808b197e12b46744cdd80ce01ac66e81f519c601a466a81bd00ba46e48eb8cf3045e08f41838cde99e7038c07080670cce1c1c3898cf29ce3397c21b8ce1086a019c6788e8f0efe3a6272fcce11d1e01b4746806d00ce339c2268e910efe01ac73884291cbe1b5285fc7070ce133be07b8cee9cff1e6c3be857499c301b40338ce11cfe10dc74150978ea61dc2677c11719dd411e121903aa04f090c76250098486409a7b5cd53048a364a747c06d1ed64024747844b1d19402621d84371d2d3dae03680671ed6339a801c53d126d360e0368d831fd73fac21d843721013fae839844b20e13ef603680671f7610e47de84331b1d3f967f290a5089e429a7f2c445088e43027dfc431087a10ec8574fbb88763eea7dec06d00ce10e46c94fbb886e10f48644fb3859e090c69c4fa78f7a47ca7cec5bf07ed360e03680671aba358c2198d60999f360c24a8cce9f2f1dfc21485709f1b168c9924f89847e3e9a7c0c02b003a0fec37f83f68ff700ac00e83fb0ff60fda7bbc76d2546237274cc4290da939ae18390969b8301b40358fe91b823f9a733ce67089611348604e67a16e113c85d4cd999b201b40338ce71d1a1134225844319ca10a4733806700da339c7478e911cfe1dfc0358e71129e15c41f68937128a1d4c3b688df11ba22e44459303047e1932733c06d00ce339c2268e9119ca01ac7388429005600741fc8e5f8cb208fc7334cd999b210dc21e8e9b1cd624fc66c843b087a10dc7358e991d063a5c3bf860f1cbe03dc0358e7500d2390402e89371216253c20383a9056e0ad48bb4de7a47217ca677c1811bcd33660338cef1cd610a466c86051a6615cc6764cd980ce01a466a8ce101c601747bb8cd919d6339426380ff19c60ea4042808b010e32fc6748cd70b262652671c06700d6337415a82a919bf338c1c18cde875306bc3ed880b035e0782184c66f056e46e48d98417002e0eac1d491cf06120c143b687b111b93df629c89369eef183c7b5cced086633aa799c7b90ed939ae03385f509f239ac6754f1990ba46cc89891b9001e04fa78ac42f1ae53c4e317865e9e131dcc229886590ca239a782c6d50da618bc3314f0381c2034436a870105bd3bf676d87be9d1708fc7d54e6b89f239ac7458efb887a3a6a745c4f90d3b01b474646998d3a1ce434c4e6b89f201b474684f9085218142188e8b0daa01ac73a8659047e39aa77cc5f120d13bde8388ef18862419a75fc02b003a3f926f3c085007a026c3e687c92356219c114813c83fb06240fe4dd79bae3bf40c28de69baf06240bf8dd69d4319543cd4e958e0a39763a7879e9c3f12143704e198b2617ba700c703015e13026e6c3ed0da934ae2e2852e9a37037c01390ff02e9342e2db879a83fb026c0fe812e994b382c6ae4ca180da01a40338d0b086a34023c1c06d00ce348421a8d1a8c0b0cfc3d386050f061d8c6958949194a01ac7008fd293cf010c03a83d1109e1f0223ac6f508e91816650860501c6037c035893f1c321b1c23084f51252279c7e991530bd5279e6e689e69c3337544934ce580da339421b84431d113396036806719ce10ac6724e0b886e110c8314e03884a026a700c66d21191d963b2833d04f537f621b84351b29328603680671bfa32842378926994337f44939167194201ac36389e71a563ff26fecca10c0a34ac03680671b2210dc85f4dd589f224fa6e8c5030a393286036806b1b9a1e9c19f87851a561d8c699893713ce1fc465085391fd537363b2833b13b537161d18e5c9a7301b403580671a723df41248fba9b8301b403580670866112c69c4dbd80d6019c69e8f8104923efa6ddc23d047e354a699c93f124e153c49b4605867e1812684c84f079d328603580691d7e279c12386c71de1279e65089188fe301b403480671b22342429c8d7e8c0b1814695806900da01ac84490751daa3f4c29c87f10ec61d944f3822d13251fc63d38784828b08bc3f881449a57038c06f85f09a4b41d4337908e8c0b18143bf80e301be17c48414ca580da41d2302c54701c6038406f893f067e329448c87a704f61cec39e89370be218141b5838122c6241c45985ff0b3e16842d6893b208e2442302c93f01be034482e836d12420d6c1cd815103aa07c43028169115a24ec44e9216994b1d9413d49d593aa0fea650c22d1291282e2e285c707ed280e036806b087a091c7f349fd848640024fdc5bb0f3527a67c082471a5510264a48927081224da4f0c243047e3e324eec701043a497417d49db80d6))) (q (ReplayFast.packedGroup 6 0x178c6a688a7055e1f6a706c779044e1a746fa802b0a4e10a400e8e0d07f2195478e4e0d9bea10a41f6913b25d137d604a8437085201ac033802b003a0fdc7c08df509523834712877f1d7e387468a8d1319d208f468b4e25885210dc7c0802b012a37d400e83f7095238343c18e1d8c2a4ba2706c4291cfd37d62148f81005600741fb80df01a237d488d85c70aea07c43bf87829c0b1f241d392fc9beb00ac00e83f71f0212f26edcce91a69101e07f81af0226017420381e09b8315dc2f549cb89e613e44e54d838b2605d2203c809100a46ac4338407027d35b640481e08fe318343cd477988521fc41138779086e10ec21890a90ff61a743d486211ada35fe1c7904a9adb01ac1218ff69a8f06240bf8dda93331fec78e47f1844e1de421b843b086242a40358ff71f7a10a407180df126e14f486385eb24723afc74547798ef23df41134779844e1de420389368ef3019c22987791216347c0358d3f0d3a089c4cc83070fe235b2505c7a90c411fc60d7806b00ce34fc08980e301be01741c18d53055203f43ed885b101614f43f892430be1266648581af00ce044c02e8999234e03fc6c5499980d6019c69f82a9056a354c1c18d6c8ef31a7411380671b16114c08984c700d6019c69f805d071e0e146a98d6d0552040418381bb1216469a34ec0670ef201a467e822720061a743bc8067044e358421a8d8300d601a46b2860f09f218145008a0b13320cb41b58fa694171814500806700d233f40358d37060e3e9a34ec77900ce358411384c708a601a467e805d1a32242c0d780ff09f21a748d588db1416205266ec80b03c1282e033806b045234da34ec06700d233f40d7806b1a6e017401388092372077415a82af02fa05fc6ac869d1a8d280e015801d096633723bcc227087a10dc214806d00d600740148d831dee3f3c842823f04863e848128ebf0cb2149c11182970ef21e6a487c1bd08a314f409f422794061144229806900da3b3c0898227141641c407d8d7f0c1e41d40de84c9121e37041c490209b8301b46e0490f80d201b4767806b1f9601741969057056a0c1c48791a69aff280c6bf4dc180d6090c7e54a0b88a201b47f58a03844e1144036838f1406282c81e844b2075282e5018a0b08a134e691c83f69417090c6e04a038852282c2288227071e280c9238d389bcf037c068801d03e202cc30984b51e39375e140809894070e3c036806b14063fb4121903e940711345014a0b88a201b467f8451085201b4505877f0ae6114403682271416184c30a879b08a2089c1c7801d005234e432b8dc38dfa088a67fccff0886111c85d4cffa14611348534a0b9416112c22290a29417429422190b6844f01b41138f5b14163d5403680691d5a01ac7a58339070624641838f6694171144113806d00d6090c7a5422788a201b40358069044e282c67f81af204e3ae267fc45100da01ac67f845108a603dc01f842900da01ac0348443089a13e40ee88090fca34e46eb82431d723f6c6e18fec9baf01b40349033207e3b146e1cebf0226145c0974a0b88a201b4068806b1b86375c5058fcb1afe382c2e08e69139e3b0c78e4a0b9bae13e4228844d0896110c6e1822708a603dc01f84291416044c0d78ff0941701b4034802b003a3b747718ee50efe282c6744dd7844e1144229806d00d601a48388fe71dc2044c1c18e6b241d370e488822788a2114c036806b02fa06241138fe71c46370c8ff8f889b8701b40358cffa08e3f9a113c453031205f4228806d085203440358069003a110c225844d044e3b3c75c8dc31dba3b8c77280b309661dfc6749026844f009c0be80df08a61144221844d1bae05d40c4806d08520344035801d044e37047e58df51fb63fb43bf8de7016602c467484ad096a381467f8d389c0b379c3cd877f19d2038c06f829d1d7e1964292913b0be21652113c45301be05f40138451088611346eb8175089606240368429044e383470e8e271c4a1dfc6f38ce9048638126f3c02b003a16e466ec52707ed13b62dc84bc844f037c013817508a2114c068801d016602c4381822723fe0c042dc8eb2844f089c068801d0166110c03684ad19b9089e6f380df004e05cc1a0806d1c7613b41134e3b8116090c81c4de780da009c15482b5055e40bc9789004844f034400e80b104ea06bc08980f700da017491191a72386090c69c822719fe48548024dd782fe05f403680d100d600746eb8f0d1e423cb405984b3096a3acc1218f1a9bab13e44af4d7f80da37548384d399f6601b469c823f1f21114622889368ef706243bd4cff81a20074432c29301611dee078809a88a3019c03680691a02357421488651af611446be84490a6e154c21f8d7f1ade1dec3fd80e301be1e6c6f38f808ef71dec4a747fb805600742de8f9c88a3151c033806d10ca35743fd85bd0aca253c3a98cff0c1a35fc2ee845112760f048ed4cff80ce01b46bd879b0df633ce27989288ff710a42b88cff0efe1e942df87fb19e534ce0c48f3899ff24bc214806d00ce00ac00e892907ee0f146b741fd808a03c40fe486580ce01b467f8d5c88a31aec3b6886508a133fe033806d085234cc6be833f0ae533ce036806719b235bc6bd84411b0133666718d770856363a34ed2f11a1d114e229869d19b1335666a8f1c99cb01a40338cff08563412671c4351e29) (q (ReplayFast.packedGroup 6 0x1af43568c348873328421c44499942363c2248d9299433eec73346bf8d7e1af46194c998d461acc3588c34992b30cc3548c30940723343934591824a1642500c0670206381a4f5c1031c7d27565548ab307962aaa4e5c28d0cb2271e1008222933f142c2cb49998e9e3dda4bcc3a5091e11da4b8c35f0701257e33e899e92b7136c70c48a7823a462a1dec6fb0c7a120c370432b812601a4195832304161d141de80388ff709a414e47338e0e1e844818831117e0c2c39986728fe3189496e870725311df639c873f04161de615e82348eef015c058469d9e3a07c229fc10b1385114e03f88cf01ae101e012841e880b1bcc32443098ea218944ad876e844f1bcc87a418d80d2089c184818d080a10ec21b8ee8880b01a40338d07086634120c6c06900ce0c2434e8227085201ac29f818d080e33e467a84051a0a0e3c6508cfb248e1de2203c069085200ac00e8437087a101c2028eb11dda0fdc1fc83930a4e3a82203c437080e037c06880690b8e07c47584407885210f421b806900d6101475e8eed248e1dfc6748eb5047a3b220c6c06906121a741138453085201ac0c6803f086e10f4203877d0fe23af4776877f19d21dda3f8c7990f2e16e468d85c3091a10a40358069080a3af47768dc71d4e12a475f80850ef604547738e051d691df620384290efa280c202477d886e01a403584051d7a12d4759877784863b22203c429087a10dc034806b005600742028ebd1dda0fe432c8406831b075429f8309044e114c214806900ce00ac00e818d198206243bb84051a0a0fdc6ea852703511dde229830900d2019c0c68cc10312075429f87211baa3412390c5c703510636033830900d2325429f85470d3a089c2298429080a34145018435194213e43bf8ce9140233ec3be877712be062c0c6877311be1c8445a477d9942019c034806b19f210a4015801d07f219643bcc23d19ed1dde033830900d210a434e82270a7e3414650877f080a280c6748cfb09f202bc16a89788d6f06246eb453f80d2019c184869d044e10a4202853f1a0a32843bf88a7044e0c242028429133114fe2148227061210143fd80690d3a10dc21e8eed0efe0c24113843d00d210dc77684290d3a14fc6748ec88a7f0c240348227086e01ac1218ebc880f08fc75a440580d2339421884371dbd0c2620387790d3a089c2028431086e10f418490ad0efe10a40358fdf048614fc81b90ab1e0618243f844078ef2089c21484068c2b170c297453fa006089a204c19b016510163bc822708521014203c4070ae5101618487790d3a089c0338405129e1dfc66c440586121de42a38227085201b4035876b0d7624dc20485710a7a14fc2de852f0eda1cec39f88dd0d3e437c8cd43098ef2151c34e83c106121014350877f129e3c243bc869d080a1dfc4a786a10612151c1138615126e14fc3b688e50f6e10a43bf86d50d420fb432c89290dde1ca416782431b7918563bc869d1f2e1012255c5a30a0a1472202c779085210142fa8573080a17d41138407a0061812202c7790d3a089c214802b003a24fc20287770aca27542044405927e10a43bc894f0ae210143bc8547044e10a4036806b126e0fb4204853d0a7e251434c86b70e0a3dda202c7790a8e089c214806d00d600ac00e83f70aca24dc204894f0a7a14fc34c870507531e7c8708770861333cc2148453061213e449f87fb121603fc0d78227086a10dc0358067091a10141d48cd31a8612d425582a9080d12ae1138067086e10d434e8eb31aad10160228d3287531de434e877f08520ea41f685708753114c18487790d3a1dfc4a7842909f224fc3fd890b01fe06bc1138435098e10dc1e085470226251449b84050a7a14fc3b688df117212ac1d4804b0c2a1df497e8783900a07823bec06b00ce376a30ac4290ff601ac033823d198e350425a87f0875301ac033805d1a4633a469382a9075112ae10886ed0ca10c261138435086e10a43bc869d061212ac30a92350f05185606f80d100ce00ac00e81f1072618541fb83f90a4e1e6c32a8701016a334a30ac38f00d6019c00e80290b8e1e6c25a8703198e332494f823d198912ae1848227086a10dc21487790d3a019c3fd84ab0c2a25c43be8cd292e31dfc3cd88a78caa1b523bec1ed1bcd12ae21487fb086e01ac033802b003a34543c1877f19d2345c25583f90cb208f468944ab80ce10dc66184ad08521e0c3bf86d522aa15c2184c227086e10a43bc869d1bea149c18484ab0aca1df43c188a722aa1b52453c06700d63454214802b003a0fe432a86591a2608f47598d168efb149c214802b003a1854307877d07f23a8421a843700ce361c6fe84930a7a271a3bec0950df6446a255c527085200ac00e802909560e4c1c7879b0efa0fe4381929f247e10d421b806b00ce13c23bec435086e01ac03386550cb613c66a18d57047a34c2255c527086e10a4015801d0f061dfc25583f90caa13c2255d155114d0c263bc82270d3a37d4293842909560c241f6879b0efa0e4c453c4371d321e0a184c309139513c600e842900560fe404a80670f0619646748d130546345c140897909e225c2255c02b003a12ac37c83f88613089c34e87791bea03d40428435098e10dc2a380e300d6019c02e802b0bea159470687831a8632643078dfd037a14f44f583091b2e387424585770dba) (ReplayFast.packedGroup 6 0x1ca2991c255050d4c8616a872698f3174c63c531f89ea1af498ec2d519e93c8e2e885a90e9e155c791889f12064a248b5815106d633a298cc8e120754c5e8c6885886770cec8b453159136160a981c22105fd4bfe2e98ebe91a722cc46952fda5364bee02b81a6a5ef0f0425552ef90361972330c3eb0cc14bb60ff869aa49f22d492752e989ea452a8a2c3c5228943de0a890f6a5bb0b2c11952d18f5621341e852c98c5e1982912c2b9244938e63a98e38a557172c72e4c39a00630e2443c873110d4a8e0a881a0a297452c3b8529f8a0a43a294dc1a3034e041405a5299804600dc1fb4c39987216ac2d08c36987330e42d28c62a51f30042d58c12a513141498c50098aae402293fc6f11c9549863aa87511755497616a9136a4870b5414247338eb61cca91fc5a90b46321a91ac47d096d31fe26d85f098c3023404984bc924f140c3274555831a249a224cc7f0aaa11246305215a1923dcc2fd90cea41b466c1ac4c7fa41a402463f520f8b4231a2906cc5d18de154c60950098a9a156460e4f0d8b423c3263fcc2f0a9631fa6b1cfd12012358a630cc610a9e3062900c14906593c3690b85cd1e1934363a38d0ca3ef019c036846ca3eb260c0d451e58576461a8f0c35b06ba02448cd51c9811e02441ae51af8aa2156c53051ad94ca154c543519b85ea0bdc01c4a718b5616845385195825e463c0ee41298b5604a28c5c5cd1e1a43528c1c061235d45b62e985511e4239728a4c1e9073944ee2ee8e5ca26f4b5c8f951278e0e1aa439251258d361a5c88fc4e1083d3b9637f8ee4a21b174c2a889988b0f05442c350f98a0e3cb287bc1d50345439627a809709453c562e88f14a1c316ac2d08c488c771d9c31d8744a1b317742e88c7ea183430464385a7163143062d085ad162542ae39f873b215542fe62785a5190542ae118869ea14f177463d509da3ea1dc283fc7472651411e8238af90b562c62823c5b30b5a314a81fd03f0b5616b457a503f989e16cc58a503d8b6e142c02c852ea077174444f89030b0a40e68b58151213940de5af85a116c140ce81985a10b4e2bf2819cc630b5a2bea817d14b0ee5409e37a88b4926724cc45e50198b624062810c5c722d93df67be876ca033168c2d48b0ca00b0f2c91550038b4616bc2d48c469fe3155c5de4fed847a36827f5c5d30f3d3f9e2d788d49eaf16a4561492d8c4a1d448f246658cca197c1f890188c9f1d2c7ab44a5894a24b4327496b877625aa7f2c54d0aae31ea7efc2ef06ee0d6a144d0ef05113f6e04b88f110ea12927dfcfbf1fb62bb42d58afc9fb716b42d98c389f7f16bc2d485b115e53ef602a80b29f772c0c2d98c3e9f670b3c14f4fa1a1e61dca6e9d22b1ba53e7628981710b2d3e5e64785491901054e2e981529f2311a4029846e9f170d640e581749f1344943254f81815a0a7a7bec8df113a43527bbc7630d3d3d9e86a8a909eab05545734f4b81263ce686b852a9e5b17742c04f2b8eb217748e54f21a52217fa78dc60122921db278ac5d318e90fbe2e183ef0a5d39b63a98e6c9e1b227483f4ec58dda3b12784c151034d3c0e2e388df11063e2a780c3c11c013bee44488bc9def1aa475f8e8d9d1a240a776c6bb0ed93b961f1893c9dc71c1c35491769dbf0cc476ec1c9023a05d2764c6b10e4d3b163588e0e9d7f1d5c383879e98b737d4393823d0ce5303e2e885d318b511262a8855b181d10e621c844898fb177463e4ebd8ba23e9a75cc1c107393ad616e82a29d631ef43b84ead8d3e1a5c363841e9d430f8c3314e9987ca1302747c3f1043f087c3314e8d91c247ca745c70725dd3a260e080ea9d0322d446f91f29cff01848d64e7d87924b6a73ac8df0ed915562aa85570a923082738c55114f539b62a88d0c800f0aac0034e6b8eb64aaa6a4c0591a9137fe0788dfe9ccf1bec89b4e5f8366483208dc1b7023534ce0268d328fe31a8c3f843098d4a0c2235bc0fd0d6d38fe3ab90be937303ec4dc49a5874a2692401c6af100538ee03192f69c4303dc0ee48ed837a23b2670c2a71c411ed607d87b49403023450047fb8dfa1fea023c04719c1338e21e8ce29c573efc7f2498f8372263a4a3c5b9128d389e26a92fa9be303d46f84e25857e4bb270ec1c725fd38660228e808b13141c2c445858b421612706c6ef1e55381e07a8e2a84b70ac412d4e0589a211ea47ac4cd11e923be15988ee91c700f44714def8b7a37ba6edc5bb1bb5361e2db8d869a63082469849cb80b2272a4bcc4c512f1256e0e6895a9b0707346c1477b808a1dea700c5c71c0137f60e18148936704744d94df58d464b726f5c5a9253536160858d8491b7018446d48d182162342460c0ef1181379e37c90f68b2307342c8477d8cf21df23ebc2c30fad376e0b485989baf138c6eac2c701d5371e26f8ea89b7b13d42ff4d978dfa1be44be495783da255a6c3c169133d355e0ff82329a9b158c28592889a8f1a9c10986f52541350e15e82389a67146c09847d58faa000c0098e4e9a630c4c11b4d1b83fe08da682c6ed0c9133ee3a0869a99f318c437c865e99ef4b443714cf58e524b543b94cf3a32a01d2674c2e906b5339627181d30bdd259e0fc896699b3168c2d885af15e1332650b8a130ab22882663cd471bd63c02662c5bd0a551ace08686188d571acc35586bb1925330e21b8cfe9983))))) (q (q (q (ReplayFast.packedGroup 6 0x514e2428eba8baf1c2c2eb879ea8a30b2c11c544f8bca185a920c5cd24811ee63dc9096a64f154499353138a061534989544d89b6122aa25ca2f0aae28a2a24d3791469511e38386a91a89511637d926aa5431c1c95091c71172244e1b588cb1225510e5fb836d177951064558904a87f12242ca51c79d16471c6fa543d867245a2a1dc365116950e63a383650b663a02a1bc33909c950d602c93bea02722b448090130bfd456e8ad8582910f16bc2a484a1110e3742a04c54d28123fcaa19c1c102e54fae3428c96a66b00fc08a817f01ee056c9f580749a6334c42139335006e0c6c11b5431837a14dc9de542f89a626aaa16c4c70a7226aaa15c4cd074e1042a14c115035a056aa13c11d1b054afe01f92be871b0e343cd521d837a4872a12c3a3085a508e28d83cea84318c4371499f8b6e267aa0fc6b10e51507631b8f5ca8371cf41ad4ecb9d9614f482b54198b5622d2284c1130a12150aa0bd0610cde415aa0ac4730dc136f62d58dbca827055490b541185c60c2aa07c0f703b6474c03a50ad886242b24f1c93f0ba617444f1540d8ba624da84ec5a90aae427296ad2d50edd357669b866f1ab9502e2d78dd0a813237ca03c8831ba1276e3b389daa80b0dac7a14c5b8c4a1bb44808903120a22e445f87b718b5500e35e82d50de244da7aec6fd1eb94f4e1f3893ca7131a449d047f18eae1fc235bc0450d6d4dde2dd93d28c3f02bc30f50338b764dda4abc7a912ad406680c90329d1f1c0c7474a0183a62802023c0f3008d251e37d89469c3303c470c4e0d8b56383293ac5bb2711436638090d8a34f16dc93a4cef80c233ba78cc061234d39ce0d88e728977018478c44b989761e6425c4e4f835e4ef24dcc443008601d2463c9b9086e44c44638017000a393a813c749204d50062ff92910f454ffe16e82db01d54ff62d2883ea28b16bc8a253fb85da0bf29fcc2110ca14fde16092e68f7b1ef43b953f58ba2458a75ac0a31d694fce37187d70d3d4fc69e782de9c57023404984be885f38ac6ba842f1b254fbe39d873d024d4fb608180b4800f03cc00353eba33e1f029f4c68f0e894f9e0f68e68a51f4a3c2d485af180d4e5e1f993969cdb16ac73650d98c6a085c32f4c87838245ca63cd0d918f2321a9f2c03902ca47829f1cfaf1b2608fc7ff53e18ba63cda9efc221276118e61738638a7bb0c743a2518b8b42462a9edc3df0a1a14ba629c08f01220d7a61fcc5318de16ac61f4c538b5216bc629506da0aa41a43ce906ca77f024c9df53d98bde256c9ebc1d306b54f560b281a6a7a7059c0d353d1819a1a629c4c16727114f3e15d82c10dc54f3615d8272a797014c46753c986d6496a6f8c0491be14f1e94093c5870a33a29e1c1cb22e54f067fe824320994efe1d78038a77b044c09f53bb8776122a2bdc83711ae15ec1a553b9859208d29dbcc7f0b35383e3a38e0ea76b0d8c8f153b3890212da217c42f1af94ec69d282fca75f1d9c7e18744a75b00fc03a51af8dee0a2a6a7c3ad274927866a78d2913c23dea8d6d1af23594eae19993a982421d129ccd39921054e9e6f2865ea74b0bac1768038a72f0f7c9cd4fc385e23f0a6a7d3971a9d4e8e86890a10f3a433a7e1c2f3007135566aa8fc3049e35026aac245048e35524fecd9513fa414a9d0c2cb04694e7e52f855714c9438e3a790e287531d3c1d4539d8e5e14729c7c9170071303e607938ea737245c17f82eb00714e66843879d20b54e5e124823d1a6d40ae6b3902b04863f5279cc5c51e714e562e58e8ca72708741515391815e396a9c7cc5d0bba318a542ca85151e17745434d4f9f7227846a747d580ca1f529c6c7690e894e2e5ef85dd17c14dbe3a7936e9fb3171c7ec5387a70e3ee41238d4e8c3f171c30f4c91845a3242795c5a51e554e262898596a70f09141278d36a70b1bbc72c4e8d9d1a39729c1c81d100940561bc9014a70305841ae537f8dfa4df62e08f1ca6f7028c16e829e8a97152c54145598ab229ea9bcca290a9a28aa2a5ca6b0a962a327c8c46f1f2244429bbc1690b354dd61d68422a6e73ffc82782431b250f261e583c8a6e341347fe82431b214c5698a88d8a3db1d648f6879ea6df1d643ad8bb2a6db0cfc1cd516f90d221e23d2c7630f4a15a48b752d38eb2177428392d30f3d4dae48087a087930f24606536987960f2460253678b8a14aa9b2c551151139b63a38e6ca6c72e9c2d18bb4a6c318ec01c535f82d20d6a9aec5dd16d54d6e2d1850526b3177481c535787b614ba9aac05926a70fe49a8c037044547b68f68542a69f141481cc8df11ba227486f90390b053ac63a78eb09f433e843255327a3d24c9c48140838106237293dd27b0d2d3ca62a88f28a69b08448ce51f18b52174494491f122c54d2e2e88a94a693481c27f534791364a7a989d3130ee50a1612a8284a68b153454349cd939a23229a1c0ab0e414a4e94987a2a683189446b533f8e5e43a299ec2d50d6a1c9a99dc5a9206d4a0e2e89282950b17442e98a84a67316a42d08c64919b23343944ff5845a19ca4c4c06d1fe90c46031831113114cde1d983f8a66b05742134efb879612ac77d8650a6670b2c0ac53318b963e9a4a6c94d19d1438e8718770929b16ec0b48387070a25343cd4f298ea63ca2997c36b1e5d4976378925ca6571af4393525d8d521c1c92e532985aa) (ReplayFast.packedGroup 6 0x54362658db8aa17092c6d25509847a367aa83d5071b720b2c33f82350046444aa83d4ff2a0b53c46d255038e3a36e2a80cda529ff0e3c6d354fd8e3236e2a7dc3191b4d53e6a2f94f7862a369aa7ac3a7074a36b46d594f388b20202a78c71d1b6153be2638db0914f229c6d354bd848a36daa36d30b1b45480e65f93011b0b09246cf48ef8356053240bc8171b6e09049378d9e902f534c2148dd91b56117c6d6946d0cde0e8c40b8dd91b56042c04482b700c619bc47784d507460c0c9018d9d1b4e36146d4807f0852104ca5e8db0a9db1e746da46758cf619d2a75c6c50e023c129cfc45712bd028e05181a8a01340246ba84372151402621584311b15156e9cf90090ab629f2a74ca171436155c51054e7849e09247d754e581ee076aa71d44b146953862e384b69d27538474984951b61538624c848f1b5d4e2627093890d2200dc21354df835e14e40a154dd82263c6290dc0ef2435536e18188eea9b34c2c98382a0a9af216c25d8fa3802e1042694cd291f463f5411f8d669a53535c12382411a51535e7bd824d1a6d53561af81cb06b140ae9c3902a8b1707342c581769ef33cfc1238d129a6b09341208d149a4f08443fd4d23824605ca278c4f11a6a3de46918d26a94316a4a504d2789e234d47bc8d269a6b13c4125824d048234d2691c2451a4535de21b842b1aed534e085807ea9a324741fa54cf8b6216cc61e460789ea181a729c5030a9a147a663ccc71ca553362b18cc482571af40954ef38b6a1e6a72ac6fd032d390e38190fe99ff1cf43a0869494131a8421e8cfe825704ac5044ded9bda390a6eecddd1de6061472a412b8d421d948e8827704fe04aa7bcc247049e09347bc54cb8a0e160a504cdcf1411532637f8c609bbf06146ef54c7a3a204aa67dc73d19f553166cf86471b55530e2f88e9f8b6a166a06ec0dd01b6024c0488e9ea98306040ee54bfa366104aa5ec86125a9282635a8a08a3a3024404791d08ccb1bfc33254bb8e7a0beaa5cc6ff0cb90c7e317831ea96f52dc56a85a9159d52de2d685b117c551ce01a85111d7651cc2ca4b19960616a458c54b58b5a16a457f54b3a9662fbc2d68ad2a967169c2d08ad484cb4784132920ca3c300e40b891e0843f1c041f9821ea96309a43fd82a1020e02caa57c3670b5a22d2764c6ed1d9152b6937839ea95713748c854a9953613d453c54a78dda392a879d0f31be9529607d8dc4a947164c88c41418226050296dc6ed25b552862d58a6c8c3707b430d549f8f961deaa4ec8571099380e07a942b0926380aa4dc1bb2779526607d89b8a92f1bb43778c44a92b155c54c5425809a5092a49c75b06da0d9447e54918dfa523e31b86e2a91b09a41388222a917170ca224ff58ebe3fd2a44c1c12351521e164917b290b08cc10482fa863f517c34f420b8e8a1a7c105831ea3f7008c8fd431f85920c7c119548385d60bea789c701043a3c4aa40c7010cbd50462e183ed0a514fde27193f6919b23343284ddb890a376a9ebc4e309b639e27e2c1cd27ad3e6611694109f0f171c2e085bb188d13c62788f87048608fc7cc4f879f0e09247e24d0180be01840328d0083bf17ec0ef547f80be03e415387daa8fb174472e514d8ea617348a65195822606bc8ca547b8b6a17040ba49a1874a11e44d083d0a7db013c9f650538d9a324c829547986da0b8c1a4546f8eaa4cb26e5c18902fe372a99fd0570cda3f1a96ac1b101fe1f7a44dc5d121be226c99f879e9ddb170c2984e618e9616c445a4e459c8a368272bc02500f5394e6d98e5303023982722ce450302395a649c6bd19253a6e96a872899271ad43568c929d23010403a4e3d80620fe26e6c03d013133ae08b813e99cf045c0ad420f841e09ca66dc6fd1e39335e26d85931321078e0e5835511f100ae078802b19ae011428b85f503c620243f2813299af0754a37802b0f5216f431085630aca51e466d87a903aa18743108dc7012a4f9c01e8cd701e217d40ef88070f96339c04c4cd7835a06bc66b89b31c7a3902673c7a903aa18743108dc70a8e0f0450c8a210d821d4c77688df117211d450e879b0caa3a6c21b8e9099b716f4a37802b03aa1ea431085630aca51e430e8dc719ce33ac21a8cf1012a4f9c66d8dcd142951e604a93e7142551de26d8990a8eb06bca07546b874e15f423d53ff840e19fc11a4e51875a107a40ac2ab1029393601e807497231bc43768b4a8bcb1d543a98b90805707543d485bd0c42158c2b285e51e3a00ac37e8b4f012e1bec606402b8b7a51bc0ea87a90c42158c78e861d1b8e06240c0817d012a335c0e68e4d0e021c0c0154e4d83aa1ea42de86210aca179478e86fb14f2025c51a4e3d886e38f2015c02b02e60084a354cd79c9a394421b8cd69ed30b8c1a545e583aa1ea42de86210a8e063c0c88f6920fd00ae0e6808f0f521c0438193ff07f200ac01a85e4a7ff073404787a9003a00842f2c1750bca4ffc0879015073951ce0e68172a8e307440a6546f83aa1ea42de80530c42158c467546d89961354711546b806a0fe2a34c1af24be04f2a33cfcb060e415aa32c8550fa5518e57285d115c5410e07f9042a8c32b0c1168b16a8bf081c1618232a8bb03940a7545b991a31c42ab8c92a8b313641da8426a8af126c1454f9388663e4aa2ac4d7099617faa10c6f928410c3e0308063061d)) (q (ReplayFast.packedGroup 6 0x13fc36e8e92a9bf36c473f8d9d098e03fc46394d3197d270e6d88e7f1b3a131c07f88c7197e11446d980731b42034c4e1525f9b6239fc6ce84c701fe231c65f84511b6601cc6d080d3056a05144e1c66d138636da73fcdb1098e01cc6d095410382071c0e28cbf1b3636d46d480fb0a7a23ca228cdb1098e01cc6d0853908a23674aa081c1038a32fc6cd8da901f623ca228cdb1035603fc2fe925f00e63684a6f84511cfd53161228da0a4d3134c9348daca56b034c03f4e639b4e0e0c731526989ae133c6dc8daf076a257a8d8c2471b4139fe1838da89af303f407c89bd9b3a541c65f44518356073c0e581d31b324b042288db4880f53dc6d441438d0a08d203ec0e701a601ee22e840700f501ce06980e500e626f4a8e814300fa01ca3eac7f310c210520a1c0e50466008c069911100e501f603e866701a6050c33f86851b7236b40698d791b560c0ca838d9d1b6213541d180ff085639fc2098da910ba072c0e99131258248746da4143846204d46db84691b4a092c8d88d9e80fb034c0729269046901ce0728cbf00e64c0411c8d9f2a46050c6cc40738faa36dc33f8db9298a1f546db867f1b721a146d684d5197e4ad40398db503a6071c03e52b581ca08cc0ff8d9f028732fc6d382491b4a0e3c1c1807d80fa3672039cdad0a7a36e433381ab0606050c3f988611a62105c0398013002e3c6415c82b3256a36a23eaccbf01ca09341278d9f1b4e36946ab8319062a36643ea838f1b3953166cc81cf1b520744a764e918b7a14ba698c53d082901f63ea8db7197e03dc6d481ab01ca017c03e83031aae517c11c8d9f1b461a1433f8dad1b721354a9287c31d2210dc6d8407d8faa36dc65f80f71b52039ca628d9f049236946d3807d1b7239fc6d686851a6101f6069867f1b124c2c03e4e7f83560ae426a8e7f0a7a36d40e68d9b258255560438f189cff12ec73f80890026368c20b8667261553163ea8db7197e03dc6d480e503fe265c9808dad0cfe36e415c84d52aaa55723eaccbf01ee36a407294c51b7255841268d9f1aae4c1caad83030cce36b421e87d51b6a07346cd8ea50fe644c443087c500ea00244618db0aac332fcaafc24f1b49531665f80f71b525314aaecd9b039a53b2aadc0e50d224c023eac0f70356034c072843d0a7a134c3ea82ab056236946d194fd851a0b7aa62ccbf29fa07fca6254fda9fa32fcaaa9559899636c2aaac117010e06ac07287d8a9fb32fc15982b9055a368c6d48da529fa5312aa8c303046553f68bc837f25c104de1038da3011207fc6cf8d9929fa0b2429e8db503a607cc33395512aaa36bc09b8db0aaaf09246d255558462081c10482c903a649e42c98970aaa7163c67b55519b3e366429e8db503e600bc014802301d6136c6d88daf026e1eb68888cbe826f0e9c0328041248a1ed442c81370f5953f61038da303fe367c01b802f00520acc6dc94fd200e36d429e8dad2a9f1a44a9dc4e1084d53f61598db9054e3694a9d9536a9f3073c0a754c5849a367a95ad4f91b4526de26d8db488d3042c15e823522221d9c6cc95071b3a0c946db803b00a2014ca628da7062a36a46d58db71b621104a838d9d01fe0184085807f08d211746d684c707464ad442c91b3109e54941e88da3136e3a4a234cdb11b6e11a434894fcaa9b0af498382392a46367aaa5c10d22e9550e26283a508f1541e6d395071b6e49c46cf824b2a8555263ce8db8aa8f1e746d45545848a3692a83d5072a833684aa0823d2a01550e1c78da4aa8349c46cf553f9b620af46d282cb2a0505160dd8061060e00448dc91cf23ae00541174011801e00440a2553d90ce20143ee884706060c641ba90171b320d046cd8f1929ca0444a944325835e06c46cc83251b5154ee33f8db701ae034c06a80cf2a7632fca95950aaa7719fca9cc24d1b6d4ea608f93a8aa6f36c4a9b810b197e08fc6d080d52a7636b4a9c8234aa7704346ce810b197e06bc044805f1b6203b421b88c70a7a3a446da87bf0f86219ca9282b31b5239ec6dc5539806e035c2135537898a131ca9acdaf28b236b2a99c24f1b6d530e0e986dd298617caa98c10b1b4a117c6db8245049636846d391a51b3d54be00f8093019e04ac6d78db700f636c422f8fed1b5954b63338712aa57019c08580eaaa5305f40b9552783620aac433552581120ac48dc5523847e54866d383191b414aee1d992baaa3b369c18c8d98a56b104c95a86670cda36e46d09269274154660808065098a022c8dc93ff2a271c8c6db4fedaa2a03fc03284c50116544c6d293ff1fda54748dc5513aa2636d46ec92d91b56042c07f84c50a7e44446d980211f2621ec8d9942d244e3662a89cdd925b203fc26285fb09fe21ec8d9942b0a6a14fc6d94fed898a0e9c8d984130cce03fc032808b27fe3fb46da81b30bf6219c43b95130e3a5462a8fc7131b713fb67f6951d835e06b46cc951b9366366a7f6d3ff00ca022c26280ff244621a44338877074e46cc20986671fda03fc2628db31f264b6438e8465010254666dc951781aa035c3894fed88ce44f46cf8fed1b5a545c2fa89a900fe36ac06980d71b8225e27f6cd510d0a3fb2a8bc4c510ee26a46d592d9085613fa9ffc2a5054e0aa41568da31b424ffc6dc5515885636ac0298429119d544e26384ff1af24b62a88c20703fe01f2a87c3831b4d) (q (ReplayFast.packedGroup 6 0x5164a9d84231b5e36e426f8db5098639fc38c8db69cff116c22f84571b6632fc6d592d90bee0e9473f88f69cbf06ec03089bd1d260ecc3df87c310ae1fac09e800f002e397c6dc93891b5a131c46195250cce51b21d9c9bd137236ac1d98075085210dc2268dad1b6e1a142114e93837601844de800300120014020813d1b3e1fcc8d5930710c2199c4618dad0d2236e472fc4cb057246e272bc0631b4602243df886713cb36a40dd8d99036e546a4d5c0730291097e38385fb03aa172c6d684c70e3236dc2338db30c3214d438689e504bd0cae6d58dad0746131c0328093085226f403984db135636e4a7f8d9d0656019c085952b24ae496415f8da11b4636a433781b1297e5492195c09309b626ac6dc8dad1b5601cc65f846d1cae199c3378da1260e0af492b877d1b3e016c9858d43046a368c01980372a6e554c1958d989caf131c4de8dc4935736b46d589ab1c4f53fc6ce49ab80e6136c160952b197e131c4de89ab0cce37124d5c4c700ca26f436e8e7b1b4636a404481b10562497a36cc8611b5601cc7138dad098e50b44d5871d1b3214d46dc8db50db20524a388da705e604849ee4e278e461c746db8db90cfa5162679c9bd1b5e3a4c26284fe91a3138403982c12a56007c09588d11b6d164607b80748807100c0df8451aa1e36a2201c437137a135403282b301121f6c3ef913110c2100c228866f1b42350c181954d1b3214f47d1921c88a3022415984d5080601944de87dd0f661f7c430843700e634c46cc954d1b42536c0a6440380ca26f43ee87b30fbe218421b80730cce230c69880191b320534181822f2a41097e4de80652a0e37646ce8dab0366082e21591b682af0af416f82750e0a1df420084db018a36bc9228859238621a4201868308a2368c15988f50f6a097c1a0836f02ae36a46cd85910415114615e827509b636bc92288592386100c14893d688074c2c11a8da303e60cf6159825c818b199c0628da1057a350c16f94d90e021b3419e8da6818b199c33792a51b7101f625d841080e701f465f807308524ad203ec0731b6211446d680e70896110c6d98ea91b5501ce6d889bd08a236b40398da100fa132c26484c51b7236d46d781d103a607341da8d991b52366c18380c5197e3a9412391311b6e1f149cf822b937236aa062cdb100fa13146d784511b5a03146d981cf88ba0332062c0731b4236c403e84c91b6a074c6d481d11b320c1c0e38d9d039a4b044de85fd28d101f66d889bd00e636840d5822b1cae36742018cbf018a33cc6d481cf0396074c6cc8d9b258236d42fd807d1b6614dc72f885b027e060c15b87f310fe226427f855f0aba1bbc730874f26d501f62018cbf08a201f46d64cf39b6226f41158403197e031472b8d9d00e6368403181ab056a1f6c4058cf31b3207446da85fb03c133ce0398da100c636c44de80c503560ad48dc91d7060e08bc00a8f18818b36c44de84511b5a01cc6d080e70116021c0628daf1b360ed40e481cb039a36646d48db5028a14dc20f845d1b65100e6d889bd00e6368420180870006003c6cd81c9039636646d48cf31ad5100e0398da11c4e395c6ce8db1137a11446d680731b42039c81a8db90cfa325c6d594df056a0abc6d48da303a61b746da89b91d2617ec20154df81ce11446d690351b7219f464b8dab1b6226f40398da100c606ac92fd1b90f8626e281acdb1137a11446d680731b42018c0d580e7056e46e43e189b91b560eb481a4e5780e63684aa08cbf048654024dec0fb01fe26f2115c66708a236b46d8822b197e541c6ce8e5708b211746d58db30bfa11446d694591b6236bc74983a509fe39fe43188789caf11446d680e701a6395c210422b9cfe01cc1158da09cff199c2288dad00e636840738e7f1b56325c7134e7f9b6201cc6d08063035626e43df822d0fd6219c043800f1b3604f40e48d989c4f091c6db49c38112022c6d186dd1b5d11466d880731b42018c0d580e701ca131c2288d99039e07240e881c31b52366c6da8d9d056a021c07f91b92366270c65f84371c4e39fc29a8db324be36e4a968413048e0e8c6db84611b55497e6d889c3197e10dc0398da100c611446cc81c31b3a03fc26381c91b36021c0d581cf1b520ad48dc87c3236619bc923c0750012104a73fc0731b4211446cc81cf1b520ad40d581c91b36021c6d881c31b3a03fc03189c3197e10dc26391b9236639fc923866f24be36e2923c413047e091c1d18d9f1b4e36dc9238daaa4bf039c072952c9c4f01cc6d084511b32073c6d482b5035607246cd80871b62070c6ce80ff00c6270c65f8437098e46e48d980e701ca389a4e1c9c32569455e2158f4c9cff36c42288d99038636740e88db50bf636cc30c843314c9270e6d884c708a236640e48d9b010e06ac0398da100c6070c6ce80ff039e36a415a91b9236607446da80e701ca10a44e18db30a6a389e20a8e270cce547a228cdb1098e01cc6d081ab1cfe367407f84510a7a36d40e981cd1b52366c96082b5060e55524e1c42908ce118c6db91571b5511466d88e7f1b3a03fc26380731b42018c0d580d3118e32fc92f8da90396366c04389c308a246e48d98415085201fa228c9c31b6239fc6ce925f1b52074c6da85fb098e03fc4638cbf08a236cc0398da1056e0abc1548db91b463694a6f842908c610546d591b310f6) (ReplayFast.packedGroup 6 0x36641158da106c2369c3bcc307070636a229fd2451b5d0d860f58dad09aa0c746cc81b5017e021c0888f18845700cc11583611af21de46d2436182a208ac29f80330efe0b0c1648da31b520d84344477f84564ad229fc1eb1b5a0c74013802d006601cc26184d509a636e46da82cb047603ac17981270a2649e2115c03304560b24203d4f7046508ae34986671b5208ac6db86790cfe101c0f58dad1b72135418e815127de36640da808700c202fc08880350042009c01680330fbe473c430853d0a7236d46d987fd1b4a209429f8db105e64ebc1988cbf21ae1dfc92285711b5e118419547fd845636dc33f87ada9e236e2344c31d1b32021c0da80bf00c21f744239016880f07ac6d68db909aa0c746cc81b5010e018405f8111006a00cc18188171b4a35e4119945f244603a46d1919f068a057c2bb8cf6845707ac6d694ef063a07ac0a886a104560b2c34986891b3206d40438dad00c202fc08880350042009c016803300e61f6c89887fd243a36d427185f30a264ebc119422ba7de33fc34a873f024d07ae18e8d9903d608ac6d08da7060e36a49f4840724bd08ae2038cbf045607ac18180330d0a2094aaf8db6880f07ac181831d1b3200cc2038da9060e368436cd53f0465101e203822b004e00b4039841d08be54c46db80eb057e0b24a628da4880f0084467422b806a109c18e8d99017e044426184df09b236d46d78db1037a022c4de885b1b6226f418e8d9900c2130c26f8db5037a02fc26c8daf0116219c3df80350a6e108c6d9845508ba36ac4dc8cbe83d707ac26f8db5063a366426181bd1b6226f408880bf09b236bc0458f1883d700d420f81eb22621f1436c8cbf045636842038da51b6235e44dc824f1b564fac6db44078066101c15e8e0484571b6465f81eb22621f14121822b1b4a030420346d983d61fcc43f84292a0e116422e8d9d1b6236ac6d985fd19e61b646d2840711a25432115c2471b6e115c1158db083d70c746cc87ad1b5223ec06481af080e36746d29507197e4b3c16481ea91f70c746cc811102791eb618e8d99022206ec09e4407863a366403080bf006a101c15e82bf057636846d48da3037602243d686932371101e18e8d99017e044401a8027005a01cc075952b01da04346d88cbf1b3a06bc09e8f192262021c00187c51b3601d409181250852113447d8db683d700b4013807301d60c746cc8033037a06bc0da8db51b3a366c0f58123080e08d2702d5591b721a4411a4817857a1ff601995508f5b475c8e2896686c30c0c11b43358ffa211c19a431d863a0d846dc82cb1b42008406a82c11b4a1a2e12187ac86c31a2c18e811d1b36021c090811f017e53c46d282bb057a368c6d08e0506c2205c65f82471b6e39948968dac9ccb368403184d5244603dc7134361863a53c46d282bd1b4204746cd82bf1b520aec6d18345023e0d847328dad0cde2962732c31d01d200d42134e05823a366c18e94f11b4a0afc6d482bb1b460d1415e8da103f202fc8e182608d170c74074811d1b36009c01681ad036e36746d495071c4a0b247328cbe863b0c746d493dd005a1a2c6d08e0526d636dc090811f0cea1c4a702c31d1b521a2c6d08063023a366c04380bf09861a4c7028dad275636e427184dd1b6a36bc0dc857d1d4b0e9c75287de9c0b1a2c6d086930986035c18e8da900c604746cd8087017e137c26c84e11b6a36bc6dc81b90afa1f7c4378e0529ea398e7318cbea7d30e0c6d253dd9b724eaea789389aa1e3692960c4c309c2138c26e8dad1b6a51ac6d7431d8d163684031811d1b36021c05f81b7063a1a4c96084c309c2138c26e87df1b5a36d46d7886f28d54b0618e868b1b42048408f802d258219d46db936b80e609141238da52a5632fa960c71306394a966d2925f848632fa18ec31d0d2726f46d8431d9b721a4ca76925f006a1f446d68da728e21a2c6d0866f00c604746cd8087017e06dc3ee87b30242047c0108303063a259c11787451b4607d4a788d9f1b4a18c4a4692e0a4bf135426895348d2701cc349876702991a4e090811f0c6e1d12345d4fb24bd101e34586930e8902fe1528033017e08cc9528db9080e36b405f80cb022201cc18182f32582199c33f870f0ffe36dc09085131b3217cc6da921d0fe6218469884351b614b0605f82a5256b00cc11a52a5817e0a94019823305724ad46d44407817e4a9420380bf006a0ae4aa78db8a56b53dc05f52a5817e0a9492fc0330465263e4c78daea36f10dca8a8cbe91db23b46cc47ff8d124fa2194c5f31b6902fe6d082af1b460ad46d4832906aa02fc15b8db900e61ffc6da9035a986144c2f947ff9b420abc6d182b71b721b746d782b51b520ca41aa8d9b06820aa46d28073005a0a9405f952b197e009c7128d9d0196044401a857d131e1fe43ff87c310de11ec00483a71b5a447c2148590865336841548da500e600b415280bf056a36a401380eb055e368c01982dd103d02fe6d08db1055e368c1548da5056a36a415b8db9017e0a94088807309c636d481a838107120c0c1798d9d07061b6c2fd93ab065251a46cc5035856e36e426e8daf09c236b41d384e31b6a0abc6d182b51b52032c088834106aa366c2be898f0ffe3a96437847a862f06fc47783171b51229e0de81b9037e36646cd88a71b513a4e02f84c9137a497a73fc037084e)))) (q (q (ReplayFast.packedGroup 6 0x3fb46d784dd080e36640088073002614f46da807d010e366c6c185931cd217aa03ed5071b3a101c6cc8db1137a097c6d293ff065636cc23384c7035e01848dc91b3046a44f4a848da08027541c6ce84071b3236c44de825f1b4a4ffc1958db308ce131c0d7801308f6535a009c25f1b4a4ffc2038d991b62131ca838d9d035e26f41958db308ce004c03e847b88564f2c6d5432b898e06bc21985390656004ca6b437584be5412195c43306e9097ea838d9d2a5e0cac12f8db8865736c4a838d9d00e623442348dad1fda36ba12fd4d31bb236c4a838d9d08be36b412f8fed1b6a0cac6d7446989ba0b04a954407802226aa1bac1af0a7201f21b0c4c70856448211ac4c700fe26a446780d51b56008c21583a3046a199c2094335aa0e367426e8daf1fda544a194c24b1b3d050e9838d9f2a7239fc0a1431d8632137c6d28427006e4e84a81423b9b4e0c746d2823b1b610c761588089064a03dc181806b00be0044039824f0492369c6db8d9f2a7a07fc261831d06c201d41948dab00b20cd21b0c4c300d6004401d80431b560cd69df93eb1b5e13346d6431d8f7e0c74420834106e90ca6214843124d236b46da86851aa10c7600880730f7e1f14420880b202e5394a948d9a8633350c6d883159b4e08ee1818319062a0c6c1898d991cbe36a2115c6310cc507d60d881e083d70b2c33f895c82bf0eb49cf41458e060b7a05fc23f1b3d00b607b8d9d1af25402013c6fd054500460f58dad29de05146dc822b1b4200446da8027005a02fc6ce950727ee4a9205fc1451b72270c349815f063a366405f8111035e216a0a2c69302be07ac6d6831d1b320084a788da51b6205146ce88c7227e32fa0a2d4f11b4a057c18e8d990456368434980bf03d636b433781450669057e349831d1b3208ac6d0815f035e06ec6ce8da92a0e32fc12183891b49057e18e8d99045636846d3815f1b5207ac6d685391b664fa411e8243048a1de46cf415f863a36641158da1017e0444183815f1b72270c78c415f847608ac6d081eb1b5a0c746cc8061017e19bc0af91b92366475ca78822f1b4a00640fa84131b3e36c421b926f197d057e0088db502be366c013802d00e6022c6d784db0b2649e407542c38b2617ca11dc23b1b4a03541158da100421a2a11dc22b1b4207ac6d6831d1b32018405f82c1057636e46d1866f011246144b3422b802236d411582c31b46022405f82bd1b4a35e418e8d9900c20b246d481bb0fbe21bc11d80e900e617ca11dc15f1b3607ac6d685770b2623d46d7422b9b621a4c0af8d9b024a048c18e8d99017e0444019822b197e541c6ce81af065236e43ff89c304760c0c78c432982be366c092831d006a0084013802d006608cc11a93af0cf211a438e8da484570c746cc8db10d2602fc088803304561f640dd8da90066101a193c4db294508ae0f58dad086e00446da815f1b3600d4039808b000636bc03a84db0b26122c3e385eb091a21fc2fa84fe802300cc0088da104560b24aa880111b4208ac164831d1b3206f40f58dad0a7a057c6cd8125024602fc0888033243a1fcc4308693239e022404580131b4636bc20b866704761b7c193874484571a4c6d481eb1b5a044418e8d99045606f429e80bf239e270caa4422b8022368418180330db1004618e8d9900220c1c1158da8802307ac6d683291b7219bc18e8d99037a14f405f81110d2600448e7422b84564e22194c9c306510d166ce8335871236a2194c693063a36640de81eb1b5a14f405f811110b508ae18e8d99037a07ac6d6853d017e04446bc94f11b72270c42d415f83d636b418e8d9900c202fc04381b5045636843448da508f635e4333815f1b6a14f426987df10c234c420b8429074636ac12193cb197d057e0f58dad29de0cd46d4802d0d123694194802700e635e41b080eb063a36640da808700c202fc0889223233e1dfc181838106820d140af477f810e08ac6d0831d1b3206d43448da51af208f46cf81eb1b5a02fc08891cf0a72090c1228db30ef332fc89e8db6866b1a246d2822b1b420c746cc830706691a261158da1063a36640da808703d636b405f81110d2636c42638da70ef23c621b0c3611b720c746cc81b5010e07ac6d68061017e130c26e84e30fbe36bc6da8db110c21a2223dc3611b720c746cc81b5010e07ac6d68061017e36946bc877f0fbe218423d84dd09c636bc6da8db10d130e9c29e91b7082111ee6d2831d1b3208ac6d0847b060e36a4181832902a200d40108027005a01cc344831d1b3201cc0a883611b723694194847b060608ac6d083071b521ff46da8d79036a02fc04380610efe488c8cf811100e60e0436e8341131d1ff60168027006a00841c0919b206a0d7a3bfc31d1b3208ac6d0847b060e36a41818da506520d846dc815103d636b401a8021004e00b403984cd1b5e1b74344c381233625c223dc1eb1b5a53bc6d283351b5235e41b08db9063a36640da808703d636b405f8111239e14f473d8db4866b0ca46bc83611b7208ac6d0831d1b3206d404381eb1b5a018405f8027005a01cc19a922311e61a24434853d1b4636d496080eb0dba36bc1d3847b068b15dc93c433583d653bc6d643299af20d846dc822b1b420c746cc81b503d636b4088807301d20b341638da91b460c1c1a283350d12057c269857706510d863499505063a) (q (ReplayFast.packedGroup 6 0x16c6d28db1002236841838247047e36dc0028d9e8023016c6d280111b5201ce0098cbf22f2367c020802d0632101c6cc8db1037603b402f824d104a517c6db82091b461a0ca9287c30765016e0088013197e0924121805b1b3e07fc6d0405b805a03540098cbf048608cc6d040119b52016c6d080bf018a36ac6d880110112368c103808b1b5e00b406894351b3e004c65f80732aad04f63078326818b02fc00780030606101c6cc81bb005a03b40098cbf1b62110c9848074817f101c6cc81bb005a03b406a8013197e017c8dc91b31b6201cc05f8da51b56093c1248db71b3e265c9808dad0cce0d8205fc013197e00b406880cf002201cc6d28da706260c6c6c281ff257501ce0098315197d016e18184071b3236a40dd802d01da035c0098cbf00be08fc12382431b3e36dc6d28db1000b016c43391b91e321efc8eb8005002a26e403a822f1b5610dc3338c971b59016e0168db1080e36640768013197e02240078da3027a272c8988dab0f8a26e2016c02d00b63684009925e80b700b402d82cb0f59016e6d8802d002632fca99802d00b619fca81405b805a004c901402d802632fc6d2802d1b6e02fc6d8805b1b420af4342814280b736c46d280bf00da01cc11d805b099613146dc8daf0582024c075405b849608ec0628da3055e02240098cbf1b4e36c44de8da5017e01b402d805f00e646e48eb8967060607ac6dc82c101d609dc1c191c883d7369402d80c51b460abc6d889bd002632fc02f824b011246e48eb89670fba48a40fc81eb057e09841b68da88497369c6d2838313c908ee0628da303f20abc0098cbf1b4e36c44de8da5017e017c07484c309be13846da8db903d60c5c0de8d9883d702243ee9229065503160098cbf047e19e205fc0bf1b5a016c0398db1018a36bc0f58da30122496492b8da100d236640098cbf04761ed415a8450847706bc0dd834483d736b402d8013197e36c40628daf248a217c3d981eb1b420abc4b3823b0f6a0c0c4778d9883d7095406280bf005a36dc039877d03d61ba2062cdb1017e01cc04992571b4236b402d80c51b720b0407580691b3208ec36e8da28477131c0098cbf137a017c6d383831b522794183952523ae259a062c4c7002632fc21b89bd00b6017c15b823f1b3e369c1c783831b3a36a40d8847b1b46395ca9291b3248d02fe6d680bf24a2130c02d8013197e03146d094ff1b3a03dc6d8824b1b72138c26e823b1b6a36bc8d9808b1c761142125c013197e0adc11f8d9f1b4e0a341c18da313ca100c3da825e8477004c65f84dd0a7e36c2062d2510f3200b46db94d90cfe36e40628db082af517c8bc82a0818b00b46db8013197e055c6da84031b460c54a2f40bf81d20b7c0098cbf017e0a4414b8da31b3e08fc6d08da7071e0e0c6ce8da90476544441240bf9d66369a02dc24b1b42199c0168db7002632fc02d8d8905be36e407482a5057e0aec3378dad192e36ac02180bf0d9e0ffc2ed40bf802632fc2148db1137a132c72b85911c4d016e1258da10cce00b46db807305b636c419180bf1b5a01b402d8da301120abc0628db509be03ac0188426818b115c6d58013197e229c749405b805a36dc22b806d00260044039828d24b2016c20c8e7f225102fe016824b1b4236c413a8db7002632fc26380c5064a368c14680be864b36d44de8013197e017c04482af03f2543c6d481bf23bd0c8e016824b1b420b6c3338db7002632fc36783231b5a19bc6dc823f1b3e0a3488184dd0bb50c8e33380730646137c19284e11b710c966da950f2a8d0c8e03680eb00621082125cdb10cce00b46db930b1b46092c6dc83231b5a004c65f8403018a36d2125cd890dfa5362016c02d0cce092a191c2bd002632fc0a18db0846b0b044c4402d802632fc016806b236100b60958013197e00440398235048e09346d08d9f1b4e495c8bc81ff063646942618313005a4aec6d583231b8a36b2191cda91b72137ca764235825601cc16080eb046a092e0098cbf048e09346d093071b3d08d60958db1002632fc26e8daf09c236b492288610f8e138c6da844d137a08d46d0868f00ea004c65f8011000a010c0208dab1b3e45e40ff92bb06060c8c47642358026091c65f40138d12199c125801308d23692009cdb104960ca46d682351b72004c6db812b00ce01cc34982cb066a03aa125c6890cce0ca46d682351b72004c6db812b2a0e3674033801101aa042c6d28db1098e10d43458da10496367c6d380511aae07fc189832500721ffc1d083bb082636bc8d995188d17004c6db80d701aa04ac9b54689802636dc09586891b421a2c06a80d726d51a4e6d0801329791a2e1948dad002636dc3448da10cda5514234c3291b5a08d46dc80131b6e04aca838d9d00ce01cc16084691b6203ac6d789bd098e10d427183a71b6a104c2fd91b310f613fc96c805322211a2611a8db905964e8498080231b3e44440098db70216542a194c0131b6e08d46dc88d11b4a0ca434580131b6e08d46dc88d11b4a1a2406a930129891a2e0098db7046a36e44688da50d225312344c2351b7223446d284e1002636dc095806700e603ac16594c48cf336946cf847b857653f21bac2ad23710cae16f82750679097e4db8dae846b004c6db87191b61004e1ba8db9002636b403ec45f12be0094467401386ea36e46d895071b3a) (ReplayFast.packedGroup 6 0x58c19ac5472471058e02d85cb133e054410f81631fe6237c45c883723c61e3c35e83ff152d058e1b682e30e76058c7f990e31d62237c38285cb106e267c0a8833482c717142a385530a520f9c532405b94fa1cec39e821f150e016c192854d1fe6237486f816322c60db452a41638b96058c10f836d00b61cec39e832514a9058e02d85bb0e76165c0a88a870e7a087c0b18325152e29542a690e30e0a3fcc46f883705c60cd6194834e80b72a1c0b187670e7a016c6358c831fca17747f98eb10a3a510a02dc21f08d23fcc46f8a7d106e0dd4543893f0e721cf498183350f22167c2d1900313da1bfca5c90ff08a20f7432f9101276208649ea838700b50cd639c940907820cd2234ca870a9a29f21bac21f150e058c29f85330d4247cc46f88370e7a1cec1ba8a8f0b760c9423486c508f511a65fb846916f111ee39d873d043e2a1c0b1853f0a662a3c19285bb06ea1a848f988df106e11ec2348a2e88f7237486f88df11062f345f1914508f514ce2bb85e90a6514fe3b184490a9a1b1463545338d4247cc46e90df0bba45ac72e850711161a0c3b1874d0cce14cc2a085430ad6119c26a830708c23f8c6a094a51ff10dd639e873b0cea50741ba45338a0e17747588543060e3ff228ecc6b26b6320a1bac6a123e6237441790df11be220c5438163043e1d341ba82e306da0c343dd8fa70a7a177454b86810ec61b14380856b213241cc1c3879b0b763e1c631914518450dd635091f311ba437c46f889d11062a1c0b1873b17c62fdc2a686c5179a45141ba847b9cce2f62194c2552841058e3a6816311be441a186c30d0a6e458a0b1c21f02fa1d1c3a688371106058c53e832905c60db4543854d0a063fcc3dd8eb121c6235c46e813b02721774314882f06160adc23d87911ca650241e6812d0fc220743fa825d02b60d3a23dd47923c60974905815a855f07e4157825c87670e4c95443758a062fbc5ec85dd0b4612ac2c083c108e6187a194c16314fa220c39e873b06ea0ecc210873d0e760c941948bd887670c945f54375a68a1cf41ba8b6b080e2faa1bad3451fe61cf41ba85dd16e2101c5f743758a061cf45478a550b4640e20b1ca7d06ea20dc10f873b150e15340b190270b3e0ecc23d8bd908d2400a23dca8706ea058c81383b30a9a20dc10f873906521142234d3b506da054488e8eb088a3168c5f7947906da0954871870525890ece2d1873d0e760c9454741638a9a3fcc281873d0f220d8c17e83b302c6311c5ec81691299058e37d8163151d0ece39e85dd207229521bac6b90dea0dd462e85af07964d1491543759106108453e421f8ece2ebc35e91f311be22e4441821f177a0dd459586f507fe2e9c1d984218a9a0caa1ffc73d0e7634ac17f83c127f10ece3b38b9f043e2ef435e8375165647cc46e888b21be237c5d7817d0e9a0ca45d385030a9a22744418bb526c6177499290270b0639748b5850906c648921bac767043e2ef435e91f311be22744418baf07662e9c2a6832b173e1d9c5d386fd02c60dd497b8bb486eb1bf43b38baf174e140c0b183750c3d0ece39d83b3078234aa1d9c7670e760ecc10f8bbd0d7a47cc47287b711be22e41ff8d2a880f5074134870506b20dac87143ff8ece0fa41f083d7173e1bcc328821107fe100e37e9491053a1c1447443ff933624fc133938e87671cec3b183458b8a0eca10fc6bd23e623943db87670ec61ce439d8345172a0ffc3808403043e101c5cf86ef09e61c9438285c5127e1d8ca488e7904ce15cc7a544078ae65042201c3ff0ec60d143b38b950d7a47cc46f8883175e2e9c8a28b9f1e26100c10e94ea880702bc2e387010cb20a8c2e792a887ff1d9c1a28b950d7a47cc46e90df11be220c5d787390e760ffc5d39145173e100ca5c83c12812399c9b144038ece2ebc35e91f311be220c1a28b9507fe2e9c8a28b9f0dfe140c44e873d0e7619d473c816306e90ffe3b383450d7a47cc47287b70e762cac3788b951a560fb45cf84f326510ece2b9852a868b1af48f988df11061d9c5d787390e763b943628b9f068a2e9c1f38d2a86eb2ed49b184731e590d16281854d0b5e14741e083cb177a0cd637c865c86531bec0b1c73b28a6426c0b183288657140c1e585af0a390c9684a832520650ca69eb85f0864b3f1463f432380424a6a18ec6fd04d21b9a18dd03d23390c662428eae862f086c17f4315963216c42d68c6e85530aa401c43138156016c154d0d707b634aa148d23f241e31ba12fc7970f2a12da125c703272108ee63c879e84131d0439c832e840f13240df886683d70b34975414381fa0dd209bc7970351032e07f8532818b50f48bc40bf99323252051c057277d01ce38984dd0dcd016e04680ab27c900b623f80138df639e2008c35525e24ac48b985bb0145001600280111b420aa415a84511b49004600280cb002632fc0088da9055636946d8831500e5004600280cb00b5001605f800529de36b401680d701aa033caac8db11b7200446d0936b1b6e19f488140bf800a02fc6d08013254902fe6d88011a9de36b40098cbf0992132c6da8db90d220c72002c0050022368402dd4f7080e366401680ed01aa004c65f8233047245ec6cf8249049a36946db810d0d0a36c46ce8dad026e231a008c0050026398a002c4071b3200b407680d7002632fc02f8da90376))) (q (ReplayFast.packedGroup 6 0x20dc44e834b0e6a43a27f1c1cd02ed3f6e55e86f315893f6627a87289f6f0f8c68e4fb18aae3e3271ec01f1c793eb63a886af0edd3e6626e848a9f0f0954a484f858e2239e27c0d15b1ed13dfe38386d885e72f4c2ab8bd8856b1d0417992ee85630ad41588fb48d771ac435d8bcf06ca2b9a7bcc11f29f105e609181789ea3141c2ee85409e970db48f44f4786da458a7a2c4f5231533ae0d68cea99e71bcc6794b3f8d462cfa7a0c1ad266935de3ac8fea886b10d46bb4f3f890251ca796c1af29c93bee044947e9db316d4a274ead8dfe3f62003c1b7000d3a4e12192f89d03123caa1461b8f52186a73fc4c722ad39f614791e49ce70a4c8b24e718b864d5a734c0ef1c99399e29a942e9ccb05fca144e638b6e3dfa68ec6f91a3905ee0e4817a9c731d2c71c4e5f89b64f62188c0610621395e2d690e49ca71bdc98f44a58de6129271fc7631d5933be0d78cee9c7703f47394e278de63bea2a9c5b92765152e2a9854a9c3f16ac7db4e058bea4cea6eac5b9246937362d192888c770bc431d4db981423a626dbc3ad076e14ba6dacc1b0ba6308a6d9c0cd097936c637086e709c237526d7c1051d451026082840899d703c4a6044bb836a33aa064c53d097608b406444bb845212ea6d6c295230d36ae267848f0bf625e48b788f69b5309e46e647dd80c206ec3ee4d7380ae0ebc25683f888a31144804843b086610b46b9445188a236a4222843f1af536a6851844b1add114622890a4994b329483849ed8f4e27b26d3c4651c010b2616482389b4b47f43284da38b0211cca704da196320d32303c5ab0c0d367e2e994008c5b189431692d09b3b0da43ee4d9b86da3b8a6ccc75f1f31365638183571f02466a6c2c5d306da472a6bcc5d1280135c690b81832481353e28187530aae16a43b8909d11be23744738883111622cc7298dd10a8614242ff804d035e04b407f87e51db109fe363827e9a83034c2f844fb838e13ea69ed23b0fb534d63828e8c8db31bbc36c4c5b8e0e316c75f4d318e96402a697c7a90b821882041c0830ed9345e2d381552629345696b876e9a271c1c92d4cf38b5e4012672c7471d0132fe1e0893c8c37170430d4c998c4a3fd264ac3670de220fa63fc2e32635114622890b698f71bc49214c778d5a2ba2637c367012e16cc877828a8efb0b543be4c638b7605a494d4c5d8e921d2c60a4b3f8c4a3afca208e3e939b1b9c37082c70e2515664e687248aa72cfc2a98558967f297c2a68a60963302248ef4a8f8e0e3a2ca20867294070afc16f80d3254d27b619f82fb0e7a1e124f4c7430a1a143c88082fe8317228444e88f1115a062c30049e58df643fa4ebc5ad155508ae37c822a93970db459f49c389ea2d024dec049079e519404d49b98c461cb472386e2936f0c6439f94528413082434b49ab8aa2425a4ccc9990351231e26388c6933706bc0ee49998b76170467249978f4e4db24c7c67f28a126261b38365167d25c60368d4e92bf05cc0bc81cd0b2925766b984931ae125360ae841e91f700cc01b92990cca0fea20bc0571d8d0326269853d082d03062ae8891112a215c4048411019203040ee48f5a086463c8ec48f3822a4afa477c4cf259523b602a81a684b707e4811825a91d31bf4935463985ce18e49b048d19f3e08740b148a785fa3b4c176814a90bf0874423c799272e08aa420c5130a224402355c69f0d361c143508998817f1aac05f48178df6387a3ffc6ed1cf91ff601b8273058e0ef23ecc63f06311ece358925a8f5b1eb43d98d17047e3d1a3d9c249047a34523d6cf411a26090c79f477f80660084111405180a2233a3bec6b50de21c1c5018d468ef30d9468646df8dfa09a415046d989ea1c92349c22123390936349824d1ef21b642fd89e88db33e141238d2e849b34d412682411a8217ec69e46938d263d147d885fb1f591a4e34986d9047e3d442fd90008db334842fd8d948d27275c7fd469187961012330c62f0d8a1982347c5b30dde20fa345c21b23391a262d88ae28d07525454046798126136c972453f8dde1bb4624453398ee174c642452988d22a6c5418549151911a623485571ce114765368a730aae29e227dd1350be111ee9d086e288a340242218d7c880f18dc31886ca866326cc198434589be1b42192c767256632b4a0d42d785da46fa154c3670dee3f6a144c3670dee025c2d98288843f0f8477641638e02198a02dc74d0e721cf439d8667043e016c0b18325068a0aa416b8a8e866b1c14a1042d78a0e177419a8ff31d620ea446f88e511ba0dd41b5837306e21c1444e87b711161e342d2835b0a82054403284d50b12022c23983a708f2379c370886b10de1bec8d987df189e104c27d82d7283d0cd62e2833486eb141c9ac42a9868a1cec39e8163064a016c2e2821f0a56151c154840716e10aa62e2873b0a56151c7f988dd21be34ac39e82ff00b2314c49f87390a0e17748b1903906d61694674835902ca08041549435063a2d521a2c73b0e7a058c02d85c50ec614ac6958547068a101c5b543458a8e3fcc46f88b9078215cc1f38c7b0d7211d20b1c05b043e1d8c39d816317d60b8c1b683450b8a1d3439d852b1a56151c22a84611fe6438c46e8705105e45c434c416394aa016c10f873b02c60db42e28a851d620cd62a3852a82c7087c1b6805b02c60cd4758416380b6) (q (ReplayFast.packedGroup 6 0x4272851c4c7082142762bb815aa1331d0c29750958dfa1e6a840c6cd09e11ee62a687b91b1f16c46c7507385d24d7a833c2571a5541463b18784a09752347975041902e1cfc84d462d8c5618b26c7c54d1ba136061248d3e914f05a46c09133114e40ca6c0c7431bae0d5e138835e841f1d141ab820e93271d4c3aa8992956f0d8c1b28ab6886b10d46c790ad217533fe3a0873d0e861a6c9998cfe998701646884aa786c60d945534b1f81d20e0221accc3086a360255ccb1f06ce2ae281ec3e3297140d636483e70ace1e043ca879724f940962e28530a0371ce439d85672035408ea238b2a8cbf18d40ff865e9bdb124c4604dc99b9237b280bcb0d0bba2c1a744c7190e4641426eec08f1d1137266ee818902fe3722806c5b50b7a145235fc6b50d7d3dd67ba85fd2199388e71190b1092a428a805c087230540262c784db27751f563ea813ea00b49e430c500389aa1052800c7ed109e0f427ddc7490e9631ca7dbc4c5092613fc903809c9edf158c760c5bd0a613a0e86b852e9c730e8c70cc06509aa46d2708c7451baf144c28880389ad72bb457c8aef19b238e26a0c5cb1b79349e3648fb69a4718c47c289cc96330c7426e8f5c935b0b3c69348a78912466a421c0d71a811d8637e863f04ce1b8a38dc26925191b2e3a391f88d0b05c4093c513024d109673f842511fd10f60488dd687fb021c421435383960d4c69143c5878a0ff47b7443180c2018c76043fd8bee48521e2c5f924290e162d985af15bd0a6e60485b315cd0a3602983fc817f02fc365908a84b71cec39c818d8b2e1e6437141598b6629b20abcfbb0b6216bc57c41338c7a12243744131870a204a062c367166501c6865871b2095001e7418133250203147148f25022a021c8b4830105fa4c441768007204a47fc97091791c2240347e781f900c601c491e814e80e30114176806904ea086c9d283a10f5e1f3470c8130800f0bf417680c522d2001ca7c905a800f0bf4176830122d23a0c0999281018a38a4792807102b238440c28007201a517496f407185fa0bb4180916902664a040628e291e4a3a0c10d8071029e034c0e191111ebe23ac6b040c582664a04769818d018a02340828157204a45a418082fd00aa05647de8741040609d4149829b078a403479292731ac210c412d8fcf04660b2c3714157818a04cc079d1ff060103161808e831c2201140c68ed3022604cc94080c504ea0bf417694331e4a06140ab902501e61d820abc18d02664a0406282fd05da50cc792916904ea3b4c14b828d02ae40347e7838904b6416a062ce831c2201140c68ed3022604cc21e9025018a3f3c1c4905b1ad61fb48c6812d030a3c940e08684887b06340999281059e10f410092df10db207c06a80e503e21ea41cc46859bd20bf221ece111d0606340999281201a10f40c28f252866048c17e443d84f203cc74180451da6044c3b04159826601540ac80b0831b3a0c7698f5f02664a048b4830105fa0634708808d00aa05648ff80b3204a0f1407e8f2502fe49cc6b0803f10da10c6121868520b506360d78113008a0624078919282674a04741817d02660bf47af82ed031a3b4c2188e110fc60114078886d20b510c69398430831b10c4099928124e606340d0443182663d7c0be8e831ac200fc07b843120b621b421e8ed290db06c40899192886304cc17e82ed06024a0421887e3834206a42dd93c288630564218902522d245ec7e782fd05da1d0439e928100aa0234099839f0f2a1e5c3d381a32786072c1c080e1059a4e943f1821d048a421436a86cd08361a7a3f1c0551a2202d41ee848129c110c614a918882b303540838103204a35848b482fd0e861cf40ac82431f9d0f16691817901be16e479f93a482670bf417683010e8645a40be8e8303da07940a78ed302261f8c792808f03363844022812d0fca1f9c3e687c5102635841e280ef1cd202640998275210210c4695856c902749c418047e386021f8c9388d608fc73a0c089830122d205f401f812d0fc21fac3fa87e320b6204c8208fcf28be40323f1c389204a090c342d17b1f9d10f68b48135114d10c6101805912e2088c8388659087a4212099c4450266016483343c59c2235840778e83008a05f421483c5256648640d043c59ac23a0c76981130fc506364d6817a80e30c04214821b00e2233c6b04071831a0bf4180821b22d24a0498893a507420bb4214821500e2145c10e8e83007e0f14838843120ce4efc1fa9079091a092c7148f2502623a0c08a817f1e1e04b484187e1109623ba1e2c03f031a4e941d082ed12e24acc1da814f1bfa419c792907903a23d7c1e28115210605fc477812d0fce21b2099c43b088a41c44b8906680e301c47414131829e070c7af40718852233c6b0803f00e204cc098817d022604547698e291e4901c613a8429119e358401f87e50f9a1a147af80711c2203bc04c817d030a50cc792407184ea10a446780711ac11a163f287cd04ea10a44678d611c323844038c293052a40348128071049e090c8428fcf22f6263c11b905b210e1a1483884d5163206dc0dd8f2525663b4a58cc0f900be0a9c77d8b190fce00540984ffb81120a9c8dc4ff9a35a29aa3bbc4bd0eee12da62bcff918ae1bdc5c04ff98dea1bcc5ad4fed89ba26427f5c48500253f964a6869e8e6b1d24376943a8697) (ReplayFast.packedGroup 6 0x14ac28781a68417082c667848f093233321d1c043281d069e1d181a6a02b03d44de4fe58b8a48e429585310a1e14341fc8fe500ae0e8a794c2e91e524672803c215127d1c863b988df1172171417482ff042219441e085730a610c4e1748f2f05fe1c8410083129feb1d244968ec5181616946134e159c2a00f40778d029fcb4bec1fc4fc38b4245327cfc6bf21153ce639f87431fc93ca66fb85c51c86086c10a933700393c6e0ba877f23392b86575854d15c13be60f786209d071c147fa401d803a3a0a21ec01d0879377600e8ddc9c2300747084dd7803a375a6d8c01d1b610ad600e82b493d300744f44d95803a365242fc01d10bd210600e884091a300744684679803a19e247dc01d11f5211e00e88468c73007431c4313803a0c4a051c01d01453b4600e943483d700740f54265803a099273ac01d23c139b600e8f9e9c9300749064e25803a4fda6aac01d27c934c600e93be9a3300749ef4cfd803a4052665c01d1e71321e00e93a498c700749cb4a71803a4e6a4edc01d1f85273e00e919a8ccb0074332481b803a206a4aac01d12a9272600e9258935700749734993803a4b1a4aec01d1c49253e00e8ed0929300748034945803a4402075c01d01d500e600e8038927f007486b47ab803a436a327cc0d0de61eac2e0864f0a8e188249dc53b1eb9246660687ab123230ba348c72f0d2124de2d185af180924ce066869e925f16c42d78adc925316c42d48ae491f323e42cc4691907e392c45d872d0eaa1a445c6472f8d621e441e588af0e5a1cbc4998d0492431c0c935491989ea42a2457ccf31ce9161e057861f034e11cc2c348818c6e4fca344c5a30d11062e2e39444830f095437141838b9a061c7c688af1102060c9a34187830e062c94f49158b463b12488c21113d924362e58956878f02e41e380550455242e05c80552339234e401835528a5229e27185f090071bec24283190dca18dc73d41e3a136376c39f81e28f73007418d850b02d2229ca298c628c0b16ec30241e38b72121418c81e30b311eae60c83c918651a3600e8dd7287e00e2302d19d05d205a46ed88ed22664a6a2aac7450a770074346433584aa0cd2248c6fb22b9109e46986d88747321c0d4438b86aa05da172c767084d093629e842484534ea40a4420b92ba332a09cc33f0601007600e833f027224da09dc6a3254104e62aa8139127e00742e98604827300742b4801d01c71e9c3c280e18e7a0bf206fc3a3079d03462818d3081930874380890c80db1bb4730406b8dfe43aa034c7a92381019e36a84f0803b00742aa405d8b96186a00ec915127e00742cf8937129e15443a989ab11be239c44e88b30f72170c2e285b71252244449d85cd1e524354920914b0306124473640298dde33d200ec0e1049a1ee448a893f01be0344036806b00d2019c00e86a113b600a483381f11242151c4a78945123224dc48889930b5a03240eb81d900ba3adc67e8ecf1da63b3411684c71b89017648c806d00d601747e59467139e27241c58e4880bb246449b8139125e237c4c98747121624fc07180df0a7a14ec8a58ef9098e01ac033805d027634dc1168229041504ee1d184c700ba010ca4c8dc50f7e18943d582e511ad0326036806b00d2019c7af8f591a323d6c7a48eab1e3603ec26383a302760322014c24d01c200744ed86a10f720f041f08461129e251449486f312321d543b788df217622e49fc401d849a0384036806b00d2019c00e8029205634a4111829721260cb417e8cfb1006253a070c915049a1ee41f389dd01c2037c068806b00ce0b7c81586c520ce07c41cb836b1242151c4a78ee312912486036806708d51aae84c82fe849b1ee41268d55122a1aac230892093c70bfc3a18d2a9243151c19c892123b624fc4f1894f125229c44c992e892430ce449f90cb13c6253c49b893b13261dbc49085070b420ba481c50cb8a161852355c7b90d5642ee17f87430a5527f61b386ca8d571ee44fe89150a5e142c2988547049a1aac36289e32196253a355c50b0e7e1cec49f806d00d61b344a789371276173435549fd84221ee41e083e7287a4332126cd550f7224540358067067209342788211217627f41e090cd929e25144c992da93fb038c06f806b00ce14bc28585eb13c627f285dc3e723ed35563508067122a1ee4126806b127e038c06f85f1281a3552126c06d00ce0074014838f1d6611b41f390bb127e038c06f806b00ce17c4126492f93261db23dcc9150ade43340368067129e244449789370f720f042354e4981c203443cd8e49073d24864908e6b123143be1b28d168e6708b43568732a19b05f486650e5870e1e6a866c915127e50344a7892f1a9e24da401c94910062462856d0ad05fd276e4ed86cca163170484a4915922a246419c9169122a246266ac2d51d35245648a87a919aa172c49b85dd127616d430b4cd580da01ac00e894f0d7a3bdc7468fa712921c141b5836d0d32248436282e91e5e523417f491580da01ac00e80290a8e253ca3788df11c2220c48a8ef7075239ac4a4870512421a64174941d0d8a088c17f49158e8e158c49789370f52172c2ee893b0b6a1e6c66a81ed122216c464a891522161c0485850cb9dee252285dc297044542de2b49166a16342c44a2832b125142c649b854d125d42b63a18cc4a14b16dc8ed509d822e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c4804689838a45f40f8464f925216b4609461b86ce409a30bc363204d15e624486e0892336d42e885dd18390d261b690df106a458c2e583491ed100ee01d8a6a869305444cf405d82fe478a01dc6bf14720d24525803b00ba0db453386ed0922151c91c86ed0af212422bdc1550b4e269a2bcc2e30eaa47cc7d38ce511be237441b90df105e3da41868579183512463aa876d0f7a392c46f85cb0b3e20dc7b481510af2267c5718c050b5a1bec78e8c2286931afc51c805d0b8a292c01d83490a8e40947f28ccd096a3c747fc43498eaa299c2e286ed0eda392c46f883706da1ef48f185cb0af205440d1899f03da36d201dc03b1472292c553836515ce1ac4a238d4515d21c141a443c98b7a336a1a4d4910dfa39e4195c6d528be4f42188c7a923d500ee02e85c514721d543c78a6714960d8c01d8547065500ee1b682e31bee17143aa86b11b361dcc8bb87bd11be2374382870d0b9622e441b90df105e0ffc18883490792142c91c899f1cc634ac0a883af1ae60f041a781a90ca219246d2808903ee097403c8627190e208401d87af0f760c2c11f81130daa33c21e4cb470792309a1a4d3f50bba0d245a48c2d0793524431b945f23b90d262e28cdb16890cae85d902500db0844866405d98ba0d24248805d183230cc5cc8bd10dda1d6c1b6832b107a478ca3c815104aa01b457585b129261c143838c350c6e26dc37494910792303423982a9169d01b660c86ed0eb60db4195883d0b76152c036432b92121e4c3d08e8b0b5e1c1461a8feb181901b61b6875b23c651e40a8825500da16bc4db8c0c80db1bb48e588f10b9622242cb8c210e7e0cac18c8c0c80bb1afc02e84910692317403685470e9e292c2bd8c15171e0db43768617107a24243c987a11d160e143828c171fd6300230bcadf23c651e40a882550c2e0e144db8c008c2f51e412a91e302a20db48e5949311aa172c382870710e6305c31b86e9136e5244371847318022d0c3ca87991cae185c609457b86920174248806d0a9a307c3768ae10b623392036cc5d0af61dcc46f88370c3601b45c78adf28f21bb46cd943b04aa305c1c2863706323002036c77311be01b41b691770e0a1dcc46f86ed1b36383c7308ae91fd624ba30dc837182a2e5c57391e328f239840a88255136e333a036c06d157515ee5e78bc915961bb42d88e0e80bb1afc2a58a4b069212442bd8a5f0ee6237c41b86ed1c1e1d3c45785a90c360db48f1947902a209542b8805d136e4a3a30dcb950b0e2e322bdcc15172e193c1b68d9b0de245dc6188e0f0e0a16bc31b88171811124630d849117a20d9457544918c361aec30d857b0692292c1b2836315be2b9c664836d0eb61dcc45791770f7a237456e87050b96437c2dc84908c3729ac35f83491496186c2a38a3906da0174224461b86c616ec3b988df106e193c34489bf171e2d0c171836d1b3645dc3de861b182d1a263b988df06c61e443c7922b07821a241b687bd0b9645dc38287730e9e22bc46e90df06c616ec248c4912082301c7a58c0289231ea478e84910dfa2d02344d107164202bc4a3464f8ee6237c41b85bb13822e5c5a582e306da366c8bb87bd1862186e38285cb29221d8493a82550d1a0d3c0548f088b0f1ea424843498692161c5cc8bd115d60db41b28c7e8b0f1afc30d83490d1231742c3864f1472299c1b686890dda236441a8f6914c60554664464f979e190e3768ce48b0f1a242c387550c86392c3b9836d11be20dc7b486ed1ea9190ea538bce8c370d2435d83490c36292c1b28cc88c370d242bd875514960db455383650f7a2b7c5739463115e1ea48768adc8af72e0c1b28aba86931afc62e86910af630646198b9917a230a43ad86ed05c60db428285a311b2472c3d890df106a174431187a1069230bc382825503da1ea437186fb0c9d15ee348857b0a8e112430d85cb1472498c7d34587972e4474890457b98ba2f1c3aa876d0b0e24541b687550eda237c41b8c5d1ed215ec6088e6b0af23b122bdc2e30eaa1db446f88370692095462e8d451cd61c1449b857b288e309c31b92c48af71db446f88830956168c2bd864319c924565e489151795161e46f889d1106305461285a30a0a12ac70789370782161c5c84bc798ba2e5c88e8ec4972707b4697469194d61a449318a388d231a4499885470c36112202ec05d1f4d1a468f988dd21be440446f87910f1e2e4c5e383630d2230445a3922b078238049b4469186c647cc46e90df0d222d0c9fa937f18251a468f988df06c61e443c7922b0a0a0f0434888dd21be237c44e85c70b0e4fd437d8bcc8b0f171c2c34bcd9e3a2d225e3cbc9179633cc9fa8bc7179a1bec3d490fe972722743c8878f171e2e0c5c9910724560d8c28285c70782161c5905101979e2e5c612836d06c64fd45a5937f18553d567aa8c248d131a248808ade98ff317460c8c3317322f446148aeb0d121bb463f51218dda383a88ecb8f0b462e4a49bc8e111be317466788b5126e30449fe8c00a20f2e3c3978b8c95c32b8456f51018b62169c60850db8e1e1c440754691999e317452f8a6714d6297449b8690926724cc73c50d780b224fa866c3c125b530162d385b31809432e2d28adc95cb2b942d985ad180d2b9657285ab15b9426629786ab0a1e143481cc21b042a00e2667c6ef0dda3022666c5c52472) (ReplayFast.packedGroup 6 0x33643fd8d6a98432e842d98ac4983f0d942bd4c058ea61d545d84937980a1ac449b4c058d62301260ecf611ebe378c7ac8f5b049a3aaa60dc3e90a6124be78a892e983333a4797816104de03aa60bc16f182e16643a18fc4982f05bc2cd4c159c8a372c6ef8ef49253301449b45338a66174463e43a9875224a46274c1396360d9c5bf4937926e2bfa59ed4cf16012ad66098ab506ca2cf2609c36706c62b62342cbbf0aae2eaa17bc2f70d0930461a982fc981b419c17e8c0b87d20f5c6434b9b97362e7c2d78ba6973716ac2d48b9a9813321c17e4bcf979e16b42d98b9e96872d0c5d385ad157d30162d885af15e9179e0f385e698070bac17f4bd1a5da1eaa5e7cabd0b562b0a5e6cbcd173616cc55f4bcd8b6216bc55e429ba96a0a6c6354bcb8dfe4e9a5e4cb1b0b6631525e3c5a50b563212553caa705392e668928b97883e2e56074823297231c14a3e4b8f843224fa5c6c3f307be00e25c1c5c527b642ec295850f12892d3693c861c941328246718d6f088235ea5a5c5b30b4e2e725a4cb0f0b4a2bd25a3c5a718912d1637f915c968716c47ab416d9bae05b475d4b418a5a007455dc5bd0ae5194e3298aba9643381481b85a316e12bae1ee94b8814f029c25e4ae980aa06a24e9c62f13a60eb489243738b5a0dca573c6f10dde2d624dcc9b918a216bc6364ae58e024e4a571c56f08e11b06360876b19812b862e7861c8bcf179c30e4add9c623cf40c08f7088f74c2c23d465d82561a8440d8e6d0cb92b2ea2c84b8957714943a24aa79f7a0a7a4e1cdd50be1161e2c38a8893832a042a68a8a937f16bc57b49b98b5216ac61e49ad90861dda4d3ca970aae29fa4c5c6f3283125be6eb859c92db00dc01282229277174c8a549378b6630ea497d0a7190524a62d78c6a922b1abc341487385ce48223fdc5a515f51ee618b900689d7142c3a2437fa80e24021becc0f1cb90cce1be837f01d50cbe197833306fa13aa397c9b319d113b61d6911e814316e427685950142375a198c2ef06620d6a20bc4b7082e12f2390c74f0b4217448a5471f9df203aa2a2c401026a151238dc4e3058203aa38ac2ef06ee3b7c7ef46918ba6353a327c6f718dd186e2da86208b0f153453f45758b62168c58742098ece0afc16082088ab70e9c70c412782ce049a1b9c5d30e8e0dca1d4c5ab0b5230ea1b9d013116a1c7c38a916c8657174c2a883a8853752d42d88b1480db1afc01d829b0e9e0dcc1958431233a01b477644318df643ac2b9438586d626e21aecd9327c6539c412904e865700ec1b986fb21d60a6c1ae838508062e44672874f233a084449690f50d22188c21887050dc20cac3714431a8062892201c9290c9e2b7a1c2c03b06e61bec87591f311ba437c1ae8b910536171c87f86d510e61d3c1a085750ab6422c75983870726413c8508f2f19d23dcca2f92b308623ffc7778a65060e175c4c58e3a86e70d745c8829b00760dcc6728385122a2b921c2c35d17220dcc672859f007647cc14d8403070a161c285831b233a4d4c2974587980a432c5714385925e0e1460044039722474417488df1172100c5c987050a8e1b542b882ff07fe1ee410893e71fea015431b927a86e747cc46f835d05361e442c383730daa15cc7fc90c90c36270c5a4469195d20d9c5a643738b0e0d745c8829b00760dcc7fc872086e700ec1ae8b910b0e1b540be83410ab615d451c90c921160dcc382871d209e0e0c83985e927450dce3a78d1524b63a34a01810105560dcc264896f12da36722c3c03b06ba161c50983671449186e30d8a128b0f47441748b930ae20bfc3dc93e700aa02d493c895688071d3c68a925b059e1a421aec29b23e623943db803b0e5e100c534826925721bf4a0e8e550e0a1c3c3888fef1d9233f424182cf06b236541ae4403807609a414d86ed0b0e47cc47287b7126e507472a84030ff61c143cb8ec924b63a34167836b0b961c6c1ac835d1f7a015417a82f701a61a340ba493780760a6c8f9872f14d11fee13486ed283a100c3828ec924b60b3c1b5871b06ba0e7402a84088e5f23943db88df11721c1c6fa89ad1d91161e01d829b23e6237c2c387470dda22d4397859f0ff624569478873a35a1c823fdc6fd18c221ca397c59f19b5161e2c3872f2359161e01d829b0f1e161c390872f8b0e00ec14d91f30f1e237c45c87a907fe3ca22c3d1f311ca1edc46f829b00762454224803b053647cc46f88e50f6e1cbc72a85868e5f1fec167872e8ff73b2438389368e5f1e3c13487fb11520844496872e922b06942e081ed0f52245418882cf1d921c1c31085470b0e24de3c8878f182e1cbc780922a922b0dac4868fa68e5f305c3978c0a85371afc14d46bb99fa39222c3c6fd04d250749bd870f0e2233f49c080ea853747cc46f88290076245435d8b91169633942cf893715ce0a6c2d385ad184a161c615493785d20bfc940821105aa31ec1458255012a47d248ac03b05d247cc4e08791122a305435d8b4b06ce2b9c3dc8c2506ea307a48ac79123e62e5c01d891516960d9c573893b0b9624da49dc2e911ba437c8b1836b20e64d3c61249378c0a309479189571855245601d91f30d77245461882690d76507248ac8dd21be501474548738d1609a435dc70527923cba348c36b06211a2e174868b2266059449d434b86ca0db49fa85d102aa)) (q (ReplayFast.packedGroup 6 0xe5453386d50d9e1d8c6b587750f09299e10e8a668eeb0e541c4810d0ada1dd430988730f3623a48bc86f91b121b3c31b8f77019a1ba2533cd892841072e5338d530ae21b54369854b080e317410e82210cb2195ca1e8d7505f2072c3cb87a91afa09cc06a8f850162033422884c11b0329ac5128a651ca629726bec2211b9e508433f867b1c2217a4542937083970e7440f85db28420334388838101a6072c0588fc29aeb354c2a58571072e45ec6b14d53867e1e9c1cf4a67a5c2299c2b886d5043a19642ed9421019a1c142288a25280629aa533c33f0f4e299c8b387850e761cf439c8a03043a4422533c33f0f4e15b4533943d1405299e4a18547067e4b8435082110dfa087478e86cf07ea16d4a48867d194a299a226d0af215211346ba4d4b867e52ec13d4d2d904a4b0c1ce4d079a0e36ec69682431f29341e7e08d811f0529a66968fab086e3ea2126cd8b1aa635d46838cd11a9635f41268d9094cf299c52f8a5d1c4e298a51cca6914d6292ca238a3895bb2a1421c8add142533be24c8cee849b09e412650379a7e3fa421b8ff6a04f417476a83071fa53e4e19f911682bb3e4c228803502b9406e9a883faa0270d945a45007a2f245ec1cc4ff1a15e3fc46c94ff587ee0eb421c4ff188864322332c3f10cc93fbe3bc8fe586ce288a7e1ccc708a2284a7dec451129b1a044a644038806284c3bc8a4a83e3035407281f09f770d945114d6ba2d235aa7c9d135083e11420c1c54b14d628845468a8303062a6a0aec68102ba44a44a641eba87a0bf43a082e922f6344403b80251eb207ac71f4ef18ada184c1c64005807e00f40024a0981ee078221aca09086936de02c830084ef0ce48e8827697a31cfc39d8bd09a4333fc17f4cd38b7a195c78e44238a5e36dc39d873f0846107c89280e91aad00ae690802b19a5358602893cb0d55356e1ef83f30cb23dc2640cc810bba322a652cca51ab63bc46b04e7187b639c27bcca9b0a9e2a327b8c33914e2467413b4f6980a20c027b0c05127960bfc3a1852c80e301c4868904f0e3a43222bfc0e90afd3d7e29e90768aff035c89a857e968b1d041df418389f21d2c93687291196220c8a2874b03062a5454f8b4514f1382e2d885a31625356e705842b1ab53d6607491cc963f074c58f86d081c3038413d4f578e0e41dc7eb866d2121038e19f80e294070e7c501839a978f2f1c62585a118a13d562d585a50b662c327a8cbd50b9a2f6279fcaab0b662d4279ecf3d0b6616945574f3d9552169c5a94f399e7216cc2d28ad29e732f5c2d38acc9e672f6c2d98ad68aeb15d463285a715fd3ca62d385a515e53c561778aeb13b5392e3a985511c951936108864c8a9b1d4c2a64b4b96962af42d28ac09e132c942d48b2a9e072b0c2d38bb49d173fc45d44e8986da3a2a324c17106bd15362a68f331d11148645c88830c921cc42904f0189ea1bbc36c86071b7a1ca4a2a82ad0366465a77cc54d115d372e2818dca9deb258c69b4eef843a1c0c17f8eef0e8248da777c21d1bc20bfc53887411d1d1fee3c687fa9d1308747444c6b98d64ce42d18c829d133a246e84edfa7b61aac1f98a709d8b320c2d38b149d7716bc5aa4dd992c637641514eab8b562f4a17dc21d1bc2277417d83d907d6321a744c3c10bcd39d610a8a7090bf217c6f0821d0bce46fc9ed83f3190d199637f82ff1e0a0f7464346338c66251433242d79ede333410a90ac82c7378410e82d7237e1d04175881b02c539c61f782fc9433286c2a88a189caf08741f385e69c930fb48d34e45a0ce37dc1ef8d189c772f4c27a8be29c6345eca2f8f2e9c330c0466190669c0b084c5984c258b62309259ec0ff2329234659e8af08bcf245c46881630e820c5a1f7c74307dd0af62da85e684130af4104406d8ed601b2345d1d10d1536a63ac8f5098b71d5c62d48fb81de36a2017c02f11f538062a88fc29b2b03fc6ca41df81fe077a463c0f7118d1996319866498c7318c5c7cdf7171d30366fb8c0c970737dc5c1438b83960e2a6f7c5c52175378e364901a95d716e479f46338c662baa6efc7471f7537561908f788a1b14347384da38b42368a186c7590619372e2d48f02855316cc1544011839600426dac4e32985316e35a8c5a91f7008c47d4da581fa549a065c1b3019536768e48e749b371bf4a5849c193822a826cac4c71f25077e0d981de93d3373c4f4485f9bc2217a468cde111a109968e482649adf47247244d199a320c02062cd6f06ca03126b7cacf06c62aaa6b5d3fb02952a8e1b28aa298c737dc6314d4f949e15345284d2f8e763ce25bcc74316f134ae87090be9a2f14a48454cf1999a37ba671cdf719b7278c60582fe999f16842d68b0e96f339c41f74b6396f216a45b143ef87de321a310c5470c4214a2635d33918d533361f4893f2999332693894ac80e33a240384c7f962a0d9c5bc4c7d98fa2b5c1b38b3a98fb0d8c1b28ab298df4d9454b4c5d8432300a627c3e121312e3e4f18d2b04422e3a61ec563172530c65748c2f852a4aba3d5c125128a00dc1db87aa985b0f9c2964c2b829a32b40e1839a984f158c91c4b498a0e177468b4661844219825a3cb490b662d1a612c5af142928f6521855714791fee66c87fb0b66169c61b4c23984616a42d88b16984731b42d68b00967b168457949bf967a533c4df47fb8f22) (q (ReplayFast.packedGroup 6 0xfcc1ef8f710cb6100c21c80cd223e379a201c007067e02e42b985271e390eee19f8d5b0da900ee8ce803a872b084c327439187223e3c1c88007067e02e41ca86aa8723001c13b833f017242941c884030042009411086bf080e14b4298900d047a3fc41dd44078722001c19f80b904ee100c1108339043615cc2de84230a5e2f4420341f983f23382203c43500da2d3c619877d1869100e49f8b40872b2aec2964391800e09dc19f80b90daa0884669893f0ae614b2003cf69000d0b2e7ef837713660cb2119c4f909e629ca003c301017250f41198059000e01dc2178cc2800f02e4003823301c2016437e821d25160e5435f840324720bf411e8e3d077625c46508d92846702e416583910ae608ca165c0e1000f50f405c80070cb21b5436782cb0a46149c4744007817250f400380770afe1b5420386d313d21be411085e518120efc241848908e64a2c36a86d30bca15cc11e84510ac9195ea2f898f284115fe05c8233017250f400385230d9e18c403b8221181227a43d386f924d616f42bf840d077e11cca458d0b0a8e32942b2ca5d14ca29847a28a628a471e9c803863705961b0c940856512da15fc71f8a030d120e640868d88800f02e4a1e82750dfa087410d928b0daa1b3c3d3948b24d618dc72a876305964a0468590070a4630243a28179126619f41df86dd000e4a346a98105154d001e2f491ff000e329424890691fa635948078e131e4e3a1402180fb030a340a064c0c91a6d0e462de839080ef474403b458b951a177454a44a98bd21144388445380b20fe211ec23d1ff110be1ef8c088807170c1ed8c6118110eee7fc84910bd2433a1cac0e10ae50e4612b852e85971e9c828423da35a3de2119c2570a5907ae0368a6a827304e4335866d20ed04e67e586691fad02e605c80511ed24f2c229807f286e300c19f919d0456035408585710a9600ec36a86bf04663ebc09c823d209d04e67f48fe108563fda090c9c7039502e605c9437180604842b8854b027233e40c1c6bf06b904e6090854b0ae202e436a86d30df208ac2f28301233a04e41c782ff0e7a07ac7778daf15c904e609086d50da6179405c822b0df2152c2b8813924ca060c15182ff0e7a07ae440867f1a0d060e05c81210daa08ac93283af06021b4c2f286f9080e1a842a58571180650dc16788251d6612a417f873d0d3e1c3c36e848b054216342178cc7005104e605c81210daa1b4c2a585711bce19fc68381210ae202e436a86d30a96176c60186f91f0a09cc77783010d420b3c7598e7d027218642c58cc70052284a09cc0b902421b5418086f91d66167c2ed8e7d1bce0e4416785710da6152c6018f8504e63bbc33f85e50c821a8409c874f030629743778402830740dc5348029047e33b468f818919a104e653c86ef030500a65108a1509e600a2090c0b9027103267e584371f9d02e606491d105d2048405c943d250e38c42b8854b25024f141c781eb1a3a0b2c06693751bce1eac27342cb81920484a1e92870ae210e416541eb8d7e4dca05cc12101920ba4a1e9287059607ac06680b91a3a13b46f340b98a9615c410886bf072a3dcc74e81891c66015473983bb1d5e0c7405c42cb94d601b435e821d085d07ae0648121250e15c421c407380e61b8a090c12103d60cfc36985e50672087435082cb085d1796066867d1bcd10be5358a251426297c2f286f106ce16c436542cb83d60cfc2b881210cb21142162d1d50e5d07ae94080c88243032494386d4819304840ae81eb0ae203242a582c50432087431886f90cae09cc16381f10dc2250c48e42c582420574064854b03d60e3c19c85710d7e00ec6c9904f04863ffc68d945f1aae18dc16581f10dd2250c06683f5085d0326090815d03d615c42a582c50192086431886f90cf61dd468e86f90c62176ca1080cd29a213742428943223210e4388c491211119ee08693f0873f0b1c13941eb824205740f5833905f215c42a5839f0432087431886f90cae09cc3eb82c70dc203349e884391471195e68e86f90c62176c06694d10632250c2548eb3087212442f4904d218e1c8c867439f8a9615c410886bf00763dcc74e8395031238cc02a8e73073e0eec3738eaf0dfa02e21ddc7391d8e3fc21cfc0cd1ae610ba1caca1d1442283c50b87550ffd07ae090815d03d6152c16280c9043218c437c8d1d072a0e7c1cb87a91822207c2ed9421019a4994a6884dd06321b4456e4395824234741e086f90c6205742a592e10bb60334a688319128610e480c8a251426298452f86f106ce249a162c1eb024205742a58f9e849b072c88180730c7a44a20f5c12102ba15c20e5c6e30dca024c29d415d867e0382090c1cb072a07ac36a86d3080e086410e86590cae15c41dd82f90726152c3cd859f024209cc3eb87111f0a24cc066874d08a228945098a4b14d61bc43bc41218cb2088410c8dcf0bb6508416280cd0e1e19fc33d8675128a3844090929d2776250c257815d049a12449e043bb839607ac2b886d50cae087410c84070da60e542a583bb0dc61dd64368272877719fc6b142c58bb650841dd867483d7072c1ca833f0f4e0e640e281eb22ce1e1439d873d0e721d8c7ac83812212464416286570dc507ae3d381cb072a0cfc1cc81eb0cae3bc20f5c7a7072a0cfc1cc86cf0ada184c0f788e903d50e561c7810d25c2) (ReplayFast.packedGroup 6 0x346ca4146699f2e31ca332cba90e6a2afa32dca5719e6293230ec6550e8e1db446f861d0a0a22bc46b862517b918765f2861d17bd19565f08be91df22f5a31cc55114a118ce6b88a508c3b141c9a045239fb6148c5c545e58df208dc32b865e8b3728bc2a88a2a8aff3fbc50645798c2e2b52090c77f024115ce16a8d148ae31bc43778b5a8acb333c7624427884e181a279c1a709e64bf21dfc3bf0071154e37186e50c7a122a119cf5117ad00ee119803a8a9b15bc68b43bf9bae0efa1efc53b07be00e20e5c1cb012214ec2bc803884931cb4124454b954a16c4599452f8b02434c295c50518bd149e0d28fbf1169148e5db9413176114463a887550d0913ce02b840689e31ac44578a4c895312a456785b317a512a62d888af159912462d78be288a309540a889b6889b28842d68a9a888f1c1c4df44398b961c148204435a5b631ba218c6f10dda2e02217c34911b9101e20381a688471c1c5504407816a034c8b9440382d216ec28884890b350fee3a18b4487e718f41efc7fd03d50efe24483be87b70ed420c89cc8777382c63485a716050d2e37a86f315522cc45918b5506962d4a1d8caa1238e2a7a1c8c6fb221d0dee3a4874b14fd0d7606a80b084ef16b462342498e923e2211fc27300e508f6075841d08dd04ce0998e7b0d1907ae2418eae83d34edc2cb416182c2060a0d2c6f10dde1bb45ab418386f633a209bc36706c6284205fc3010436302205cc4830bb501a655b898915b5019e58e8c8b17fe307c5e240519da6416c1838fce808346fc10e8741290100c61b38097235d00be31886f91b6100ae4238ede800f00ac0038051119e01fc4b1919d004207a408581370fc60e72015c007005600bc19f80310b8e01042b681ed00d2427ca1e9281245a068a020cdf71ce2419a018c007005e0cfc01880690b8207b41808c3127cd00c6003802f005615b42e2833f1c8a23a470c402f8056001c017857303da06942e080690ae2419c0d48db726fa39c414c402f805610c4003802b0ae215cc9f387a903da171413b802f171e217c76f8221016a196c30e80d301ae342c2f9402f800e00ac2b885c50ae607b49f387a904ee0ce49be802f00ae47ec14c8d2d00ce48849aa402f8b8a278c852909915d22d3405a402b81c6001c01580b90b8e060c01783dd29923462017c007005602e40c1823f172608f4017805907f600c401a83b1008218e405f4041805600bc02c80070172060c11f83fb075a010421c81ea847f37dc7384183800e2e4c01782770672001c05c85c7008200ac11e823f03060f0c31982190726068c0b385e9150a0f7c867418380b2406c0c181ea847f171c95483932215060e02c85c707b614ac665873b0e7e07fc11f402f808202e45e580071bde152c0158041005e50dc0c140b9800e00ac0118b83008202e402c854b0cb64df47fa83ba8173001c0158023170650dc02092990a9602e49ba843919820d7205cc0070056008c5c194372532010417f873d19fe274c1d68b968047008c1fa8e3d23f637bc86b852a8083010401586d50cb20c02020c02b04ee1b5432c866500561b5432a800717064df43508041251e152c6c08a6b14be15345304041800e0ce436a8b830056450c0a586550a964df432c817d0466362c7748fab1d2e0104089812d0fca202479682491afe3db2015c02b1a3a50f400390251726112401580b913ba01dc68c83f30f2a0e44a708553019a12a21c8c391000e40945c980b9005627742248d808173001c8128b93089200ac0be83f30f2a0e4c782821d04420be409b840329c2033422880b888071b4c05a8d8101ae3ef21f9c00700560f0c015924d0722001c8128b93089200ac3cc8f05077708746c0439180561b4c2f28450817329ac52f8a650d222982015c6d5000e409405c87a9089200ac0f583391f3d02e605c89e5000d02e60038b93000e40942a586d50056246403686bd0672422a015c44d005611042218d928057362c22390c8804717142e383f4800f02e4003833f00463d8455d8d60805331f46724023800e0cfc19c80290056008c10c81ea868f0d9c672402b8172001c0148037067e008c10c820503fe1b5401591fb0b860d1c295873b047f449411f43478052008c10c802b23f6001c19f84308057001c19f80290046086435f86d5017200ac2988ff10b7a08f2015c0b9000e008c19f802904321b5419c85730b7a108c21a4023800e00a401b80231ee100a6003833f067200a40f580b9000e09dc1c880290056016449f83bb067e0ce41f6865b0806331491c823d068e17a424883df9b22093c123904d104a3ff21a3d0c90077297427a8a64805702e40038277067e0ce448b8b8d007500a605c800707220eec13b83df0052016449f802b0a56170c1a38438805700a41c8805907be370c20140298172001c1c883bb005200ac11fd375087100ae05c800707220eec19c802b004a0bfc39e8741173233fa015c0b9000e09dc48b839107760ce401c83ad1a4100a605c800706720e441dd833f07be1afc13b85470ae6149c20187a905fe46745bc83f3004a015c203823709e20b3c1c7802b005208fc6f482bd02f1101e3a0873d19fe44945ca8ea887e709dc17f8b79233a0ce448b8f8f067e34c44b8895f19fe08dc27882cf071e0a640158029047f372411f8c1487bf02e400383910776)))) (q (q (ReplayFast.packedGroup 6 0x19c37e87610ed6096c48c8f1d26fe46741e491f30e9e05e216ed1f311be22743a78bdf2716434c32a4179a86e209416e859f218a001c12d876b05fe0b8439e874102f21b842f6869f0d9a3e443b586cd0a8e22bc361861c92331d849bf86fd218a001ca1b8027053a517c236c2ff13d61cf43a082ed0dc217b4051869f0d9a11b2486d30b2101220637e82691eba535486d8072904f1af4a1b825b14ea209c003890d19c62202486c25b104e019c44089a723e6239c45988e50f6e1bbc54b890d125e36f2486c6fd1fb21b646de82cf0e0a172c013876124ea02a40e54881a33a47cc46e90df04b61bbc4409439158a2c547a58b089103096c52b482780ce209c9bf825b174247cc46f883700ce2bd48ce8bdb06ca3514a2394790e0a3e1c62a482780ce4dfc12d86ef233a295ca1c8a1c84930924365449f8b5e0f2c9ce88ae80cf50dc35e8007093e01dc66d80668cb71dac2cd91f311ce22cc51585198ba636f224fc0770a32196c413888114da47cc46f88b9104e11d437a8213105224343c8849f05aa0a2a486d1f311be209c37a88e50f6e185c314919d17c522068f988df117211d41e58067110216a4539488182fa47cc46f8617233a2f643488bd4904f28a43b594e30e9e22bc513465b8a32262412d89a70752196c0d28ce506c646745ed465b8a32096c37b8ce506c6394c8ce8bf68c530b547ec4519926e47cc472881911be20a445c874f000e10a448c899f137e084c23a90f50c4e1464493817d0c521e445c982d504a60a2c32d854719e9196e24b80fb137918a64cf91f311be22e423a89270426185c527899f123229b48f988df10521d3c16a8e9b0932255c44085cb04aa4cbc7d3451984b6267c4df874f23e6237c48c821321ea18a445c84750bea0f2c49389b70a32209c8f988df0cb628ec4868e6a904f14643c8834123e6239440c88df10520b54a01931d18f6094c385870d04c223dc43f8826936f47cc46f825b0c2e26da4dfc25b14fe096c4df85af14e926fe03b91f311be2464033825b19ca0d8c4dbcb930a8e467432d499f931228a4513874f26f222ba4c4c25b146125c61e5865092bf09c43ff4937800e158c8564933965a511c59d492780ee019a48cc25b0349023e04780930b3123e61b68fa680cf1dac8ce80668d6749e435947fb81ea3eda3c9c70528290cde1188336865b4ab47ef930b1dba0cb23bbc1d1133d1cae2d5926c8dbf0e1c6aa46a586da4fd21f5c8e50f6e237c43883ea8cdb1bc43778b228b4b1b14964457ba8f23ce22b5caf115de4354579454b890a205c2dc831d139a138c07388f88a5b366c02b86de8a43121440b95170eed12a6230856a87d7128436c834b88e60d2a0b1c163000d0d2e3828de684b70bac2f382eb1bc2096a185c30b19f109ae13586ba86171b1400342eb845650dc03b825b800e0fac0c6c3d914e1055e2b78d0680cf096c29082eb05fe296c3a0874300d2377c62b81570f2620f49b7806714920db4a3c91e3239623f412a81510b961c140c642eb8a42096c17f82eb0e86001c6788c5700d20c2c3a48a9e8617411c46c8a5b00ce0d24524425b8a420d2c25481a50a5a1ae48f988e50f6e237c41488b9034a0c2c12d94491a9e084c23a82d506c6146c394828b093229b212dd1f311ba20bc46f8837034a001c3a7854b179a096c3fd454ba0fe03146e984f106ca0d8c4ea44a9834a14b425489bf179a24b4a2382130a9512a63a7857b018a12a4369457b9a1a1b2c35289c08a5b31f4494858720fd148ea238b2286970bfc29080070e860bac6788c0b0e9e1aac29687970b3e151c1a585230da631f448c87710cda237a291c59f0d96343435c8c6e86971bac685834b18de1d3c1a5877114ae24bc46f8eb11cd6227429194428a430bfc17682eb000e206c115430b861615ea254cab5061224b4a2383cb1c090c2e003874f0a422f34494893728de237c46e88b9106e437c417825b2892353c23a82e306da14641868a7a84b718dc7df859f0f2212a4171836d1a8a51e48f18e6b06161c1412a81510b96089412d90e70d2e116c8a3457b8ff61d3c290c1a51c6e031463e86b1265a4c4c46f8521079629ba033c5a500ce2c745898ac916162be43a4836d1e55019e03387490af62ecc5a48bba8af715ec54a406780ce2f146458c810e560db40aa8f80923b17b434c49199fca2842408d4211bce09cc07489908ca71bc43778b30880f091c7e041a78b8a0bfc329877f0ffa069c02a840681071d4c041459b8b3628d2157c811055d233e23f80ea91031bc4436c2d5050d211e3788572903f2ac45578e0115591ffe174835f29aa3c6a3fec8ed25350c8e2dd816706450f5e6fb909907d20f5c73a80388fc716ac2d48b508eeb02d498287748f57015461747958cb6293a3c2cc6d115e31423bccba7115e2e7a3bac05513c51d4661e80068e9b1bc43778b508e232ccc5e98e5317c5194e6318e4517062e3c17c86528a23383c28886ca8d87498446f88dd0cca20bc3618aff16021bb43888e588d871cd463886c318c91cbe3b98e0f11be0d943328abd19e62b12361c22d0d851c461168d9906863c42369cab906c62a8a361c1551e211afe1168bf28b4b1afc58985a515f11afe2d985a718991a263628f128c7318e452a468597d60d94583467f8796221a336c7550ef2185c5064237846e) (q (ReplayFast.packedGroup 6 0x1e3c3c88641044e01b43a4874f23e643d446f88dd11ce22e444e90df116619442bc83c10afe0bcc85283cd287618e42f342f38e9219040368227049247cc46f84f7004e08443c7874f21ea237486f85790f222854a1d8bd305e613c22bfc7910f1e2bcca1d8bd88493190401384f70422089c03686ed04920fa47df874f23e643d446e92db21be0f042bc90a504ee0f3227bc6b90c82089c2bf84f71429149e2938b3106ce2b322bfc027042219040d2806d044e092453985ad1429149e1b183651551089e35c852700da15fc01382110de647cc46f88b90ca20f0447388b311ba437c44e874f044e15e42cd85b328723394852863914aa179e3198a528b3747cc47388b31432429450d84f51b7a1c842e98b048aff1bcc013821123e6237c45c86510796237486f874f044e149c2bc8a172872293a2bcc6fd05d23d4c13483848a4f1bcc03691f311ca1edc2938f5519ca15e4174857f0b360d9c32d459b8c52179a2bfc57b06ce28ba2bdcb0d06ea2c1a2bcc6f31eaa33948f988e50f6e1d3c3b585790c52166c2bf45798de63d5467291f311be15e4a1c8367167115e67aa85790bcd149e01382110de647cc46f88b90ca20f0403683cb214a47cc46f87470d56149a0accb17158e2c443528ad880db1ae4036802704221bb40ac874f21ea47cc31188df0f521d1c37e879b218a167c0ab83cd287629321e6d1f311ba437c55e8af1159a0db48b185dd15dd05660138159000e08440d291f311be22e432883c11edd05660368007085217d40ac83cd09ef0d9c51343cd804e08440d291f311be22e432888e510321d3c57689d5079a211c16a870b1d36094c47b80fb10f61f0c03a4159804e08440d28159049101b635c802704221bcc27b87550ede237c45c86510782001c214806d004e084437984f70eaa1dbc46f88b90ca215ec12483cb044e188c35586fd218a1b0c0abc2e904d244cc0ab94d5006a05d2361ca1706ca293a355ca1706ce28a22bdc3c10eaa001c21487a90b3e125c3cd86fd00da335429644f7800e1bcc01382110d56092436183c904361bf437982110e9e47cc11388df11ba22e486f8651079615ec134838509ed1b0e003842904221d3c96d83c1079601b45928367157d1aae0138211179a2d2c2b191a70d4f1d3c866406d9ede01b2346c6ef19c91a0e23982550dcd19965d89327177919563a98ef88c3b1c1437045e7956213d440f446d8e0e11b22bdc7910cca2e122b5cac306ca2e221cac2d5072905666128159142d14b679f85af0b622aa227bc21d209511b63538c98880b3d54468402f9b9e00ba06cc02101b10b8637c82e087d3168479443c5843a179a15ec7a9057907ae31e81ea86e7378c81a43698eb20dca1a7c7a915c104a6377812882db1d646c2413b8dda04ea050c0cf0141036606c816c862737dc189408f811e1a32187c8d303c50bc60da900a85c303a469142b58eb2367a150c5cb07890a7617882b4849b0b5432742338aa236f20bcc2691b3614b40108025214a055c3a08f8b2265055e18e8b190915009e41386b9004d019e7e285f0804f209c8f988e50f6e0934382865500ce1bf441381571d6a001c671817d049a1c1492d836b1d1a172c0bc91f311ca1edca1b874f04ea009c70d829d24e602a4a2f8267061e1bb4392861d21b607941ce87970d1a30e436582331a8a28f43d685fb0ef108ce1b487ad101a077a0abc24d0e0a05e403391f311ca1edca1b8655233a1c1474685cb24b61bf48f988df11ba009c14e89eb0dba1bb40ab8e63046635145e78ce50e6a0d0c561889b158108ce8f988e50f6e1c1436e8e8d0b96398c3928a5509ea08ca126c17900ce1bf4003876b0ec20b841a782db07d20a84a48808d01520c3c12643e98ec250dc3b5825b000e0d3c41282cf233a338c37e91f311be0a3c37683e9080a11b431b8e790bda1a7c39e82fe88db47cc47287b71d921c1c46e90df0e9e1a0c3c28fd918961a945d144058ed614a43ca43e98b76173c0d4434f99c61d8437e80271c3649cc054830f0a7600e437083af076a15bc235430f806a29c2170c0670dfa0b846f286e285c3096c033817908da1d84a1b82cf233a1bf48f988df106e001c12a86ed061e245c1f4857b0e9e3a6c8f988e50f6e237c44e88b9069e1cd41708e79143211cc361856b09323f642028b0d202e1cc42c042e1a3e623943db8ec90e0e0b847ec8b16869f33948f988e7116623943db88df113a0d3c73c863914aa11cc7ec86aa869f47cc47287b71d921c1c1708fd917f10c3e8f988df106e1bb446e882f11ca1edc3a7876b1f7e3b2474d870d0e161b6c39a94e90e5e0db41718e6b0f760d3c18781bd010e045c27b87db2346056c2bb85d1202d13de27b84fd15e51b6e3a78e9b0ed638ec29484f088db019c3b081790dfa001ca1b825b0ed6009c14e89eb28be055c48b83e908d915ee3c8857b179d1b0e8f988e71166237c44e887119ca1b0c39a856b1c3e286a361ca551c3e1aae52986330ad50fa62db81cb07d21aaa0abd45f0ed614a40ab461d84b61dac486417980ce47cc47287b702f21c1492d836b0c3a19561678ec88c3b4dfc37e87a9000e009c70d829d073a27ac36e86db03ce07bc9198daf1b6211aa0bcc0670dfa3c742cf937f233a47cc46f8179149a1cd450a42e1a3e6237c3a78d150e0e2f7439a8af682f3) (ReplayFast.packedGroup 6 0x1c1467b412181ba01b43b988df110605f40908313893e29cc3488a6e82431dac320806d01ba009c2b78211034a1dcc46f88b90ca20f047d0872d12da1dfc003812102c20c4c174876b0ee6239440c82d504a601bc238846b0d9a107489685f10c0a1452189cb51079a0dd45ae85ab1275048606e80270422190403681a50ee6237c45c865111ba437c4148fa10c4e1cb4003842902fa1c4409083630c2e4c7416a828b092e4052090c3cd164a3d2c5ae40dd8ed601b406e87ef000e0c3c29487ef000e0484187c5c71bee313a090c7030b8e001c2b781211b4e1e6c95485cf072622a4a2f8d6282431c0c2e3908b07661e6a06ec9430c8201b42e3800723e6237c414889d0df634ec1878c0d07c20a1467190e50726185410883132686140439f8121138e1c14373847301ba1bd41c240dd9d1a496c06e928306da2ce2187c469061e47cc46f882911720cac31b86f500da171c23a821307820e1637d82d50c86500a195c30f0ed61904366876b23e6239440c88df1172001c16a84750426094c1e0806f15c50c3e37d91f311ba437c47288ab11be22e403b806d0b8e001c1958161061e18dc2f380a51b7212f426093d509060f0469880d91a0a09c41c2430f88da0c3c5bd86ed0c790c3e003806d1e4613dc187856a88db2c942368b64865747cc46e90df00da05f4326865b06562cac3488b2686570db4735832b0afe4a0c9ae465b96721a4459a464d96c22c945998e6b06da17441958b5e8c871304382809526461b8a31ed34d125918e634f845b0d2d18ce37d847f29c1106e8bf914887b7106c1ed4555927e155220ec6d50d9a107423545e7a1b615ea2efc485206515ee37d92c50dc209bc467456b8b8e121440b8ddb182e229a1f7d37b19f90f9647388b311ca1edc46f88711c1a3c021e6cb61115e2d5206cc0d91aa90dd627a8b5086e343cc4ac432ba2ee10e43de4285906605662b1864c81bb2cac4628b2881b309c46b7406d8d7201b2053c6370df616e40f180ad090a2bac009831904ce00e406c80a721b503162b1821e80db47cc46f88b9050a1e3c2bd8371050a05641b2806d0f1e250c00380c506561bec8f988dd21be237c44e80dd032e07ac1ba85a70a0e29421bac6fb032e07ac1b28a5281bb0dc4142815906ca01b43c78943000e031419591f311ba437c47288ab01ba07ac1ba947d0e0e29621bacb8708da2fca1b8c2850f1e47cc46f88b90af60a140ac836500da1e3c4a18007018a0cac21487910df647cc47288ab11be22742468375032e07ac5f7856b136226bc1b887051cf211cc87c868486e347cc47287b724b63a34392913706e206fc2ef810122090dd64a180dd03d615ac2368bf883d70ba41794159850a1e3c8f988df117215ec1ba806d050a1e3c4a18007018a0cac37d91f311ba437c47288ab11be22740ac83cd032e07aa1e6c74f28fa17442d387050f46141c73c941d08e616141a18ad083d747cc46e90df158207ac5698f4b160905661e6947d0e0a3d743838158879b2b042368b1086eb01b4142878f1286001c062832b23e623944558ac312c211b458b863703d62b541b690171f4d0cae8f988df117216e498781e315d602b4643832b0c460fba195c319079a099c6eb40ad815a0f944a340c5800e01b44a182850f221bec8f988dd21be237c44e8077065603141b3836506ea179c31b8a2d0b4e141c51545e780da47cc14287910656250c0038077018a0d9c1b2837511ba437c47288ab09ee51f43838a3289ef2ca42368b7486eb250c5b88b3905d20dd45b540c588521e3c03686fb23e6237486f88df113a22e427b80c50c6e179c2d387310a0e192c1098aac8bcf18dc8f988e50f6e237c41488b90e9e1234557940308ea0b5410987050e5243d496284fd0c4e09541438b050d2226f2062c78f11ba437c46f889d1172238403685e7018a15ee311874107df47f432540c5a8fa1c141de86fb0ed6169c062850107de4e3227bc79123e62ac41b18ad505d215ea195c077000e01b44a1828523e6237c45c84850b7218cc1b383650c7218f440b870506562cd460b84f68c7301b42dc848523e623944558b2b167211b460b8b7b0c6e13da319c943090a47cc46f88b90c6618f440b87050656500c5564633956218cca01870500250316a3e87050b4e1b842828473018a0ba481d46339562351c58b45e7955e351c58841eb84d207ac37d82f31eba273c38280ad1f6644da2d3d47d0f26231227bc5b90df618e2179c2691ea62c6495c8cfc850b01b437d91f311ca22ac46f882909ee001c321859f0bce40641f08e2b0c6611b414294b306da0bcc7d386370a650a1680c859f21321e3432085a70ffe084c16a82848c673c0c2d686328bcf167c03686fb23e623944558485261e19345a1846d184618dc009831905e61c14a5b8e8d182e09c42e585e68c9b121437d850b07c2398ca2981cd1385078e1348f431006078a31ec6230e82454c17f83c10c9918e62908319079a205c1388dd71b72436a187c73f0c7a18fc8a9830f07ca36722d3c6390b42169c558463996e216b455746338b422b022f3c0a121b5166e7d88dcd02fe492a2bfcb71166e3d2c5b444f7928601b2278c50b079b205c84d870527290bce8f988df106e3514a3c82498e0a0954962406d8d7201b2113c15706be12240b8803880db13dc01382110492))) (q (ReplayFast.packedGroup 6 0xc5493586bd05210c561088c390242085c3c68791062a31ac1f4829123e61d3c46f88290ae60cd619a8c7a87d31e9c1e143158b3e08c49358290846350f406e4121842e0fa421c82311dde0c5423d829118d60ce427282110e9e4b6c1e0812088f7085c1f4845104610c561f48231042e0c54228c48504950c561f482311dde10e414880dd18d508c621c83e9042e2c8418a81a7046250f478480dd16c611d4382825e87bf0f7c10087d888930cfc13f800688730fa41f8c18b042d0fa61f4859f11d230fca1e80dd02c60ea21eed1f3187d0e3e63985a9191d0e165f385a917f50cae35e8fa6862b2d9c2d48b7c8613059c289945285470a8c2488bd8854716a4755429ba94229f2132c6fd054640c4054832a84632ccc2d48b38842f085c118829b00da0c542cf94451f7d097e3ad879106da1e84480883728f211448f142319f7e1bfc2cf823124d60c52118cfbf203211ec2cf821716860c241b694b7046240649878e5d0b963e7412f8025128a096a12fc2650b3e40647df821716860c241b694b70dfe08c472e85cb1f3a1e6c9878e6d0cc62514240825e84cb40647df821716860c241b694b706d61d6c1ee83f104ca1b5c1c7408f9f3a454c318831904e20fc40474309842e2d0c3ad8fbf203208c48b184390f4108c610b8b430daa240a10bc21704621dd414d42319f7e085c611878d0e5e0c5480c91ef0611085e39783150d7a3efc80c878d042e0a6ca1b82110e9e4b6c87a83c10c460e1210bc7670e5e0c5435e8fbf2032167c37f94c91dca18bc39a82cf05aa0e3c7478f151c22145410b823121b212a42248dd91a0d1dd67df90190c62148239acfbf20321e3489b8705090a39e2397c7650e5e0a6c39a86c7000d1cd67df859f0e6a24841c747358efa308a397c59f1f7e1bfc93545b78b8a4262039c6fd1ea609a43a08072876716846bc41278b6e001c1eb83b305da049a1cac74907291cb607b92048e4b423c7af8ed68e2b174c7908d768a67164ca264431940226621bbc5770bd10cc6218924e85df3afc62c42cba55a09c417783310a660b2a198c76706ee0ce4198432d86ee0ce41964711a47a3ae2165c33905950c7ea108de70bda0c7a380c79128ad1b863789320817318c474782690172273c17946db8dea4cf236bc6bd108d1b56470946e886f10dc00243378e861cec19b4005800a01d2361cd591f8e091c82f46b99b7e0c1c6f946ab93962cba353c36d14b51a7e032808b099a46e234bc7a70f010f461b086a307a11a162b480068a1f07544cb44f38b8a48e49b390250a1e13ca0b5c16b030518ce6af8d650afa343a2efc5511ef9152e5d685a91781029605281a68a4316e437d854b0a4112e637883670972092612490f08a8344cc3a0831c814b16ec24285df1bb6305c39f80a485c3176c17092de89730d9c236422b87c608ac3188ee50dfe27342ed80d70c6612e402a886486ff140c3ab85a90ba615246bb837f23da24044818907110622344598deb0a82180402688db081e400232dc74b1fcd19361f38b8e8c87379431ec6ff1d41169e46f88dd113a437c2d346398cfa4b8a31ac4c5091e23da313c7eb10ae14f42698fa3121d187e0218075293203dc7a7414b8296053401080d3222115fe0698de889ab135c26a907487b73f2c2698fd2877f0f6c1df4533a6164ee41ac45158e0218d410b86628a03258c25c44f79c9644342a88717205d13062dc8920897b1d5c547449f8df24df224bc757252511ee38284758c62205a235c6f10d5a1c1c235446d8de211ae92a932088d3174c21ac5ff25223afa20ec707229d07fe0ff847a88371d244c5432d865a1d9c38a438f871e2d842d88ab0826704cc01c40ab8df612140558e5a876726cc3bb83b287ff1d2437683fe86ff0dfc6bb44058ba62cfa1ffc75d0e0e174c92743e98fc63aec5b043b38b6e0eca1e6d09b102e0c64a298843039a10f213bcf5504ed0ece28581e8826f04dc7dd8a0c871f16a44eb4277880a0fa413b4385928e39cc18c4375a1b64b12195c26702d10c4e29d881685bb171c0558e98814b1bec88d86e11d5e029421e420588060fca0d3c5df0e7e15aa090c6fb0b8e38ac30f8483017d037635c806d02424dfc06e80270242086c10a821100da069c6fb85c50d4e00720d3c76b0a521bb409086fd0ed60374013856f0ee6237486f88df110622e410d82150422001c036817d0c823e8432887310af20f041028313034d08163b585bb261e375c0b485cb10863a3488884710e0a11ac36681cb05da44b20d3c76b0ee6237486f88df113a190461c85e9181e0df48678fa70e0a1b3473c84730b020b741b68ba482d316ec93a808e82431dac06e802700da190409081a700ee25b42e081ed15d2321c4e3835f02d2058411182050ea21dfc28a8957224651342f987690e1e1ba20d3c5c103da2ba43d493e7016a1eac20d41218c8201b406e8027042204842a38469204a1d3c1e084348243037432081a5004e08440368077000e3e843b9862311be239c45c88b30ca20f040908c0d204a0ffc17c90a5034e38c41ba85c50c821dac01385e9000e303417c81a70ffa0694108892d06560e4c4c1838f03360ee436b86390d9a2f1c2998ce520a60a0c71a4375804e01b48528077144e0cac0ea8607145d0cae2e2864112da2ba40d489c701b21dd41b580d70f66) (q (ReplayFast.packedGroup 6 0x126404a809f062a03b427382071f9a131427f82a78bea210a151cf4904fb21e43e58216840f163c80483912271057e04f8fcf01ae031c0a4c7231fa9031e22d894d1aa1027e7e780d71fa6027c2fd85f71e923f44084810d1a6e3ee40638fcb1d26116c31c840d1a5e44b2063c0d301aa035c7e78fd30bf63d244a78df3021234dc0868fb90bee3f440638fcd0292123424c8fc9075e3a4c4f0865908c2114a0a4c0c71f9a034c06a80d71f9e17ec7a4894f1be604347dc814904f20a8a0a4c0d301aa035c7e785fb1e92253c6f981091a6e00f402f810d1f7217dc7e884c9062a03b446087cd23663a4c4f082d321ba175473f84151f92199c32c84610d9d031e7e785fb1e9204347dc80d301aa035c4a78df3021234dc2648315074e124c16a8ded0f9a1f248d9884b2856173423b409f9f9e3f4c18a809f1f96031c6f9827d1e9204240868d371f7200f40a48fcd040e0b443fd4149821234dc0868fb902be3f3c264831501da052427f88790f960bac4604149821a3ee40848d37010a01947e784c901da035c069848d09321b747e48fb513220a9c18991c32452488c4c381b91d6e3c2c08e8148862709e415383af04ba4adc0f98f7b1da2144c6a48e9284fb057c04280651f9e132418a80ed036609f406591b9244621dc14d91c309fe34dc24684930932042c7e68fc91f72014c3918fd508ca0c4a13ec15f1f9e132418a827d1a6e042c7dc82ab054e3f1c7da83e910f621e48d988690dba3f341d38493285623bc23b853d1e1615dc75b835502f50fa618a8fcf01da13fc24983df8dba3f3213ec1b302be1c147e784c9062a03b406b8cab007a0a6c3e6887b114a13fc24684930936127424c8fcd1f92264436e85771f6a0ac42f1875911fa09f40c7809885370c543e18e6882bf3f5c0af8fb902160434032870d1e9202147e7831501961efc14d415f8e3a3f3a063c09f1f963f4c7e781071f72057c063871d1fad031e7e681031a6e3f3c7e983dd018e3f221eec63510f20e3e4348e80818f3f340828f490366041c7dc81031a6e3f3c1c78fb5054e031c3da438f80ae041c08189e10526271c32c902a82bf04147a481b3020e3ee40328fcf099203b40af87c31ff60a8e38e82a287171b747eb415f820a3d240d981071f7201947e784c901da1c747eb86dd1f6a3fec1c591b302bd0e2e0828f49020634dc18a80090b21057e7e781071f721c747eb81031a6e230c063c6672a2d027e7e983dd02be3f3404f8df3020e031a04fcfd307ba057c7e6809f1a6e042c063c38b1f71027e0af8fcd018e0c54076838b1f7204347a48e6f0312027c734438b855a0a9c151c2a31fad057e7e784c9071e21e443487cb02be3ee4083810d1be63d24249821682bf3f3c15582ad054e3f1c7eb8fb507be37cc1c58fc902be3a4c1f48d36871725e46f885770afa05f41c58f0a87d3035c1d68459083d0f7e167810320563f5c7e7815f1d023f221c7c3151f9e03b427f8493091e37cc7e481071f720ab41c743dd801a37cc0838fb91f9e1c743918fd71faa19f4a8b400d9f9e3f4c264831501da035c042800d1d6e01840de88670fbe21dc42484ff091a12642498fc91f9a17b42bb85e30a6e0e167548fd0801b3f3c7e984c901da035c06a80cf001a3d24084954b1a6e3ee402f838507530ff44d98f0a871f1c8c7eb815f1fa90e1618a8fcf01da21dc27f871d1d2612647eb815f1f91081e69b803d00be3ee40428fcf09920c5407680d509261fec27f827504f221dc4f08fb507fa081c96f8f0b06aa3f1a006c0851f9e3f4c26481d5070a212c065800d071e3f342498478871f017c69b80cd28b2117422f86191faa1e1c35e89fe870b0c547e780ed0f7e21dc27f849909263f247e680cd08b2393469b43159f9e035c21483151fa210fc2198fc91ca23f2a18acfcf01ae0c541c28fd508820e3a1c2c315085218e418a80d71fae0e141c7cea91f910e167e784431a6e042c194c71d1f710c562148fcf01923f2c21593cb1f910c4e1d786dd07f23ed432c92b71ef508be029831309263f341d7822f1cdd0c4e023913d1ef508be11786b70cb23dea184c445089e10ec7e48fd502be3f2a175c27905471b747da429b9cd234da148cf0b030206b40ed425f9e1609664d98eb6845f0fe424682178ef639ba102c65f25b903e640280f90bfa0782090c4850df61e441b6825f0e0a410437285cb04aa458c9089478815702ac10281210f22085c06e8b9b07521d5436b946f04b61c1446f821110520ca463d42178156048416a82050d7a1dac10b817d0f1a1e4418182cb07ba009c15188df11ca084441488190f6e31ec129828b04a21b8439482b304b203ec01e870101361f348eb8707045d09fe24282e08157085c1488121040a167ca01930f0e0a0c240558312840b09fc10283390a96167c148930f187e0bac10b86fb090a0c24055853b0c3a097a102c59f052209fc9878c3f000e0bac1a0812104ea085c1028aa11dca0c043bf80ab07bd08162cf930f187e048413a82170efa0e3c1028d1884ff0bac2cf926b07e21be419f800704fe26e4090878b07520cec3128d47173622dc171875f0f62528414d85af0a06310a175c291042e0bac0c5928705450bae10b8c3f034e0e12148c12104ea167c18a943707d249ac14880dd05d631aa1f4c6fb18710c5661c86fb0b3e) (ReplayFast.packedGroup 6 0x3e4471409f80223f4c03e81b9037a06fc7858eb71f8e0c849594059823e37f2006c0471be63f3c0088fd3099201f418a80ed01a617ec0d9800d1f8e016475b806f1f92027c2f188a52356393c737409f80223f4c06b853d0a6e0e147e5406f89324d246f8400d80223f4c7e780471be6077c0088fd303663f3c2fd808509920c540768805101e21fc27f879d09263f5c7e686dd0562003443380651f95011e7e780111fa6132403e80ed01a6040c08381051a6e3ee47a4805f008e01647e382ab03be0ea44024059823e4bd2023cfcf00223f4c0828f490bf6041c7dc81031a6e0c5407680d71d6e266c40488050f86189c30f80c71f961c747e48c970cfa3f5a008c07d062a011c7a4809f00223f240378d370086503c0238f4900b23c2c067c17f1cdd01660088fc9062a011c0378d370c3e1efc425805900fa3f3c069812302ea360c08b406f80b2011c7a4807d01a6040c6f9806f00223f247e781031be6016403e80471e92027c6f887c90fea033c6ea835324f23adc84e8f0a819f042c023839680b3011c7e7805902163ee438e8fd708620e5a02cc17d00223f2403e80471e92027c18a83a31a6d004603e80471e92027c7e780ed002234dc08581031f7237cc04280591fa2371c7e58065098e033c06f8e6f0342011407c80990f920a8c4338fc7055a26647eb40df808e3d240088d37020637cc02c8fd1019e118c6e3810b1f7201f43a0873d062a3f3c076839706a63c2c897822f1faa1a6c63b40cf80fa034c0be806f830237a47854059802234dc0818df3008e3d240a180111a6e01bc7e780471e9201f404f9043100e1f2c2fe80111a6e040c6f9810b1f7203b46ff809b00b2124c1d78fcc813f06c40d78fc71baa3ada037c1031be601147374011808e3d247e780d700de033c75b81af00223f442fe80df1f960eb420f8457018e1f144058e21013e050e0c48e6e81bf14e446340a39e823c2a008c0471e92033c75b81af00de017c03e8fcf01da371c7e584c701be041c7dc815f0f863fec7da820d0022022c0438fcd1e16048c051401180fa01bc0238f491b8e3f2c06f81071f72017c0678eb7035e3f3c26380ed02be1f0c7fd8fb5041a1d0c0a78fc702863f5c6da81230021057e18a80ed05d5053e03780471e92371c7e580df020e3ee47e784c7019e3adc0d7805f1b4a20141538a08819f01f4069811f05ce053a023c15f1f92033c06b80d513563ee4069894f1be6042469b83151f9e011c24684931f9a0ebc2998f0b00b20644471405980fa03540678275050209e47bd8fb5040601644e78272808f0c5473487c10f9601f406a921b008e09d413c8f7b1f6a080c174827282bf035c06a80d3129e37cc0848d371f9e057c7858e0703230614737415f81a6035406b894f1be63f3c24c80cf13563ee40848d37062a03e490d41178aee045a07cc07d0e821cf43a180d504ea09e407c411792f23f3207cc20f1f69031e69b83151cd2027e1038df280fb3f3c0af8fcb098e045c6f980c71fa201f469b81051e92041c7dc809f062a07d42c8800301f206447e340f980be06c46d280f883eb3f3c08b8df3018e3f440828f490bfa027c07687c5101606440fa8fc68323035c93c86d10b6a282a0afc15f1f9201f408b8df3020e035c1d6841f08ae40aa0afc0c71fa201f469b81171be604147a48fcf0bfa041c7dc809f062a0f040af861f0f8e21fc38e86351fae3f341da80cd0fa219f4238411784fa3f240c880cf01ae027c06a81171e9226ac7dc807d1a6e0c547e78e6924361efc13c884b1f6a1c747eb86dd1d023f3213ec191019e035c04f80d5022e3d244d58fb900fa34dc18a921b04ea0a0413c8f7b1f6a01644e386591d25085e2628fcc8323123404f8fcf09263f3424c8fc9075e51dc80480cf01ae035408b8f4913563ee403e8d371d2635244f0411780fa34dc01e80c71fa2027c18a8fcf0bfa16443e087c50f96202c6758f0b022e3f2410b848d09260a4208bc07d1a6e00f418a85910f821f2c7e78499042d01f67e781171f96042c7dc871d0e463f5c03e8fd4822f040c6f981091e92031c7e8809f1f9e03b40c88fc904fa12342498fcd075e51dc29985771e1606040d682d302b6044408b92271d6d0b4e2fe87f5233109f67e781091e92040c6f980c71fa209f46ca419182123d240818df31f9e12646ca887b10a2509473740c7813e031c7e582d31be606441aa8fc91f9e1264189435593520642189c1091e923f3c263831501da210c2fa827d09fd064616980c71f96027c06b80df1c3a3d2206fcdf31a6e3f3c2638547062a03b414d87cd101221ec06f8fc9032213fc675848d09263c2c148ccd71f9906467e780ed0bea44e410b84931f9a164c14840df9cd21f0442787bf10ae00f424c8e0711fe39fc3bd80df031e064437880d085a70c5407681031a6e0b4c175c075007e39ba169c7bf10ae027c0638103020a057c7e481071f7234dc7e78fcb0e3a1c8c7eb8fd508c20a8c7e38e7b0cce19d4922852524ca3f32151c36b072d057e0828f49020e3ee40818d371f9e3f2c2638065062a03b40218dc500ea199c3df87c310961c747eb8e7b1f8e06c4a928e8107be3ed20a4c1491f9d031e04f80d7018e057c6f98103040f041c815415f81ae027c0638fd51b8e3f247e7849902be3ee408682a30e323f5c8818fc91f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae737813183120112096cd3701de014a051c4df0bda123473780cd085217cc06381cd038e074c402880f1e163d247e3887f02fe41147e78fb50dba13fc2658fd680a73f447e680931cde34dc01f805f001a3f3c22585f7099201d43df87c50f8e215c3f5889710fe50c427f8eb7091a03e40518fc90a36399c2ae8fcb0bda15dc91c805301d60a942f0802f13b2219a07cc8571f9a136426e8fcb1fae14d4383900281473f447e785f71a6e112c2648e6f007e01d43e3887f09fe12343df87eb28623adc049805f001a26442bb923900a603ac15283fd1e16047404083f525323b4412d40819a6e3f447e7844b1cde00fc03a87bf0fd650c475b80531146215c2fb84c901023f2c23785350d42428c20a85e3075606fc25e4081829e03e2029ce6f038607240518f48808b39bc0fa8fcf1cde01141018fd10102041c0298d37243e39a2029c12d001a53cc029409b875e34e42f640539f9e04b41018fd10102041c73780451f96026c2468053025e1f843f487f5113204c47e985350bee1572098c3af1cde14cca3b8f0b0aee39944c68f49036e04c47e340539f9e020409683af01361234029851707ee11947ea828d0e463ee49378cf881373f3c7e584c7025a080c7e88081020e03d47378045001a026c3e687d323661f9443f812f09fe36542fb85491e923f4c20a8679035611947ea872302720b047dc41078866057c7e5408184063f440968fcf01ea39bc022800d1f9a124c04d87cd0fca04bc0838d37040e10a40404207825a39bc0228fcf1fa23f3424981071a6e03d404d87d310fe131400684ff0a92380ca798fca820f112c08342039f9e03d47378045040634dc1038fcd0e6e4b32103c2031a6e04b47e780f51cde011404a81df1f96487c21b4203935204b67e78fc91be21f343f28e6f008a04b473781f58226045412f4109812639bc0228e69020e12342f685330aee042478541df88aa03320edc00d095a024c1d780bf260906ae006808083230214737800d022606f442d93bd054a1fb46ee87cb0ef63d220afc429019904267378185022a1efc3e087f50f96056c7378185001a06e40db8fd31f8e136c4aa895d021105161608fb901fb03f40ed411f9cce4c5c8ec407b8a7a0962017c00d00f653cc03d8fcf075a047c066911f1fae107c26f80e701d2003438e8fb902be051401783f4828b16fc0a28db282bf0eb402b92bd07ee16fc1a7411f9f9e34dc07d8e6f007e10a422b845500ea3f543df87c50fd6202c08f814f8256003439187191f7208d47eb411f9fa217d473780c71fa61864a1881c31d6d031e73781d1038e073475b8f491e1605fc4cd407b8bea3f3c7378fc9018e047c0d5807b1a6e526407d87c51016053c2648fd30c1e07347a48f0b02fe07720a7cfcf1a6e52643e3887f0bea0f747e688f7091a0af42f6407b81ce003403d411f818e3f242fa8fcf001a047c69b807f88ba01fa08fc00d07ba3f3404980cd28b2116c08f8fd482870824815413f92c637ca08bc4df0585031e73780c71d6e044c7e48fcf1fa2045c091cd3729321f048c68d32823f1c6486d8fd6822f3f247e78fd1087e39bc28d8a5f08be3f543c486bd1505031e08b81c324ce070c7e48fcf0bea34dca4c80c70f8e11c443f86351f9a516434086770451045e7e48fcf1fa210fc737851b009a186426f81d1022e17040d185f30aee164c4d28fcc822f3d247e48fd11cde146c73789b3142e05fc78540438086164206fc4ad1f9a1314214845908ae34dc7ea80fb021621dc43382a501be4e1a085c48d095a085c27f41099f6a23ec7dc4017835e266c29c80171009041e73480ef1045041615280ea820734dc734902b1a5247fc6f9401790ae1fac2088017027d03e622b8fd481db06cc43e880b141100267ea84011a6e46cc3e18e6900ea37cc004902b1a52230c09c82c11b59037e6d68d28818f52643e3887f0c6a031a067c5fd0bee3d247e981c709be17aa063c0cd1f99027ea4c848f074a027a01dc03b1f9d027e68487c0813b34dc07d809d071a173c7e3811b1f6a40ac4f086591ce5027602b800d1d8612d414c89e080fb2574815406f838645a40a640599bfa3ada023c4cb09923f5c7128fd2802300343fb89a91f923c2c737817f244e3f4c008842908ba3f3c1ed80ff0bf601bc01ed2731be5004603f800d801a37cc0818d37020e3ee40088fd3007a3d247e780ed00b23ed4023829313c101660d985fb0992337477d4047801a37cc0818d3700be041c7dc80111fa600f47a481b31f9e17ec264807d0e821cf43a180ed01aa0834139820f06a23c2c7e38087102900367378fcf00223f4c01e8f490bf6132418a80ed008a06240378fc9001a4d2404d400d801a3f3c06b848d092626447e6403d80223f4c03e80d701a603544a7810d1be63ee473780470ff200f413a827901f23ed478581b9041a09cc0c28115237900f602387cd01a6035406b894f1be6042469b803d001a3f3c07688ff1bda02747e48fcd091a2642023c0d301aa035c4a78df302120a6c69b400d8aee00340238f0b00b206446f940598aee011c785800d020a033c7a4404780fa00340be857e801b3f3c0088fd3099201f407680471be600347a48109021a34dc7dc809f00b23adc06f8ce7018e3c2a06fc03d00be02148d187cf0fb60b4404c40c7821a3ee40848d37062a) (ReplayFast.packedGroup 6 0x3f1c08d8fb50dba4bcc1948fd680fb3f3c01e805900423d24737807d0bea256c4758f0a80fb3f3c0028fc929321f1440584c700ca01640108f4901fe024c737800d018e03ac152807d05863c2a03ec087035a05fc396405980423d247e780ff1fa606cc2fd81e1008f00147e4801910121f0ca4c8d37008e073c7e54047900a00f40028fc910121f0ca4c8d3723663f4c0108f49003239fc03d86270023004475b403d800a3f24214842b019a3f2a010c0051f92024c0068fcf007a34dc02f80fb29321efc0108fcb09b2011c07586791bba07147e98f0b1f8e13241fe805385720e2c1584047801a024c00c8fcf007a00847e584d928b2033422d80531d6e00147e48d3729321f0c0728fcf1a6e03ec02f800d00fa3f1c0dd902b008e2724a928fb480a7070c0a6814322e900860028fc9007a34dca4c87bf10ae1f0c07d805f00320d840298eb70042070c785808700b206e47e984db1c3901662638093001a46e415280eb09ba1c247eb4053898e006402980051f9200f469b94990f7e1fac3e180fb00be00344878fd30c1e256c33c8f0b054a021c0da91b880a739bc088811300b100f601e8e6f01de00640108eb7027a3f4c0de8e6f0226018404280051f9200347e7804501ea05f402984c91f9613640668ddd0852117422d82a52302040a029c42b098e243c29e87f310c23d32002c0191cde076c6f981df1f963f3c02280f5031206147a48f0b00f234dc06480050f7e008475b8627027a3f4a010c11d1bf900660108df300a6013c05e80191f9212b422c809a803302cc0be805300323c2c05b8fd3037239bc08a80211be63f448ec87e10fd650c475b8fcf11ea0412059c0bd004237cc029804f016e3f4c00c8f0b1fa239bc00680b3095a3bb47e78fc9087e17dc28d80c10aba158429b876b005e3adca74911502fe3d22060ce6f022a224c448918d0fd64764a18817f020d02f60108df300a6013c05b8fd31fa239bc0068fcb0a6a02f4059848d095a3f3c7e48e7f293a509205ec0b71fa63f447e58e6f00323c2c08a80211be605f408f81db1f91014e05b8fd308e6014c7e740b79cde00647858115004237cc7e8800d016e12b425784b11f9e3f2405e80af018234dc07d80f9257d030605b80211be612b47e48fcf091a3f4473780c11f965094426885110ae21eca168d95020f3adc082c1471e91030605b80211be602f40578e6f1fa212b47e4851b009a3f3c21f8eed096212bc24680191e1604540608f7b020a476456f87e908be21547ea864707a50416737800d01f1030605b80211be602f4057800d23fe468406040f982fe3d240e3869c818305247dc40bd9cde3f440108df3016e12b47e4851b009a3f3c21f848d00323c2c08a800d017a02c40be91d90fd221541e986411a220c0205ece6f1fa2013c09140b789b639bc00c8f0b022a00846f98fd1001a03047e480f9016e02d49f6817d004a34dc8ec88f309161f8405e8577081503e673780c11f92136c00c8f0b004237cc7e8800d04ea03e4012804f00aa122c69b8f7b0aee11147a08f490cf20a941318fb503ee097441087c329323f3a07cc0c11f9239bc00c8f0b022a00846f98fd1001a02cc0be91d90fc204147a4819f01f104167378fd100323c2c08a81ad11ea3f3a07cc6fd02fa402426d8f0b012600340d190950cf2071c30882631f6a41147e3894903d2154a060c02103b637ca00cc0c11fa6164c0e6801902fa4a040bb40199f9e3f440108df301823f4c26d8593132a3f2421f8e6f0a3601340e6800d012603ac07c8eb7022647643f087e9103a215c42a942d1f9617b424683cf003204147f1819b1e9217f459e4105854a0d0413782611f6903e60608fd3039a164c26d8093001a04740bd8f0f06664802079c85110f63652060cfcf004237cc7e884731cde17dc02980f3025a066c7a481b3018203fc0ee8809100a46aca188eb7039204740828fc9095a041c07c8093001a0424075410581fe17dc0d981dd10121f94402809308e639bc006843f23b2002c00780f9020a032a096c0f3004237cc2398fcf00a63f442fb85cb1cde27ac25684af1f923bb428d914715f903ce0108df308e63f3c029804f1fa217dc26480931cde00340be89eb091a12b47e4804d0a3610fc07984ff10f646cc8d58851112a399ca1883cf07a615847e58eb7074201b426c8e2905ca276c19740f39f9e00846f9817d020203cc7dc40539a6e03ec0294109854a013c9f6803904ea098c0f987611f6a09749c18144818317e473783a1075e0ed47e48fcb0a3610b429a80c0804339bc01081311e910086737802101df3c2c0c28044804311cc0c8812d1fa6164c69b8fd100423f2c21d84db01de39bc7e7804502fa064c0ca94272232080c75b402188e606440968fd3038e003433c84db1a6e024c1da81091e16164c022817d02ea05dc010826f0d7504261da8e6f030a057c084419183ea081c7e484d9012a3f447378fcf008a12640be81851e1607040db8eb703223f4c4b48593072217ba0c8c0f5099214dc0c84207801a53ca0facfd11f963f3c2198fcb1fa239bc7e7804501ea05f40c28193032a3c2c0db8eb704060c9c7e985f703e9080e73785f503ea3f4c2c986111b06182c01a8d3b289907d629c8113098e06f431387d510ee224427f855f0d521a320dbc1c1284e445408e947b228d)) (q (ReplayFast.packedGroup 6 0x3adc7e7848d1cde044c0028fcd1f960e9c03280091e92022c0068493091e37cc7e480571b5e4c14204817d033e3c2c0da800b01f6040469b8fb900f20a3c14a8fd11f6a3dec29c800103ee4922005c1b51cde044c7e580091e9200147e6800b0fda46ac8cf869f02b60a942be8fd3038e253c2718fd7055a0acc7dc828f1f69002e0da8e6f022600147e68fcb099a01940048f49277a14e47e88079013900260d58df30012002c02f8ef48017002c7e785fb01fe00147e681b30116004406587828023005c7e48009004200442768fd7055a00647dc4011801206ac6f98fcb0022258c0644011800a3f341d387c323663f3c07f8e6f214600449d68d368043002c7e785fb01fe06cc6b64019835637cc00b8fc900ae0ae41598fc71f6a4bcc25a84b32125005e00481ab1be6002c7e785fb000a3f341ee8ef48013002c7e785fb01fe00147e684cf1cde10a40048fcb002e3f2402683a5091e0f7427f8d3710f6117442894231fa1005e0048fcb085206ac6f9800b1f9e17ec0d980051f9a022c737800d08b234dc02f801701be0062004c429035637cc0058fcf0bf603fc0d980051f9a00341d380211f9200247e88535214621748d9880b10f602348214021800a3f341d3800b1f9e17ec07f84cf091e0f7427f8d3710f600448d990a2801310a40d58df300163f3c2fd80ff0366003423184610012202443d808d03b900660be8ea28023002c29a807b0a7a00447e84017807e16448e98e20801700147e6800b098a3f3a005c0211fa200f47eb800b061234dc0d580191be5002e01e8fd700763f1c0d880211fa23f4c0028fcd011639bc006800b1a6e00fc07b8591009e1f14158880b087a026c063400b9cde3f4c01e8fd7001a00ec7e380530016028c158843d039a3c2c0bf811503a23adc0d880211fa23f3c0d585fd11ea37cc00b8fc900b23f2a005c0211fa200147e68e6f00c2002c0328eb71f963f3c0d58df300b23f2428d848f00f9028e01d8fc7036200847e880051f9a022c433880503c2026e2fe8fce807b00f40d58df2809f017c04d403d80423f44027803d08963f3a027c03b1f8e0ae40d880051f9a022c737804f1a6e017c01f80f7013746042c8404f809e3f2401d8fc7057200847e880591f9601947e781b1000a3f34045800d01fe17f496a920510fe02360be810b1d45016622c8962809f00ec7e382b9036200847e880051f9a022c737851b008634dc027806100163adc02c8df3003201f42478fce80fb00147e683a51cde01341e7884d10a6212c3f38477025e15dc0be817f1dba3c2a02cc49503f9013e0028fcd011600847e8803b1f8e06c415c80431a6e39bc02780191be603c424a949f2445013e0108fd100763f1c027805381fe3f3a027c0051f9a022c0d882b9008634dc1d28e6f0a3601348dc92231db61f9442891c3100a0f3c24684951be6013c4f593ed02fa09d407e91d91f720054979833d1f69010e02f844501ee4604021403b80423f447e980051f9a39bc0068fcf035603fc2fe8df3011a25247eb803b1a6e00fc1ee844b0b223f243df87c70e3a015c40e887f1f72042c05a92f30f5609d47da8f7b03ee0cf201dc1ab1be600847e88fcf1fa600147e68e6f00763f2c0298fc9091e03cc02c40539f9e00347e981ab1be602344a48fd70e323f54232805280b3123ca124053835604fa01dc00d011a25247eb81d309be03ac15f832880433f4c0038053007639bc0298fc9009a10a40028fcd00423f2c1d384cd0bea3f3c07f848f07ba13fc69b887b08ce46cc42883d11fa9014e21480051f9a00847e583a7099a0194737800d08c611847e78d371faa03fc01f8075025600243df8857082604e44a48fc7036254947da843d039a07447858eb702fe51d201dcfc9000a3f340108fcf0076119c69b94990f7e212c1bb897880773f247e784291f963f5401d8f0b039a011e095800d0e461c647dc871b1fad00ee0028fcd1f9e123c737804d099a05fc0228df300763dec32389a08077003439187191f723f5c160922e804300147e68dc71f920e947e780ff091e0084214845d08b634dc7ea802f8d6a279a010cdc709be107c1db80211d2200ba010c03b09be107c286802f0ad9001673780211e9200140988df2807b34dc00cc42912c5001602c8fcf00423d240238fd30bf613240028fcb01fe123400c803d019a13fc22e80ed1a6d011e0028fcb00423d247e780ff003239bc0668047085211747858d371e8215dc91880a2808f073408b400580423d247e78e6f000a3f2404d8f0b010e04540d6817f0166011c03e8093001a0a9407581d300a63f1a059c4c700ca03fc0268d3c8137011c02c84b1095e00643cd860d12b5011e02c8fcf000a3f2421584c700423d2407f848d1cde3f4c02381b30bf6077427f817f10f63c2c8d9807b1cfd01f602c8fcf000a3f2421584c700423d2407f848d1cde136c23e8fd3008e06cc2fd81dd09fe05f40bf88771e16189c76e8eb680b300847a480051f923f3c07f80590986136426d84dd1f963f4c0238fd7036617ec0ee817d13d634dc3838dc480b301647e780211e920064737803d00fa3f2c2f680cd12d215dc22e8f0b1e8234da03ec059003201f469b93ed013618343049094813701f469b89eb02fa013c7e784c700ca01640108f4901fe39bc4ad8f0b034604542dd85eb03a6) (q (ReplayFast.packedGroup 6 0x353400340f394b603b446f88b901de295c46e90df14a244ec52988e50f6e3b241678e5d0b9603cc3118883042219141328a11004e363c2788a4e81e71bb4682864b078208448a9802681df03bc00380ed11ba437c46f888314a203e452c92ff0e0e03cc52a40f98df2294452d807f1dca24f45278d4f149a0f04a0540f394b609d407880ed11ba437c4708a510e8e44ec5298485093e29340378a1081e30b8412d40ef82c6288a076d1f314b5020627c87590ba60202017c75d005d017e629805e81bf1d5436b40db931e0812068c5a3108900b6387802c819f1ea438f40cd8aa20da2065c0db04d503263778628818f1bbc7ec40c1a3a2306205ec4f50e5502de6488bc081670a2434182a881530f6449e40a387da170c00e409d81d2122a037c36700dd020e11682d5242501ee11b803c807f1c1c35491368077158c2b3803f1536151c03d809d0076028c53c86ef1b7a22b445c864d19c6020c54f821107821ad432840a38076158c1f08083a14a17a201dc07b0ace00fc4a9803b14b6020c18789e50146338c606896d070e0e4c9a180d88147193403d4083807e159c03d803b14b6361c54a856315362a342a394a923163c3423981510a82028c2e2864119c623b48a08222807700fc2b3809d00f617142b18a9b0a8e020c239803b152a142c93a909b14f21bbc6de864d07ae22c454f8a350f6e1ad4314403b813a01ec2b18567007e2a6c54685470a0e16848c594a9061e28d41b1803b0147193454f4083807e159c04e807b0ac62a6c54685471cc62a540518907010629e4a548dbd1e1a22b43268a9f0eb21e8c1a1841a810701ec2e280828147159c01f8a8d0a0e027403d85631536151c45088b31b7a29e41f086fb1b45027601f8567151a158c2e98a9a80f700fc2b38a8d0ac62a6c2e9809d007e159c03d8a9f0dda1d242b1844d14422a6c5468547014628d41b3815929524f82051c09d007e159c03d8a9f0dda1d242b1844d14422a6c54685470dfa028c52d83651e6e52a41f0915081472a7c2268a9b03c605e453c94a9042236f445688b91bea2a84a0e87050e29027601f856700f62a7c37687491442158c54d8a8d12a62a5428385cd21de296c04e8367146a0ba462d8aa10c6e0bcc0ab409d807e159c2b18a9b151a141c2e6807b153e1bb43a48547089a43f479b84732952170c041c3e10df612da03dc5630ace00fc54d8a8d00f62a542e683e7089a28842a383c50bd228d4378836705aa020c44e88b5242e32c464e817f247a46a46544083951a1d6454d8a950b9a22b44808dbd047629e4772842280f70f9c852403f8a8e158c01f8a87212e237c45c809d152e1bb435880a3153202a4328864b07821cc403d8a55214a2a143de80831cd60dac09a8a430ece21ca054c03f0ac6027454b8211286e0372051c6b106e2084477b85cb150a142c84d8026813b158c01f83e700fe2a6477b90a5150900fe05183e70a8e1d3c35e876d11ba437c04e8d1d0d8a02a4318910d25fe1c1453b8817007e2a4a054c56314de2a2c1428a851ded028e11885470e9e1af43b688dd21be237c44e809d14ea2a2488692ff0e0a2a74009828508e63d9a03fc3e700fd02762b185470dde027204fc2e709d5027635e877311ce22cc46f88711b7a16ac27a85cb150a398c2398fa50b561af43b988e71166181c6de85d31c1e24d40c7807881372a5c544851914e902361cf8810810311a43c6841c80ff1b1468e407d8aa2380490b85cd0a0e13bc27e82f1010501ee16580dc80f316ac1f2407580ea133c26b90b480eb42cc26890c280df16cc37b883e80bf33f41ac40598c6e061a02bd0db2839014e3ac85d30a0615243a5815301a24f84478924f239606c407f888f09960ae4a6e8542809f158c16b404b8b2a45ca023c6ff26fa069a022c5050b4d00fe3a986bd0bbe11cc8aa403d845a000201dc7490dea43f2017c40f0c5619c2010c0a9053d00666b482432059005e6ae8d68802308dc000400d88ae4dd2005c2a11eea4852004d33f20bd00167b58d3e800300140008fd2800b00447e480071f9e00147e68017092637cc02b848d00123d242048f0b001634dc07d800d0afa0202000c0091e9200447e48001000e3f3c22b8fd5038e053a00bc00b1a6e001c2148e6f007e00040088fc91f9e03ec03a87c710fe00147e684c508ae3f540068fd100123d2427f85f71fa6071c0234011801a3f4400384291cde002c69b803f000a3f3428d809f1f9d00360038429001634dc00080051f9a116c22a8fcf1faa3f2407d848f074a00ba005c001040e002c7e88fcf000200147e68e6f1f9201341d2843f091e146c1e789a510a615dc44b800d08be3f5435e85610bea033a006ce6f1f9200147e68fcf091e002c7e8851b087e00342808c00801b3f240028fcd1f9e002c7e8843f1cde013428d89a50aee123c0008eed1d82033c603400b8002003403f400180123d240378fcb00123d240068eb70016000429e85391fa63f44274817d24e601146f940019f9600147e683a7099a000400880051f9a3f2c75b8001002e50ac21483a7099a002c737811300ca022c00681410976526c1818f0b1f8e49dc7bd804b08f221ac3d781f71dfe3ed200bc0051f9a0e9c2668cde8023218c3f6400b9a6e00040648e6f007e00147e68fcb074e13347e780fb00ea1efc42584788003) (ReplayFast.packedGroup 6 0x23c4da4087810e022478b408f91ba437c13480030eaa3d0c1b587a10e661c14a48894a8117058c042c00301ba02144be8d9704b6237c44e80870116023c4bb8f0712ea02ec4b990490f5216144bd40bb8116021c46f889d1e0e25d44388e0d251625ea047c8dd21be237c438808f12e63834862897a811f18c400184750b720c6438282c725be4aac047408591be20a437880bb0422021205dc00301ba237c41b88e1010e022c12d899d01be4ed401387050e0e26d44a1894b05d227e47f5903b13e10216042808910d9003e17482690dfa44cc7a9858d06d6391c37240038006003c01ec68501c5003e01e89650006003c4c0894313a202ec37c8395140d02ee00789810006250c4e886f7007a25942d98367010e022c78e90c50b7a27d44ef8f070e9643ea007c03d00061ea41e486fd13be02ec41d800f13761fbc77989d112ca16c4045808502ae467431186310422281c1e584a4801f00f44b2808701120d941a682e3001d02ee00187a9010e022c4508f071de627d202ecb190dfa09a41f7403d807a2604001849f140e1bd4042808904260b5435a828710561d444a188bb13be25c44e8403da6fe000a007d43d1345000e4a8928701c6151c3d380bb001e000c0618007067e112419d85670086252c055803d123624c449c894100ba174c00a836d2326125a01ec03d130903ce2468ae6813f50f403640618e0e018204bc6e31f321b9a040c7570d56472a03ecb6f01ba2db2032c36d0e65018647e88b5122501766f58883115a16a42a485d3110a18041b5850e80870b246a18398802b0d942d685d30eb217d402e86ef09ea01f4383870b0e1a019409491cb11b223c40b6915f0a9e0dbc41a880110ea0764706806106ca05f41a08043012e060479d8e291dd61f7478c9229002a046412e834c808712342538e2f008627ac6c64061891a05f41a080610be2136c26f80810302129c1e080431c72388c4f58d7a8103020404f8e291e6a156c798409f9dce156c77040818a723c64798811102e501861b281cd03a20204753806129ba3c640cc80150232025c6d0408182fe0bc4720406586ca017437784f500fa1c3438585f5010217a42bb809f03b2075c03286d10be232d40e681d106da328c1788c9e80cb136c26f8cb9196e022c0328ea4813f17d4040805d09ea05f427d8ca68103017427a85d3197501f62d685d30eb217d46bb924f120e22cc3018cbb197a138c2f881cd194605fc64d405d80ba03cc04f817d00fa03e404086fb0bea16e424285210e7e426c26089ac81f301f400386c70ec6027c37d81970c6e05f41a080f9014e0c643eb91530d36115434b40f980fa001c36387630c6e03cc2d680f902aa504c969889f0e0a223434a84011b52151c34b40f98d8e1d9454883650b5a1d24376816d1481020654e87490dda404c549407d813e1bec02e80f306ca03342fa8aa10c6e01f404085b9090a0f3439d87430a16105a040c365019a16b42e980f9115a2a7c3a486ed20260204614407d813e01741b280cd154203cc2d6817d0ba61d6403e8a9f0e921bb48098a9481f30d9406685ad113a03e4a098c8a80fb1bec0cb8feb050a029c3828ddf06610176079809f06ca16b438392ff07fe01f44808907000e20dc441889d1166504c02e8a91050a29fa079c09f000e349c04f80071dca10a43208365019a2a8438392ff1202241c41b8883116601747728365019a2a8497f8901113a504c54a8a830076392204fc0ff01e60d942d685d3000e027c0808f47120203e453a410194ee1b1c3b28a3a81ff001c04f8a7701e6040449580fe82030dcc53640ff86ca16b42e987590a9203fc45689010bfe1e7c38b8f4700a503fe4418e611ba21bac65f40f386ca29e4066c5ad0ba6033427b409f86ca4bfc48188e1013e29e421487070b5a0d941ff92ff120220dc441890711660174536837314e901761b285ad0ba61524281837f0a3e0174300408189f2020204fc7590aa203343b640818a9e17fa03ec54f010100be6fb85b68037006c224807c803729640778a5501fe1c1c3ab80f30a8e03bc52a809f1246247c75f8901120624144838883111a22fc3db88b30db20404003803b149e02ac528874b1bd618042818dd1005e142402691ed0c5a235c33981fb060a006a080c75709f210743c6843481f31d247ee40f380fa03e43d380f281ff174c52840f99f2601f2079c007067e27b422486c90422296409d8a5681df01f400387a50ad2296485b8a37045a03bc3648a5712221fc2077c07d000e15a47c940ed8076332a04fc09f00fa001c1b980ec813f027c076c6b514ad027e3508d1d0782293c03e86ad000e296469387a514a2293452a80ab09ea221c2a4834b0e2901f652d86bd01e61c1c52c863701f21d9c0768a4f00fa027c529407d81da293c03e8a5081db03cc3838a590c6e1c140778a5701da237c44e888314a2296c2108a4d102e004c52984730bba034203ec5dd14b603b446e90df22d60dac07c830301e61c1c52c870d0e0a222c46f889d14a21d3c492850700fa2954003810301fe0402081c63b19e1040649f85bd0076306a07fd0ab0a8a0cda07ec5bd199a14c207cca5b01de037452b40f381f203bc52b80ed11ca1edc52d874f25b603cc36d8a2281f3296c07680ef14ae237486f8a512276294c8868a550782454c5268655149e)))) (q (q (ReplayFast.packedGroup 6 0x44c644406da2264014888404180da005200ec01d10be007410e80410c86001a020c00700da007410e809f0082028a04fc6ef013e3132051c01d043a01b4634809f8d92352a020c01d0d12027c036803f0e9622d448080410d922a842c58ebe803b01b401f8007014627dc5bb8b13003a0b541dd8c690e9611ac5508ee50cc231343278211031a1692051c0070d92057204fccd9186e16cc57d406d800e027c37d80a300da03343a7803f1cb21bb43788b7304b6088410c86311dca0f8c11f8b7501aa3bdc058910f2509028e118809f018a1bfc12d8219044201b406680071b9e18c40518ee507c602ac11f835d221d031604f85650aea0314003409f80da1d3c01f80270422042c79e86bd265a237c47288290f6e024c04f8b468217042c01f8e36821701b401f80ff8f1a1d3c9c286f116a501b6a1e80ff02c6033401f806d176e2fc4a238c8902220454a3c810b1c6e1fbc5a3411586da0b8c41c883d11c220c44848ff3061a31d2088cbb70d7a3512085c2550dd61c14a4740ff82c60334a1e806d176e2fc4641836d264e31d2066c11101fe1d3c3a3803f161e4cb4470868f1892250c64180cd18e903fe01f825b04221af43a7932d11be20a447287b70126058c516403f807e2a4407f810b002903fe07f8111865a01b2085d28701ff03fc1b2810b17ea0cec00884490d7e2e1a085c0ff06ca00fc04f8bf081ff00fc58780ff013e2c4a07fc33b00221124560822d162100fe01f816301fe2abc1b28b3681ff0d8c1b38ad2807f46ec08882cb158200fc0858b1301fe044e1168010807f04448dd8aaf000e0b541658ac10f1e096c06f803f1c621c1407f8de71dca1b1448e4111a3760d9c516410b82160d9c2248b768217112458940ff96ea0d9c58840338c7e00cc13882f501fe0c647c541098d52344a083d45f291d04164d38668820716ec38180af09020f5425f410182ca14ea049c3350dc1024604880931d5d03fe17a835681f31dac354945a81db1a8481e86c081b333f40b7835a81a333ec34c84e300cd02f60b8896e80770abc4b340058076001205cc6ef1a19023e0038339011d014e3a388b48007000c02940b780061f7a052c00310cd025600191b8811f1b1437c8dcf053a0bf202bc4d300ad022e6ab94848103120c115407f8ba217745d7406b9dca30da034cc83017a3122008c33f0892004202bc05709ae132485e4057a172132c861403b8076090c1278ffe8077101c827402b871240aa00ecdcf07ce00ac1108219003a1e649e9893f00760be419c87690c621d1201dc64d1cae4a0403483e71ede42942f48c791966430410c8221127e00748b486150f3215c49e982fd11aa2364550801105da1edc86f8081016e197406482ee806309a431b805700ba4e0200ac06b14f200ec54f8749002a28d4045821301fd0056047806b0062006c3538a8d00fe2a6c07c94a9002a0ad451080ed0a5101fe37e806b14f200ec54f86f30e9200c400d937f218a288460f8a94807700c400d807f146a00ec55084230d5a1b8446490df1d12023ea1e8a488077001c3628cf9000e1b1403f8a3505aa00c400d836300d629e437b89530422086401d8a830e9616bc32d824d21e220b45108255051650841708d1d012a3fb49bb881a8077198401d893f185901fe0038031011e006a035c031003601ac510894315360054546406ba87a03b4541874b000e00c400d807f00d63b9477780f91542108c51a86ad06c611b203fca4900fe2a5401886a701da2a0c3a5801b153e1bb435a80a5146a084c1b183b10c6e048408040a5949201fc2288a9480ff00c400d86a701da2a0c00385770b46250c54d934b27ea240444e80d108e608ac54f8617049628d2018c2e905fe01fc05c86fb00622a7c51a877d154218dc10982d50d6a1d244a9896d1286001c1658a9b149203e425c8a2101da171c052816115062a542f391591b72054406c836b23e1040616a824908d903e622680ed015502e60188a9f146a084c16a874914f2193c0458a2080ff00c454f86b50dda0ba48998f530dfa05441b5807f04220ec431b941d151a0c74382875908e61e842ac8901113a162454a81e3218a52a203fc2e91ea609a48188383225500c601891bb146900c637c80b914f2254c018830b042208641108a8d0eb2001c03f893d01520404541881b058a1d2c17b824d152a28849be80d9153652a4294836b076500c605c8a7901f20ba4550842323fa1be435682d50e4e232c464882921be00c475f8a210b9618149be8c7882031be44a980a91a3103fe1268a208173254c05c8a3501fe288416a863105d2250c00382cb1536113431e822b207a3b945248657042212143508aa12696397c25c822d195d03fe31886ff05d2254c981800702c218f411583e30432120c23f90211aaa264c02f40f992a61bc43778a35017229e2076c95301ba02ec54f8007010a022a06ec007018700ec10f40bb8c9a001a042cce3181a0be4042408f85f61a24550806506722922045ca35042629e437b808b0ea217040f687a9150616bc1e586b50ca222f431088891ba22a32045c007146a023c01d90250782022a047ca7915060f2c045c21314f21bdca5482d50d6a2332044c3930351021618b82ff042a03b2001c003010a4cb43a78002810f100c4a24085a87a237c042800301ba20dc045899d010e) (q (ReplayFast.packedGroup 6 0x1b60028231000e030c37d90eb05d200b431b809101a6060c06c8151134e3fcc46f889d00bb0074055892f0b06532c29540318c6e024406a80e504de0dd2017c6371caa00bc0f5802f04d218dc18e8e55004e3d0c174821b042a0174113402f800a08c4003802f01861fbc3b581051fe601b405588df113a1af4018801d0a5e11cc69a801280633954018406d800a08c4003802f0fde3954497803188a2029a017c0050dfa009c01790c500621af410a803f8b961bf48628231007e174c54b403f84622fb4622949728722c2410d8168806308c4002943d180a00c419586bd0ede239c459803f06da2e841198bb0807f08c45ed823317d900c6a1e800504621af4a218fa6805f08c4002943d180a007437e8637006200bc5a3803f0bba1af43b78e8d11be1c1444e80c4807f08c43a38bed1612525c60f402f803a00c4002823126fe24bc0178bed0d7a23e2017d37f003a00c41188005287a301437e86370a0e00bc35e8a550b4e1dba017ce550dfa001c1b68085005d00c61188005287a301437e86370e8e2e2c5d08bb10dde4cb428390130b4e2b149bf8bbc805f08c4695801d0ed600c44978105007e3fcc283802e806308c4332402f91ba437c46f889d04620074497858108e63a5473c400b8436009a002c6f9000e01c401885e90ed618dc49e8163003a023c017874f07821b149e9856f0a521dc446f88dd1106437c2558a7d0016001422c80b10d31002e33d86bd001500c637c8007015224f40b1825b1dca01c40188637012e00746e780c70432023c017874f078200e436293d30f5205ac0368cc9019e40aa036c0071dca1be431b80a900e2025c49e816304b600c41378dcf018e086401c808f02d6127c1e387a91e3a1d3c36293d3058a034406d806d017a027206dc49f078e1ea430989a90139034600e83c102c6033e1679253139226443598de70a8e1c143b888df11ca220c3db84ab0e9a4caa04ec09d25620e7205ec1ef0c2608f204ecdcf27de4f1418f810f21b501c60638dcf0df2001c054825b043200e464381630d8a023c017884100e2139c05e85db1dca0c8c1e386371c2224f41e093d30ed60274067856f27de052c23740cf8df2431204ec3230422163417e879b1d663c743b5809d072615bc35e904f1ffe38cc80e8f7303f23a7205ec39f0dba05c474f80d1017901c60b18007018e373c37c80a904b6086401c8637190e3844047802f127a1b149e9876b1bce508434c84871d524314294807102e20c949f74071a79a01c2066c76912d502be2968447280502264ab85cb1f4e0dac18887ab27cd013e027800680d716ec0578e43011201aa065c5571fe6239c45988df113a220c2cd40878646373c04340c78442096a062d41521a502ce2cf8f1d015502c6382837c81470ce42a6409f84ce1f62024c45b20ad007e0038563018603f400f8223004d008e2b18022806f17140618c1b199600dc31f8048813b1dac3a394e90a3a02cca2540998aae1802046c0ab1a1a03e436540758d0e133403a40818a161ea42da800719e20c6c2b18ed90102186c0f380ce810300dc06a80ca80d7001c08180be804740946f7936709e6008c60587b880d308546014061a0d241942be8f1e80bf168487490f70c01016e137805e80631be431880308093080404b404186d6042201fce6b17d900be37c80db020d007600e833b003a112452081131525007600a8231287a001c00e802f093e058c00a804123e600fc4728b29176a1edca0180c90e0e2e747728bb880831af400a403f800e0074017849f02c600548f988e50f6e010401f864d16be319c53e80c900d500fe020802f002a001c00e849f02c600fc00e8b71190a016c06f8ee50e0a0c7a01fc02f002a001c02091f311ca1edc01f801d0c621be46e7816302fa1a440248bf316ea058406f80c90e0a312c2bd83e32041012637c8ee5127a0f041f58c40808300bc00a870702c61d3c36b8a2c807f001c00a801d005e058c35e91f311be127c6e7803f0b8e02041e18837003a1d1c3268d1901560e4c19c81a302a2010445a91e30de22ca2020c363145900fe017801504b600740b183410d7a47cc47287b711be127c37c803f01521934055804106c62dc45a98f7f16e901063a380ff116900fe31886f9012e4b7c04e82e08063025c046826d25bd00be00e802f26fe007401781ed0f52170400a8b7328061c143838c891a7618dc013895712da2ba4a2689c70dd100be0178bf1003a00c45b98c8313e600543a780410d7a500c16a87050e0e3a6c64484f50c6e312400392c513ca1bec1de82dd250209c436f4031805e2fc44f980150e9e007499686bd11ca237445590df05961bf41348bb726f600c434585791d063222017cc83002a1d3c99688dd21be175c47287b711be21c435e803f04ea27bc00e817d0dfa01846248d2b0a7e13d436c80c7224e1c1438682d9191239e423984a30942012404c83c10f9200bc0528c650bb2155c81740618dfa00543a7932d000e007418780af18ca372c63a403f802a1d1c5b9836300821af4a0182d50e0e01a464486fb287a2edc8f988df106e351401f947880b318c437c85db2842025c05494ab1e5d010637686f116e500fe3828058803b0104224801d0082001c01f833f01c61e9c2b3856901562a4c37687490eae1a8c030401d8082007419d8bb70892) (ReplayFast.packedGroup 6 0x50f43a7932d11ba437c00782310026002c378925d140a2ff45e183631e8e007c2e589570119007e3a7932d11ba437c7a38013000e003c005823101ba008c1a4892e8027003c00580051b9e18c424f825b05c211cc00985c701ba0fcc076827f13ca47cc00e88df113a34641c981a302a23c1c2c28a7c8027002c05d80210026002c24f80050d7a47cc47287b704b60844a1e8025003e2d92012c00f000a0d8c5c2808317c90086009800b093e001435e91f311ca1edc3a7800f00420d8c52a80c90dae1c1c5ee40218016127c00286bd23e623943db817d003e2dec5ac897f0aae01e200fc00f0e0e007c01c8b30803f50f429186d92045004e005849f0156001435e943d001e14440178ae6801f002c007849f001e46ec010801d00260ba400f8557145e001492e8a98803f002c0078dcf000a008400e80130df2001c12d8547006e245400f91f28043003c12d800b2376011c04340138016003c7f988df1106004c7c682e90176007e53e88dd21be238400f903a8027002c0078ff311ba437c05d8013004229f400fc4731722379a009c00f0d2600148dd8ff311be220c00986f9000e096c31881ff085208c400f84ab08e60f04026822b1bce273468e9517098602d44d08495091e38246fc8e2d048644f4105402180424f1c012800a8043002c010802582ca002c007800704b61be41748693043202ec32e8a7d263247ca010c00b0346171453e8ce906d61af475e401f8d7a47cc46f889d1e0e054416593c7000a002c2bb8013001e1be4003825b0c621dac8dd81a303421e5c2e38055016a452402c80d706a22734066848a8027001c007825b001646ec31886f9000a494c33d93cf139a36b42398ead010e007435e91f311be227400992a31e0d004e003800f04b6002c8dd876b093e494c31886f9279e36b47568087000a273435e91f311c2122c17482cb006a0094018801d08e640ec53e400f801e001411880291539003e13486fd001605f4002876b19261b3498691f311ca20648ce937b001e0084174913300260404440400f842209a413a82cf05b60a54128825300e60e0c70a9010801750f4003800500161be43188163001e3eb446e90df005a030c4a18521003e0072016c0050016096c0b180c70c62373c3b5802d01e200cc4208489190e4e32019c00b02c6003c3a78fad005a00bc47287b70d5e00cc13b86cb0a4e1b4c383806500731b6452a40338016058c007874f005a00bc35786f91e3a167c09b86ca805f19b4a238652805b001c002800b04b6058c00786af0432031c31886f91b9e1dac174802f0072206c1df801d006200b43d4803306d6496c38280cd1bcd00ce674871102e900c66e7821905d21da42aa402f800a002c00782e90c621dac3b48745024a0104674402d9f5a237486f801f803e00b453e870728f900b6065925d145d007e7d6801f008a4974558401fa4ba2aaa009c0e900b5003e00586310df2001c0028013001e030c4a185210d7a00748f988e1003e2c040228b16803f02ac3a38c94801f004c005825b042200143a7800f15ee1af4996836711be239441487b70125003e009800b02c60014079800f015e007c1b38e36803f001450f400f8026001400585e504b6086406386310df2373c3b587470d7a4a2c49f91f3001e239447080010f6e01bc06494608027002c00281631465003e17c938c8017007c35780130dfa001c00282310ed64c34005804f0186009c3b4821b042a003c77b803f125d003e118826905d23d0c1af855506d605c44978fa68017004c37e930d003e3eb446e90df000a1d3c016802f006209a40f182e91e86003c324800b00d204ca018c013003e00b401780310dfa4c34003809f015a375c84d85cb1ded00c600f8031005a17d400986fd01663eb447287b70d5e1d3c1188033288e0d945d08e8b017100ce7bf8bda806308c4562944715ad00be00e85d11ded00b61188a970026007c3a7802d045a511c7d688dd21be239445586af01de15e43838672805b08c4522401f8462001454e40138d7a004c003801f018602ac002874f04621dac0148b7f1826516c93f402984624974518401f8462001400f86af1539007e0d28231002647cc46f903f19ca31fc51882310e8e52bc50e4013800a08c43b58943034a004c6498b1b16fe2f241a340138462001c0098943004e00143b586cd034a00a468d821112161abc116801f1cee37ec118921319ca064c1418ab2805300143a78231165a2f0c5d08ac518421abc37b89fc802708c400389430026007e4948c27168d004e002876b034a324c0144005800a004c01886bd011200b2002c005046250f4018802f002601dc00f8791184224a45a3875501023ccc217932c803f004c002802f034a007c35e8028803f0014017803123a200cc040895f003d00ce002802f002608c42c38ff311be06940298a1d06ce28c2014c231005100c60098005046231bc7f988e71166026a016c027002700bc0028231287a001c3b580c3005a250c0828ff311be227401880130e0a438c3b58231180a510c35e86d7221a01f2018c0ab08e6121400e892f0a5d00b60028231000e030c37d90eb00da00b494089a71fe6237486f8ce921ca16e41b5892f22d500b631b8091005a00c40758231000e030c3b586fb21d60ba40a88067020a3fcc46f889d00ba15ac24280330141))) (q (ReplayFast.packedGroup 6 0x3c9c7098d6520d233bc841400b800a003c00680091516001c00580270f4e038c1cd85470ace07540559294801f003400480271531003600280070006002c363808b00420002004c007000a038c00480030cce08e4013800d0022004c0078f5708ce118400b801925022c7a00cc0030cce08e400080631a4a1c9426b82b70cde3b3c8389063037a03ec04a87c32931003e0098027068a003a009c00100164184a0b866b0026003a006c0090006199c005800d0e26039c27184e1029a3b2c82e400d8006199c00c40098006199c11c800d0046002400cc71325023d62004c66700161c4c26184dd09c2416c82c905700120e9c230801f20aa0e3c42c400d800a199c00680e30023000c11c80010016052c656947120c2007482e400d8006199c11c80010016009c00880230032418476b8345210e3d5c83b8467002e231c00640198002018c0058027056e19ac33780131eae505c767846708c21b4400b906320e2136c00680f7293241bc0d78efc8027002c013834508b6417a008c0030cce08e40088023001f199ca2c80010016115422d845d001e004c830866b20bd004e00080130cd600ac7b1401380264242007c00f0cd6004e1238d68801f009c846906b20fa359c842800f1b55004600186670472000400580271eae3494009802308ce005c00685fb20e219bc843400d8016505c0068f5b07122712006c66f1eca0e2400c4003800a009c0058011290e00042248379000e038c2b382bf1aa6075400687a703e200b437582cd1026006481586c90156006c1bd802515322a2c540929700050096116866f148628fc2028a448023001c00284490021008682f8225048209143618f9b24de407a008c0050016009c017905d0f4e038c1cd80430022204c1cc82c120c200760058027002a1b0c3378048802b2a642e98a8a80272a2c3998bae801b0014224800c801f1774019400d801a003c03d8028801b039407480271b820032007c0e501d2009c6e0807f001b002c82e948700020afc814800d1026090c6b2400d9aa60012005c005004e0dac3d3844907360e64086943d00165164018800d001e01fc00982c1002234945234013800a009c22487a706d60e6ca1e800b07320434018800d001e291c03f94590022349426e8712801f001401387a706d60e6c1cc810d001600c4006943d185611240219027022600a2006c0050892002ca2c87a7000e038ca1e8c2b00860dac1cc839b021a003c0be802d001a0bf43a1873d05d2005413d819b0d421b24233846106023404108829705be36241528013204e06fc00e4013800a062c0028449000e038c2b3943d0026002c23987a706d60e6c0ea8547004e00840128a8b174619fc5df4025800a1e9c09d4021a8862f0c5d08707084d00760028449001651643d3943d1856010c1b586b9204e015c0088051060e03d476680a50f9237c2009c0050f4e2ea409d8baa801f00143d3836b07320e6c086802703e20b7c1808005004e1e9c1b5839b073201a48d494890306002c97091ff05fa0bb47688005004e1e9c1b5839b226a0e64224910304ea002ca2c943d1856010c008801306d641b49cc879d001d004e813900f1a4a00ea007c72520ee109470b400b800a1e9c1b583990736009c00984fb2912002c12b800e801700143d3836b0732004c00380e30ace009c005801d0f360e6c0f8810d05be0a5c180400b800a001c07187a706d60e6c013801303e21124a1e94c70732043417e83010e7a0bb48ff827b00160b7c23083fb2071004e00287a706d60e6c009819d00420032009c0050f4e0dac1cc839b021a009c01a80e9018200bc0f2801305fa1d0c176804a8027009c01a802f002600860028027006a00bc3d3800701c650f4615836b1d0e00dc1cc82c1054a11240088063004a119c230863300c201d401080fb016e21bc01c8029045a01fa01cce8120f5009600280350f4e0dac1cc82c10576009413d4037800a001c071845b01c100d600287a706d60e6c0f28449287a531c0038399021a03ac01a8419017e0b7a01ac0050f4e0dac1cd8399021a0b7c0028449287a531c00380e3017e0bf439e83fb08c209ea019c5d1150d00c633c802f81ca4582001c16d000500b6006879a805317745454021804241e2013c03d0009009639c86e88047038c0024021a10615f4792401f8852104200ec5770b9100562cb801c8027166400e400f8b3a0072006c5bb0039002e0068aca800716a40014005802a004c0b1800f0bea08c4637801f000a1dac64991f311ba437c00780070462002c00e872128fa1c1c27a8c7101863152005c01f000a1dac64991f311ce22cc00986fd261a003c005823100d6009c10a821b0dfa4c342fa806b024e05a46a08c3a803f00143b5801f192647cc47388b300261bf4986800f0f2e002c2ab85a9004200740358027043608540b485cb01323a340ea87050396059c0d140219fe6239c45988df113a003c00f879700161744282805e801f003c00282310042323452a9447287a2ef2010c01326fe002a00fc0050ed6324c366801f0026002c37e90b107721dac051401f800a004c37e800b077208c485889a71fe6237486f89fb003a003c00f8bfd17861a94646401f80261bf400583b9046242c44d389fb003a003c77b85d128863b8a009c01f002650f40078005046224cc5bf401f800a) (q (ReplayFast.packedGroup 1 0x140018d570002002c0038009004e008c5458cad0f4e332494091e7163e0e047ac81c50e26354c501827501c20a54230845b183a1c9426a80151daa) (ReplayFast.packedGroup 0 0x5067e50f418080050892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39178 : (runProg 6 (evenMask 217) (s39178,get4 s39178 0) p39178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h104 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7630,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R Z2477 u64 64),(R Z6982 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3707,(R (R Z7759 u28 28) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,(R (R Z4863 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1902,(R Z5805 u107 107),Z1902,Z1902⟩,⟨Z2647,(R (R Z7131 u28 28) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5016,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z7303,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z654,Z4247,Z654,Z654⟩,⟨(R Z1605 u127 127),Z5301,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2316 u61 61),Z6867,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3118 u122 122),(R Z7496 u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R (R Z4749 u12 12) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1814,(R Z5678 u107 107),Z1814,Z1814⟩,⟨(R Z2506 u104 104),Z7016,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z286,Z3739,Z7792,Z286⟩,⟨(R Z1127 u94 94),(R (R Z4896 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1945,Z6245,Z1945,Z1945⟩,⟨Z2666,(R Z7178 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3994 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5210,Z1379,Z1379⟩,⟨Z2161,Z6791,Z2161,Z2161⟩,⟨(R u56 Z2894 56),(R Z7355 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4352,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u62 Z2351 62),(R Z6888 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7526 u28 28) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R Z7718 u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z974 20),(R (R Z4805 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1830,(R Z5717 u107 107),Z1830,Z1830⟩,⟨Z2560,(R (R Z7048 u74 74) u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3787,Z7828,(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z4958,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u104 104),Z6714,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u20 Z2686 20),Z7225,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4023 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨Z2210,Z6815,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7400,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4492,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u126 Z2390 126),Z6909,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R Z7740 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z4840 u12 12) u76 76) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1858,(R Z5759 u107 107),Z1858,Z1858⟩,⟨(R Z2610 u122 122),(R Z7078 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z4993 u107 107),Z1235,Z1235⟩,⟨(R u71 Z2022 71),(R (R Z6738 u28 28) u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7273 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,⟨(R Z1499 u125 125),Z5270,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u12 12),(R (R Z6843 u28 28) u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3034 57),(R Z7450 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4584,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1749,Z5543,Z1749,Z1749⟩,⟨(R u63 Z2420 63),Z6934,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3471,Z7641,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5657,Z1773,Z1773⟩,⟨Z2481,(R Z6987 u104 104),Z2481,Z2481⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R Z7763 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2652,(R Z7145 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,(R Z5023 u107 107),Z1361,Z1361⟩,⟨(R u57 Z2099 57),Z6761,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u56 Z2832 56),Z7320,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z663,Z4321,Z663,Z663⟩,⟨(R u96 Z1640 96),Z5424,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2321 u61 61),Z6873,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3123 u122 122),Z7501,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,(R Z7694 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R (R Z4774 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨(R u57 Z2516 57),(R Z7022 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3756,(R Z7808 u104 104),Z290⟩,⟨(R u7 Z1135 7),Z4926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,Z6337,Z1955,Z1955⟩,⟨(R u56 Z2671 56),Z7185,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z447,(R (R Z4006 u12 12) u76 76),Z447,Z447⟩,⟨Z1386,Z5214,Z1386,Z1386⟩,⟨(R Z2183 u122 122),(R Z6796 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7364,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4384,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u1 Z1674 1),Z5467,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2360 62),(R Z6892 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7548,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7722,(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R (R Z4811 u12 12) u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1835,Z5726,Z1835,Z1835⟩,⟨Z2581,(R (R Z7058 u28 28) u74 74),Z2581,Z2581⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R Z7844 u104 104),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z4964,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2706,(R Z7243 u104 104),Z2706,Z2706⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4030 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u61 61),Z5251,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2243,Z6823,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4524,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5522,Z1726,Z1726⟩,⟨Z2396,Z6918,Z2396,Z2396⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z4844 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1865 u104 104),Z5766,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2619,(R Z7089 u74 74),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4997,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u56 Z2033 56),(R Z6742 u74 74),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7283 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z635,Z4196,Z635,Z635⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5277 u107 107),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2285,(R Z6847 u28 28),Z2285,Z2285⟩,⟨(R (R Z3069 u107 107) u127 127),Z7455,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4604 u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1753,(R Z5551 u107 107),Z1753,Z1753⟩,⟨(R (R Z2448 u107 107) u127 127),Z6940,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3420,Z7614,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R Z7650 u28 28),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4737 u12 12) u76 76),Z864,Z864⟩,⟨Z1787,Z5664,Z1787,Z1787⟩,⟨Z2490,(R (R Z6996 u28 28) u104 104),Z2490,Z2490⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3725,(R Z7768 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R (R Z4877 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1927,Z5845,Z1927,Z1927⟩,⟨Z2658,(R Z7156 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z387,(R (R Z3974 u12 12) u76 76),Z387,Z387⟩,⟨Z1367,Z5031,Z1367,Z1367⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2864 117),Z7330,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z667,Z4332,Z667,Z667⟩,⟨(R u96 Z1650 96),(R Z5445 u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2334,Z6878,Z2334,Z2334⟩,⟨(R u62 Z3193 62),Z7515,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7699,(R u65 Z30 65)⟩,⟨Z958,(R (R Z4778 u12 12) u76 76),Z958,Z958⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7031,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z294,Z3761,(R Z7818 u104 104),Z294⟩,⟨(R u7 Z1143 7),Z4930,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,Z6521,Z1960,Z1960⟩,⟨(R u56 Z2677 56),(R Z7197 u104 104),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4011 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1390,Z5224,Z1390,Z1390⟩,⟨(R (R Z2188 u74 74) u122 122),Z6804,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2945 57),(R Z7378 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4395,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5475 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2367 62),(R (R Z6896 u74 74) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3323,Z7564,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7729,(R u65 Z64 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4817 u12 12) u76 76) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1842,Z5733,Z1842,Z1842⟩,⟨Z2586,(R (R Z7063 u74 74) u104 104),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z319 71),Z3830,Z7851,(R u71 Z319 71)⟩,⟨(R u20 Z1183 20),(R Z4970 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1993 7),Z6727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2716 u84 84),(R Z7251 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z599,(R (R Z4043 u12 12) u76 76),Z599,Z599⟩,⟨Z1484,Z5258,Z1484,Z1484⟩,⟨Z2248,Z6833,Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z7421,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4547,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u63 Z2404 63),(R Z6922 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3378,(R Z7593 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3672,(R (R Z7749 u28 28) u104 104),(R u20 Z157 20)⟩,⟨(R u117 Z1067 117),(R (R Z4851 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1870 u104 104),Z5774,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2634,(R Z7100 u74 74),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5004,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2041,(R Z6746 u74 74),Z2041,Z2041⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7290,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z644,Z4210,Z644,Z644⟩,⟨(R u63 Z1571 63),Z5285,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6857,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7483,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),Z4627,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,Z5560,Z1757,Z1757⟩,⟨(R (R Z2452 u107 107) u127 127),Z6953,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3427,Z7619,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R Z7673 u104 104),(R u1 Z17 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1792,Z5670,Z1792,Z1792⟩,⟨(R Z2502 u104 104),Z7001,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z268,Z3732,Z7778,Z268⟩,⟨Z1118,(R (R Z4884 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1937,Z6021,Z1937,Z1937⟩,⟨Z2662,(R (R Z7164 u74 74) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3990 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1375,Z5040,Z1375,Z1375⟩,⟨Z2147,(R Z6783 u28 28),Z2147,Z2147⟩,⟨(R u56 Z2884 56),(R Z7343 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z677,Z4342,Z677,Z677⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5452,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2345 u125 125),(R Z6884 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3207 126),Z7520,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7712,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z4801 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,Z5710,Z1826,Z1826⟩,⟨(R u121 Z2547 121),(R Z7038 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3776,(R Z7824 u104 104),Z298⟩,⟨(R u7 Z1149 7),Z4952,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u104 104),(R Z6653 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u20 Z2681 20),Z7220,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z509,(R (R (R Z4015 u12 12) u76 76) u107 107),Z509,Z509⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5228,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7387,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5483,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),(R Z6900 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z7578 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7735 u28 28),(R u65 Z71 65)⟩,⟨Z1028,(R (R Z4821 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨Z2602,(R Z7070 u74 74),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z324 71),Z3841,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4974,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2016 71),(R Z6733 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2757 117),Z7259,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z620,Z4080,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z5263,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2256,(R Z6839 u28 28),Z2256,Z2256⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7445 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z773,Z4563,Z773,Z773⟩,⟨Z1741,Z5535,Z1741,Z1741⟩,⟨(R u63 Z2411 63),Z6926,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,Z7599,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3690,(R (R Z7754 u28 28) u104 104),(R Z189 u76 76)⟩,⟨Z1079,(R (R Z4857 u12 12) u76 76),Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z5794 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2643,(R Z7112 u74 74),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),Z5010,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u56 Z2047 56),Z6751,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7297 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z650,Z4226,Z650,Z650⟩,⟨(R u96 Z1581 96),Z5292,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2299,Z6863,Z2299,Z2299⟩,⟨Z3114,Z7490,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z823 1),Z4651,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨Z2461,(R Z6966 u104 104),Z2461,Z2461⟩,⟨Z3445,(R Z7624 u104 104),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1766,(R Z5654 u107 107),Z1766,Z1766⟩,⟨(R Z2478 u64 64),Z6983,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z194,Z3708,(R (R Z7760 u28 28) u104 104),Z194⟩,⟨Z1090,(R (R Z4866 u12 12) u76 76),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5817,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,(R (R (R Z7132 u28 28) u74 74) u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z6758,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z7308,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z655,Z4248,Z655,Z655⟩,⟨(R u96 Z1637 96),Z5419,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2318 u61 61),(R Z6869 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3119 u122 122),Z7497,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z4770 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z5680,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2507,(R Z7017 u104 104),Z2507,Z2507⟩⟩,⟨⟨Z287,Z3750,(R Z7798 u104 104),Z287⟩,⟨(R Z1128 u94 94),Z4922,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1948,(R Z6273 u104 104),Z1948,Z1948⟩,⟨(R u56 Z2667 56),Z7179,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3995 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2163,Z6793,Z2163,Z2163⟩,⟨(R u56 Z2897 56),(R Z7356 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4363,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1663 1),Z5459,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2354 62),(R Z6889 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7529 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3608,Z7719,(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R (R Z4806 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,(R Z5718 u107 107),Z1831,Z1831⟩,⟨Z2566,(R Z7054 u74 74),Z2566,Z2566⟩⟩,⟨⟨(R u7 Z308 7),Z3789,Z7831,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z4959,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨Z2694,Z7232,Z2694,Z2694⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4024 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1450,Z5248,Z1450,Z1450⟩,⟨Z2212,Z6816,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7405,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4496,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1714,Z5494,Z1714,Z1714⟩,⟨(R u126 Z2391 126),Z6910,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z7585,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4841 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R Z2611 u122 122),(R Z7082 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z4994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),(R Z6739 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7274,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z629,Z4100,Z629,Z629⟩,⟨(R u62 Z1509 62),Z5271,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2279,(R Z6844 u28 28),Z2279,Z2279⟩,⟨(R u121 Z3046 121),(R Z7451 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4590 u107 107),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1750,Z5544,Z1750,Z1750⟩,⟨Z2423,(R Z6936 u28 28),Z2423,Z2423⟩,⟨Z3413,Z7609,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z7646 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1776,Z5658,Z1776,Z1776⟩,⟨Z2484,(R Z6993 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3716,(R Z7764 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1102,Z1102⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨Z2655,(R (R Z7147 u74 74) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3895 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5027 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),Z6762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7322 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z664,Z4323,Z664,Z664⟩,⟨(R u96 Z1641 96),Z5425,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2325,(R Z6874 u104 104),Z2325,Z2325⟩,⟨(R u62 Z3189 62),Z7506,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,(R Z7695 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z924 20),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1819,Z5687,Z1819,Z1819⟩,⟨(R u57 Z2521 57),Z7025,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z291,Z3757,(R Z7809 u104 104),Z291⟩,⟨(R u7 Z1137 7),Z4927,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R Z6409 u28 28),Z1956,Z1956⟩,⟨(R u56 Z2672 56),(R Z7192 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z458,(R (R Z4007 u12 12) u76 76),Z458,Z458⟩,⟨Z1387,Z5215,Z1387,Z1387⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6801 u104 104),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2936 57),Z7367,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z705,(R Z4388 u107 107),Z705,Z705⟩,⟨(R u1 Z1675 1),Z5468,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2362 62),(R Z6893 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,(R Z7557 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7723 u104 104),(R u1 Z43 1)⟩,⟨(R u20 Z983 20),(R (R Z4814 u12 12) u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1836,Z5727,Z1836,Z1836⟩,⟨Z2582,(R Z7059 u74 74),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R Z7845 u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z4967,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2713 u120 120),(R Z7248 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4031 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u61 61),Z5252,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2244,Z6825,Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7416,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4526,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5524,Z1729,Z1729⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R Z7746 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R Z4847 u12 12) u76 76),Z1060,Z1060⟩,⟨(R Z1866 u104 104),Z5768,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2620,(R (R Z7090 u74 74) u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5000,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2035,(R (R Z6743 u74 74) u104 104),Z2035,Z2035⟩,⟨Z2772,(R Z7284 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z637,Z4200,Z637,Z637⟩,⟨Z1553,(R Z5278 u107 107),Z1553,Z1553⟩,⟨(R Z2289 u107 107),Z6850,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3071,Z7476,Z3071,Z3071⟩⟩,⟨⟨Z799,(R Z4614 u107 107),Z799,Z799⟩,⟨Z1754,(R Z5552 u107 107),Z1754,Z1754⟩,⟨(R Z2449 u107 107),Z6942,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,Z7615,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7654,(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R (R Z4739 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨Z2493,(R Z6998 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3726,Z7770,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z4878 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨Z2659,(R (R Z7158 u74 74) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3976 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5034,Z1369,Z1369⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7332,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z669,(R Z4334 u107 107),Z669,Z669⟩,⟨(R u96 Z1651 96),Z5446,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2336,Z6879,Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7516,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7705,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z4779 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z5696,Z1823,Z1823⟩,⟨(R u121 Z2541 121),Z7032,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3762,Z7820,Z295⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z6557 u28 28),Z1968,Z1968⟩,⟨(R u56 Z2678 56),Z7209,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4012 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1391,Z5225,Z1391,Z1391⟩,⟨Z2193,Z6806,Z2193,Z2193⟩,⟨(R u57 Z2946 57),Z7380,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5479 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2368 62),(R Z6897 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7730,(R u65 Z65 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4818 u12 12) u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1844,Z5736,Z1844,Z1844⟩,⟨Z2596,(R Z7064 u74 74),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4971,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1995 7),Z6729,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7252 u28 28) u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z602,(R (R Z4044 u12 12) u76 76),Z602,Z602⟩,⟨Z1485,Z5260,Z1485,Z1485⟩,⟨Z2250,Z6835,Z2250,Z2250⟩,⟨(R u57 Z3021 57),Z7428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4548,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,Z5532,Z1738,Z1738⟩,⟨(R u63 Z2407 63),Z6923,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3675,(R Z7750 u28 28),(R u20 Z160 20)⟩,⟨Z1070,(R (R Z4852 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨Z2635,(R Z7101 u74 74),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5005,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2042 56),(R Z6747 u74 74),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2789 62),Z7293,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z646,Z4211,Z646,Z646⟩,⟨(R u63 Z1572 63),Z5286,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6858 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7484,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z811,Z4628,Z811,Z811⟩,⟨Z1758,Z5561,Z1758,Z1758⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3430,Z7620,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,Z7676,(R u1 Z18 1)⟩,⟨(R u90 Z907 90),(R (R Z4744 u12 12) u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1794,(R Z5672 u107 107),Z1794,Z1794⟩,⟨Z2503,Z7003,Z2503,Z2503⟩⟩,⟨⟨Z269,Z3733,(R Z7782 u104 104),Z269⟩,⟨Z1121,(R (R Z4887 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1939,(R (R Z6149 u74 74) u104 104),Z1939,Z1939⟩,⟨Z2663,(R (R Z7165 u74 74) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3991 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨Z2151,Z6786,Z2151,Z2151⟩,⟨(R u56 Z2885 56),Z7346,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z680,Z4344,Z680,Z680⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5454,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2346 u125 125),(R Z6885 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7522 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7713 u104 104),Z35⟩,⟨Z969,(R (R Z4802 u12 12) u76 76),Z969,Z969⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨(R u121 Z2548 121),(R Z7045 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3778,(R Z7825 u104 104),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z4954,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u104 104),(R Z6677 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2683 56),Z7221,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z512,(R (R Z4018 u12 12) u76 76),Z512,Z512⟩,⟨(R u90 Z1424 90),Z5229,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2204,Z6812,Z2204,Z2204⟩,⟨(R u121 Z2956 121),(R Z7389 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4415,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2384 126),Z6901,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z7581,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3645,(R (R Z7736 u28 28) u104 104),(R Z87 u74 74)⟩,⟨Z1044,(R (R Z4824 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1852,(R Z5753 u107 107),Z1852,Z1852⟩,⟨Z2605,(R Z7073 u74 74),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1210 96),Z4977,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2018 71),(R Z6734 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2758 117),Z7262,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z5266,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2259,(R Z6840 u28 28),Z2259,Z2259⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7446 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4564,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1743,Z5536,Z1743,Z1743⟩,⟨Z2412,Z6928,Z2412,Z2412⟩,⟨Z3386,Z7605,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3691,(R Z7756 u28 28),(R Z190 u84 84)⟩,⟨Z1082,(R (R (R Z4859 u12 12) u76 76) u107 107),Z1082,Z1082⟩,⟨(R Z1897 u53 53),(R Z5796 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2644,(R Z7122 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5013,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u56 Z2049 56),Z6753,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7298,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z651,Z4227,Z651,Z651⟩,⟨(R u96 Z1582 96),Z5293,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2308,(R Z6864 u104 104),Z2308,Z2308⟩,⟨Z3115,(R Z7491 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z825 1),Z4652,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5570,Z1762,Z1762⟩,⟨Z2463,Z6969,Z2463,Z2463⟩,⟨Z3446,(R Z7625 u104 104),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7636,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4676,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5655,Z1767,Z1767⟩,⟨(R Z2479 u64 64),Z6985,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,(R (R Z7761 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z5818,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,(R (R Z7134 u28 28) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z5021 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2089 57),(R Z6759 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z7309,Z2825,Z2825⟩⟩,⟨⟨Z657,Z4315,Z657,Z657⟩,⟨(R u96 Z1638 96),Z5421,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2319 u61 61),Z6871,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3120 u122 122),Z7498,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7692 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4772 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1816 u107 107),Z5681,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2509 57),Z7018,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3753,Z7799,Z288⟩,⟨Z1129,Z4923,Z1129,Z1129⟩,⟨Z1949,Z6281,Z1949,Z1949⟩,⟨Z2668,Z7182,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3996 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5212,Z1384,Z1384⟩,⟨Z2164,Z6794,Z2164,Z2164⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z7357 u28 28) u104 104),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4364,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2356 62),(R Z6890 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3302 126),Z7533,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,Z7720,(R u1 Z40 1)⟩,⟨(R u20 Z977 20),(R (R Z4807 u12 12) u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1833,(R Z5719 u107 107),Z1833,Z1833⟩,⟨Z2570,(R Z7055 u74 74),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),Z3792,(R Z7834 u104 104),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z4960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z6717,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2695,Z7241,Z2695,Z2695⟩⟩,⟨⟨Z519,(R (R Z4026 u12 12) u76 76),Z519,Z519⟩,⟨Z1461,(R Z5249 u107 107),Z1461,Z1461⟩,⟨Z2215,Z6818,Z2215,Z2215⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7409,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4516,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R u126 Z2393 126),Z6911,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z4842 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1860,Z5762,Z1860,Z1860⟩,⟨(R Z2612 u122 122),(R Z7084 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z4995,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2031,(R Z6740 u74 74),Z2031,Z2031⟩,⟨(R (R u117 Z2769 117) u125 125),Z7276,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,⟨(R u62 Z1510 62),Z5272,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,(R Z6845 u28 28),Z2280,Z2280⟩,⟨(R u121 Z3048 121),(R Z7452 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u96 Z787 96),(R Z4595 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1751,Z5546,Z1751,Z1751⟩,⟨Z2429,Z6937,Z2429,Z2429⟩,⟨Z3415,Z7612,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3473,(R (R Z7647 u28 28) u104 104),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4734 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,Z5661,Z1777,Z1777⟩,⟨Z2486,(R Z6994 u28 28),Z2486,Z2486⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3719,(R Z7766 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1103,Z1103⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨Z2656,(R (R Z7153 u74 74) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z3914,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5029,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7325,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z665,Z4324,Z665,Z665⟩,⟨(R u96 Z1642 96),Z5443,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2330,(R Z6875 u104 104),Z2330,Z2330⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7696 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R (R Z4776 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,Z5688,Z1820,Z1820⟩,⟨(R u57 Z2522 57),(R Z7027 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z292,Z3759,(R Z7810 u104 104),Z292⟩,⟨(R u7 Z1139 7),(R Z4928 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6425,Z1957,Z1957⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7195,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4008 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨(R (R Z2186 u74 74) u122 122),Z6802,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2939 57),Z7370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4392,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2364 62),(R Z6894 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3319,(R Z7559 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7727,(R u1 Z44 1)⟩,⟨(R u20 Z986 20),(R (R Z4815 u12 12) u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,⟨Z2584,(R Z7061 u74 74),Z2584,Z2584⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R Z7846 u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z4968,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7249 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4032 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1472 u61 61),Z5253,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,Z6827,Z2245,Z2245⟩,⟨Z3018,Z7417,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),Z4528,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z5525,Z1732,Z1732⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3666,(R Z7747 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z4849 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1867 u104 104),Z5769,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2623,(R Z7096 u74 74),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5002,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u56 Z2036 56),(R Z6744 u74 74),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7285 u104 104),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z638,Z4205,Z638,Z638⟩,⟨(R u63 Z1566 63),(R Z5279 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6852,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3092 u64 64),(R Z7479 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u96 Z800 96),Z4624,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1755,(R Z5553 u107 107),Z1755,Z1755⟩,⟨(R (R Z2450 u107 107) u127 127),Z6948,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3424,Z7616,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7661,(R u1 Z15 1)⟩,⟨(R u90 Z895 90),(R (R Z4740 u12 12) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1790,Z5666,Z1790,Z1790⟩,⟨Z2499,(R Z6999 u28 28),Z2499,Z2499⟩⟩,⟨⟨Z247,Z3727,Z7776,Z247⟩,⟨Z1114,(R (R Z4881 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1931,Z5961,Z1931,Z1931⟩,⟨Z2660,(R Z7162 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3982 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5036,Z1372,Z1372⟩,⟨(R Z2131 u107 107),Z6780,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u56 Z2879 56),(R Z7333 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z670,(R Z4336 u107 107),Z670,Z670⟩,⟨(R u96 Z1652 96),Z5447,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2342 u125 125),Z6881,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3201 126),Z7518,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7706,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4782 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u121 Z2542 121),Z7034,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3763,Z7822,Z296⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,(R Z6581 u104 104),Z1969,Z1969⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7210 u104 104),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z493,(R (R (R Z4013 u12 12) u76 76) u107 107),Z493,Z493⟩,⟨Z1392,(R Z5226 u107 107),Z1392,Z1392⟩,⟨Z2194,Z6807,Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z7383 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4399,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5481,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),(R Z6898 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7733 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4819 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1846,Z5738,Z1846,Z1846⟩,⟨Z2598,(R Z7068 u74 74),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4972,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1996 7),(R Z6731 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7254 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨Z2253,Z6836,Z2253,Z2253⟩,⟨(R u57 Z3022 57),Z7437,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,(R Z4556 u107 107),Z758,Z758⟩,⟨Z1739,(R Z5533 u107 107),Z1739,Z1739⟩,⟨Z2408,Z6924,Z2408,Z2408⟩,⟨Z3382,(R Z7595 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z7751 u28 28),(R Z163 u12 12)⟩,⟨Z1076,(R (R Z4853 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1876,(R Z5790 u107 107),Z1876,Z1876⟩,⟨Z2640,(R (R Z7102 u74 74) u104 104),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5006,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2044 56),Z6749,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2790 62),Z7294,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z647,Z4215,Z647,Z647⟩,⟨(R Z1574 u32 32),Z5287,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2294 u76 76),Z6859,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3105,Z7486,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5564,Z1759,Z1759⟩,⟨Z2454,Z6964,Z2454,Z2454⟩,⟨Z3441,Z7621,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7683,(R u65 Z19 65)⟩,⟨(R u90 Z908 90),(R (R Z4745 u12 12) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1797,(R Z5673 u107 107),Z1797,Z1797⟩,⟨(R Z2504 u104 104),Z7009,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z270,Z3735,Z7785,Z270⟩,⟨(R Z1124 u94 94),(R (R Z4889 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1940,(R Z6157 u74 74),Z1940,Z1940⟩,⟨Z2664,(R Z7168 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3992 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5045,Z1377,Z1377⟩,⟨Z2157,Z6787,Z2157,Z2157⟩,⟨(R u56 Z2888 56),Z7347,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z682,Z4347,Z682,Z682⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5456,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2347 u125 125),(R Z6886 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u63 Z3231 63),(R Z7524 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7714,(R u1 Z36 1)⟩,⟨(R u20 Z971 20),(R (R Z4803 u12 12) u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7046 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3782,(R Z7826 u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z4955,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u104 104),(R Z6685 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7222 u104 104),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4020 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 Z1427 96),Z5230,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2207,(R Z6813 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z7392,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4416,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5488,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),Z6902,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7738 u28 28),Z88⟩,⟨(R Z1046 u53 53),(R (R Z4838 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1853,(R Z5754 u107 107),Z1853,Z1853⟩,⟨(R Z2607 u122 122),(R Z7076 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),Z4991,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2019 71),(R Z6735 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2761 117),Z7265,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z623,Z4092,Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5268 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2264 u12 12),(R Z6841 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z3032 57),(R Z7447 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4568,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,Z5537,Z1744,Z1744⟩,⟨(R u63 Z2413 63),Z6932,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,Z7606,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3692,(R Z7757 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1084,(R (R Z4861 u12 12) u76 76),Z1084,Z1084⟩,⟨Z1899,(R Z5797 u107 107),Z1899,Z1899⟩,⟨Z2645,(R (R Z7123 u74 74) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5014,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u56 Z2050 56),(R Z6754 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7300,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z652,Z4231,Z652,Z652⟩,⟨Z1590,Z5296,Z1590,Z1590⟩,⟨Z2310,Z6865,Z2310,Z2310⟩,⟨Z3116,Z7494,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z830 1),Z4656,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨Z2472,Z6974,Z2472,Z2472⟩,⟨Z3447,Z7627,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7637,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4687,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z5656,Z1770,Z1770⟩,⟨(R Z2480 u64 64),Z6986,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1099,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1099,Z1099⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2651,(R Z7139 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5022 u107 107),Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z6760,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7314,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z658,Z4316,Z658,Z658⟩,⟨(R u96 Z1639 96),Z5423,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2320 u61 61),Z6872,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3121 u122 122),Z7499,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7693 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z919 20),(R (R Z4773 u12 12) u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1817 u107 107),Z5682,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2515 57),Z7020,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3754,Z7801,Z289⟩,⟨(R u7 Z1132 7),Z4925,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1950,(R Z6329 u104 104),Z1950,Z1950⟩,⟨(R u20 Z2670 20),(R Z7183 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4002 u12 12) u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1385,(R Z5213 u107 107),Z1385,Z1385⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7359 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4380,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),(R (R Z6891 u28 28) u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7547 u104 104),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,Z7721,(R u1 Z41 1)⟩,⟨(R u20 Z980 20),(R (R Z4808 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1834,Z5725,Z1834,Z1834⟩,⟨Z2576,(R Z7056 u74 74),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R Z7843 u104 104),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z4961,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z6718,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2700,Z7242,Z2700,Z2700⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4028 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1464,Z5250,Z1464,Z1464⟩,⟨Z2242,(R Z6819 u28 28),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7412,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4518 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨(R u126 Z2394 126),(R Z6912 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z4843 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1864,Z5763,Z1864,Z1864⟩,⟨Z2613,(R Z7088 u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4996,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2032,(R Z6741 u74 74),Z2032,Z2032⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7278 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,⟨(R u62 Z1520 62),Z5275,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,(R Z6846 u28 28),Z2282,Z2282⟩,⟨(R u121 Z3059 121),Z7454,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4602 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1752,Z5549,Z1752,Z1752⟩,⟨Z2431,Z6939,Z2431,Z2431⟩,⟨Z3417,(R Z7613 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R Z7649 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4736 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R Z5663 u107 107),Z1779,Z1779⟩,⟨Z2487,(R Z6995 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3722,(R Z7767 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z4876 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨Z2657,(R Z7154 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R Z386 u104 104),Z3915,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1365 u28 28),Z5030,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6769 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2863 117),Z7326,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z666,Z4328,Z666,Z666⟩,⟨(R u96 Z1649 96),Z5444,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,(R Z6876 u104 104),Z2332,Z2332⟩,⟨(R u62 Z3192 62),Z7513,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7698,(R u65 Z29 65)⟩,⟨Z943,(R (R Z4777 u12 12) u76 76),Z943,Z943⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨(R u121 Z2535 121),(R Z7028 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3760,Z7813,Z293⟩,⟨(R u7 Z1141 7),Z4929,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,Z6437,Z1959,Z1959⟩,⟨(R u20 Z2675 20),Z7196,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4010 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨(R (R Z2187 u74 74) u122 122),Z6803,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2940 57),Z7377,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4393,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5474 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2365 62),(R Z6895 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3321,Z7562,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7728,(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R (R Z4816 u12 12) u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1838,Z5732,Z1838,Z1838⟩,⟨Z2585,(R Z7062 u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z318 71),Z3829,Z7849,(R u71 Z318 71)⟩,⟨Z1182,Z4969,Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R Z6726 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7250 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4042 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1473 u61 61),Z5256,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2247,(R Z6829 u28 28),Z2247,Z2247⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7418 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),Z4532,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5526,Z1734,Z1734⟩,⟨Z2403,Z6921,Z2403,Z2403⟩,⟨Z3376,(R (R Z7592 u28 28) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R Z7748 u28 28),Z141⟩,⟨(R u117 Z1064 117),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1869 u104 104),Z5772,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2632,(R (R Z7097 u28 28) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5003 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2038 56),(R Z6745 u74 74),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7288,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z641,Z4207,Z641,Z641⟩,⟨(R u63 Z1569 63),(R Z5283 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6856,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7481 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4625,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1756,Z5559,Z1756,Z1756⟩,⟨(R Z2451 u127 127),Z6950,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,(R Z7618 u104 104),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7667,(R u1 Z16 1)⟩,⟨Z897,(R (R Z4741 u12 12) u76 76),Z897,Z897⟩,⟨Z1791,Z5667,Z1791,Z1791⟩,⟨(R Z2501 u104 104),(R Z7000 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z267,Z3729,(R Z7777 u104 104),Z267⟩,⟨Z1115,(R (R Z4883 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1935,Z6005,Z1935,Z1935⟩,⟨Z2661,(R (R Z7163 u74 74) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3984 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5037,Z1373,Z1373⟩,⟨Z2136,Z6782,Z2136,Z2136⟩,⟨(R u56 Z2881 56),Z7337,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z676,Z4340,Z676,Z676⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5448,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2344 u125 125),Z6883,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3202 126),Z7519,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7707 u104 104),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z4799 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,Z5709,Z1825,Z1825⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7037 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z297,Z3775,(R Z7823 u104 104),Z297⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u104 104),(R Z6633 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2680,(R Z7217 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z506,(R (R (R Z4014 u12 12) u76 76) u107 107),Z506,Z506⟩,⟨Z1393,Z5227,Z1393,Z1393⟩,⟨Z2196,(R Z6808 u28 28),Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u61 61),Z7386,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z719 7),Z4400,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),(R Z6899 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,Z7572,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7734 u28 28),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4820 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1847,Z5741,Z1847,Z1847⟩,⟨Z2599,(R Z7069 u74 74),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z322 71),Z3835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1198 56),Z4973,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u7 Z1997 7),(R Z6732 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2749 117),(R Z7256 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z615,Z4068,Z615,Z615⟩,⟨Z1490,Z5262,Z1490,Z1490⟩,⟨Z2254,Z6837,Z2254,Z2254⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7438,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z762,Z4560,Z762,Z762⟩,⟨Z1740,Z5534,Z1740,Z1740⟩,⟨(R u63 Z2409 63),Z6925,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3689,(R Z7753 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4854 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1893,(R Z5791 u107 107),Z1893,Z1893⟩,⟨Z2642,(R Z7105 u74 74),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5007,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2046 56),Z6750,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z2792 62),Z7295,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z649,Z4223,Z649,Z649⟩,⟨(R u96 Z1580 96),Z5290,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2295,Z6861,Z2295,Z2295⟩,⟨Z3107,Z7489,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5566,Z1760,Z1760⟩,⟨Z2459,Z6965,Z2459,Z2459⟩,⟨Z3443,(R Z7623 u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4746 u12 12) u76 76),Z909,Z909⟩,⟨(R Z1813 u107 107),(R Z5674 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2505 u104 104),Z7010,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z271,Z3737,Z7786,Z271⟩,⟨(R Z1126 u94 94),(R (R Z4892 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1942,(R Z6213 u104 104),Z1942,Z1942⟩,⟨Z2665,Z7173,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3993 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5208,Z1378,Z1378⟩,⟨Z2159,Z6789,Z2159,Z2159⟩,⟨(R u56 Z2890 56),(R Z7354 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5457,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2348,(R Z6887 u74 74),Z2348,Z2348⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7525 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,Z7716,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1829,Z5715,Z1829,Z1829⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7047 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3784,Z7827,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z4956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,(R Z6713 u74 74),Z1975,Z1975⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7224,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4022 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5233,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2209,Z6814,Z2209,Z2209⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4476,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨(R u126 Z2388 126),(R Z6907 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,(R Z7583 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z4839 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1854,(R Z5755 u107 107),Z1854,Z1854⟩,⟨(R Z2608 u122 122),(R (R Z7077 u74 74) u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4992,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z6737 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2764 117),(R Z7267 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z625,Z4094,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5269,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2267 u12 12),(R Z6842 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3033 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z782 u32 32),Z4583,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1746,(R Z5542 u107 107),Z1746,Z1746⟩,⟨(R u63 Z2415 63),Z6933,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,(R Z7607 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3696,(R Z7758 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1086,(R (R Z4862 u12 12) u76 76),Z1086,Z1086⟩,⟨(R u117 Z1900 117),(R Z5800 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2646,(R (R Z7130 u28 28) u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5015,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2052,Z6756,Z2052,Z2052⟩,⟨(R u126 Z2815 126),Z7301,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z653,Z4233,Z653,Z653⟩,⟨Z1591,Z5298,Z1591,Z1591⟩,⟨Z2313,Z6866,Z2313,Z2313⟩,⟨Z3117,Z7495,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z840 65),Z4665,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5575,Z1764,Z1764⟩,⟨(R Z2475 u64 64),Z6976,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,Z7628,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39178 ok39178)
