import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s20115 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105560632983576) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 918839882871832640) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 8781415872393642328084) (lf 16040714439) (lf 16040714439)) (lf 3211601)) (node (node (lf 1400971) (lf 8043645201829859950636) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 7517028424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 139652608147614) (lf 91270471270436) (lf 139652608147614) (lf 139652608147614)) (lf 3539327)) (node (node (lf 1220629) (lf 98962892193844) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 123152819339360) (lf 69823350956063) (lf 69823350956063)) (lf 202317723467824) (lf 1053942377691824182)) (node (node (lf 2214846487) (lf 1008906378532274230) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 7674512144379207122956) (lf 47834058006599) (lf 47834058006599)) (lf 3391773) (lf 119856096378970))) (node (node (node (lf 1335443) (lf 116554004594712) (lf 1335443) (lf 1335443)) (node (lf 129204361715875) (lf 981890278594658368) (lf 129204361715875) (lf 129204361715875)) (node (lf 123159329751184) (lf 7305604289999667413014) (lf 123159329751184) (lf 123159329751184)) (lf 3375457)) (node (node (lf 1302673) (lf 954857684774584364) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 981901273039814740) (lf 12550856883) (lf 12550856883)) (node (lf 6913024067) (lf 130853024677926) (lf 6913024067) (lf 6913024067)) (lf 123154362794008)) (node (node (lf 954862087049461892) (lf 98962892308532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9371810785588751483038) (lf 936836691275677728) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523800663) (lf 105557948629003)) (node (node (lf 6509830175) (lf 1144014369366769718) (lf 6509830175) (lf 6509830175)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 3457325) (lf 918828887084204056))) (node (node (node (lf 11074084997) (lf 119854284357656) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 112156897542216) (lf 11611234469) (lf 11611234469)) (node (lf 1531287650685304900) (lf 7453367393773962166294) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3457383)) (node (node (lf 5435957261) (lf 1008900881242652716) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 116555749556308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630363545429098570) (lf 114362363281476) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567328710700)) (node (node (lf 100066162565254) (lf 1144013269855158324) (lf 100066162565254) (lf 100066162565254)) (node (lf 5033730115) (lf 7305541231908302716936) (lf 5033730115) (lf 5033730115)) (lf 3318163) (lf 9060401224)) (node (node (lf 2617548835) (lf 102261427077178) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 107761535320076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3440955) (lf 98962892029976))) (node (node (node (lf 1368199) (lf 7822230229749414133804) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 128649974693960) (lf 7449468967) (lf 7449468967)) (node (lf 190221619183642) (lf 108861986488346) (lf 190221619183642) (lf 190221619183642)) (lf 3449251)) (node (node (lf 14027202705) (lf 7822257255745224917044) (lf 14027202705) (lf 14027202705)) (node (lf 12819325083) (lf 7517012054) (lf 12819325083) (lf 12819325083)) (lf 69826572574799) (lf 954862082686615563)) (node (node (lf 120409073868947) (lf 864791190858891318) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 96766150443016) (lf 46734412161093) (lf 46734412161093)) (lf 3326221) (lf 116554004594699)) (node (node (lf 55528894275589) (lf 1008908577824047162) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713499443340) (lf 7305604288900155785236) (lf 112713499443340) (lf 112713499443340)) (lf 3178821) (lf 954865381221548056)))) (node (node (node (node (lf 548899) (lf 5771952152) (lf 548899) (lf 548899)) (node (lf 1368201) (lf 8265096213702441074752) (lf 1368201) (lf 1368201)) (node (lf 53331750395977) (lf 107762072190996) (lf 53331750395977) (lf 53331750395977)) (lf 3391829)) (node (node (lf 81000834017446539126980612) (lf 94563771940908) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460881) (lf 139646433361992) (lf 12953460881) (lf 12953460881)) (node (lf 23623114784) (lf 107763145932836) (lf 23623114784) (lf 23623114784)) (lf 98965375057944)) (node (node (lf 3556974613) (lf 7822338320538517733428) (lf 3556974613) (lf 3556974613)) (node (lf 106115691372719) (lf 7517028452) (lf 106115691372719) (lf 106115691372719)) (lf 811091) (lf 102263910105146)) (node (node (lf 4228112407) (lf 1144014369366655030) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 6493929530858903093260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3277089) (lf 123152013983751))) (node (node (node (lf 1089541) (lf 1053958868151468056) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810634) (lf 1008911876493148224) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107603027) (lf 6493992586751244533782) (lf 6107603027) (lf 6107603027)) (lf 3490145)) (node (node (lf 1433739) (lf 954857685848326188) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 116555749441620) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 128658095751330) (lf 7231979454286396899370) (lf 128658095751330) (lf 128658095751330)) (lf 9060532248)) (node (node (lf 30238247673875) (lf 981883681524891700) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356162593) (lf 13959602256) (lf 35738356162593) (lf 35738356162593)) (lf 7986667575) (lf 981890277923356683)) (node (node (lf 6510092321) (lf 864793387868880954) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 7010483400919983849484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3375413) (lf 1008900880973791256))) (node (node (node (lf 13221601413) (lf 1053965465221333016) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 116554004594760) (lf 11879686285) (lf 11879686285)) (node (lf 14295916741) (lf 6272613645666841002010) (lf 14295916741) (lf 14295916741)) (lf 3285391)) (node (node (lf 3288604689) (lf 1053936877919060012) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1144030862041202772) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407411765419) (lf 114362765934666) (lf 131407411765419) (lf 131407411765419)) (lf 94563771711499)) (node (node (lf 18143619768329) (lf 7822257256844736544822) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 82472499068936) (lf 13624713411) (lf 13624713411)) (lf 3514795) (lf 123154362794056)) (node (node (lf 12013838499) (lf 7822338323837052616762) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 130851279847436) (lf 42336231399437) (lf 42336231399437)) (lf 3211583) (lf 837769590141796376))) (node (node (node (lf 79791760533807327459983364) (lf 819749695013699628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 119853613269064) (lf 16040468655) (lf 16040468655)) (node (lf 14698504347) (lf 7674737332057157451802) (lf 14698504347) (lf 14698504347)) (lf 3391869)) (node (node (lf 3422724115) (lf 7822284277342989189172) (lf 3422724115) (lf 3422724115)) (node (lf 1581243) (lf 1008926170144309338) (lf 1581243) (lf 1581243)) (lf 140203773485231) (lf 1008905281906409524)) (node (node (lf 981886983751221386) (lf 100062403821622) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042021381) (lf 114358336749576) (lf 55531042021381) (lf 55531042021381)) (lf 3260687) (lf 1008922871206674443)) (node (node (lf 12148121765) (lf 1144016568390025274) (lf 12148121765) (lf 12148121765)) (node (lf 7449747535) (lf 7010483405318030360596) (lf 7449747535) (lf 7449747535)) (lf 3162439) (lf 102261426962456)))) (node (node (node (node (lf 1204357) (lf 6845693976) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 954868681635692608) (lf 1450121) (lf 1450121)) (node (lf 101553310987325458780586000) (lf 130851816718356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3539285)) (node (node (lf 774698310208405636) (lf 94564845682732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 8634031101774372962380) (lf 3959857203) (lf 3959857203)) (node (lf 1843361) (lf 7231979450987862016036) (lf 1843361) (lf 1843361)) (lf 105557411430411)) (node (node (lf 3556941829) (lf 8265096207105371308084) (lf 3556941829) (lf 3556941829)) (node (lf 105015911309471) (lf 139646433362020) (lf 105015911309471) (lf 105015911309471)) (lf 1859795) (lf 981886979388424203)) (node (node (lf 1319071) (lf 9371927874227233570870) (lf 1319071) (lf 1319071)) (node (lf 13826056326) (lf 7453160222693544607756) (lf 13826056326) (lf 13826056326)) (lf 3162407) (lf 123152819290123))) (node (node (node (lf 4630585349) (lf 123151745466392) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1053947873035321408) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 93468555034646) (lf 6107586579) (lf 6107586579)) (lf 3391845)) (node (node (lf 1695879) (lf 981879282807259180) (lf 1695879) (lf 1695879)) (node (lf 12148170917) (lf 8634058127770183745620) (lf 12148170917) (lf 12148170917)) (node (lf 1603345245796859940) (lf 108863462883376) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 810742494416699403)) (node (node (lf 47832447049751) (lf 9371927873127721943092) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926222913568) (lf 1071971068376105040) (lf 175926222913568) (lf 175926222913568)) (lf 1720444884563640382) (lf 112155286896647)) (node (node (lf 123708011454609) (lf 864793389747929146) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206509478091) (lf 90169349013516) (lf 129206509478091) (lf 129206509478091)) (lf 3506485) (lf 819754091852234776))) (node (node (node (lf 7231862348606289805445) (lf 128649974808600) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 116555078336584) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 7305631313796454940698) (lf 117112082825364) (lf 117112082825364)) (lf 3457393)) (node (node (lf 10805715085) (lf 7822239241346715402292) (lf 10805715085) (lf 10805715085)) (node (lf 104465886920854) (lf 1008926169741606998) (lf 104465886920854) (lf 104465886920854)) (node (lf 130857655943338) (lf 7674737351848366751806) (lf 130857655943338) (lf 130857655943338)) (lf 94565516541963)) (node (node (lf 1261025489527685128) (lf 837769593094619190) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161600707) (lf 87970057289736) (lf 14161600707) (lf 14161600707)) (lf 3211529) (lf 9328967752)) (node (node (lf 15235080355) (lf 8265096210403906191418) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 7674737324360576057356) (lf 114912724082885) (lf 114912724082885)) (lf 3350935) (lf 100061329932312))) (node (node (node (lf 79174032212100) (lf 819749697698054188) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 123152013983816) (lf 12819226791) (lf 12819226791)) (node (lf 17114603727) (lf 7231916398394055458848) (lf 17114603727) (lf 17114603727)) (lf 3506557)) (node (node (lf 10403094675) (lf 864790092018352180) (lf 10403094675) (lf 10403094675)) (node (lf 1581229) (lf 1053962166686482522) (lf 1581229) (lf 1581229)) (lf 1144045712696787118) (lf 837769590141796363)) (node (node (lf 2214764557) (lf 918834386253217846) (lf 2214764557) (lf 2214764557)) (node (lf 116561924366530) (lf 7674701293364533772296) (lf 116561924366530) (lf 116561924366530)) (lf 3227927) (lf 116555749425163)) (node (node (lf 30239724199971) (lf 105558888218688) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448523) (lf 6493992585651732906004) (lf 14027448523) (lf 14027448523)) (lf 3424585) (lf 918839882200645656)))) (node (node (node (node (lf 1597575) (lf 954875276826345496) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 105559827857472) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159329751244) (lf 7674755343157132083220) (lf 123159329751244) (lf 123159329751244)) (lf 3490135)) (node (node (lf 918828891447050372) (lf 918828887755554860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 1053954470105088076) (lf 12282405043) (lf 12282405043)) (node (lf 6913040483) (lf 107763280150566) (lf 6913040483) (lf 6913040483)) (lf 116553869885451)) (node (node (lf 117110136283269) (lf 954862084565925940) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551833759) (lf 936831193717538838) (lf 140200551833759) (lf 140200551833759)) (lf 958565) (lf 1053944576715079738)) (node (node (lf 12819095703) (lf 1008906379606097974) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 6272586616372495335436) (lf 44535120437257) (lf 44535120437257)) (lf 3162411) (lf 139647305891952))) (node (node (node (lf 2483200005) (lf 139646433148952) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458380) (lf 1144019866924924992) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 108861718052886) (lf 14698569923) (lf 14698569923)) (lf 3539301)) (node (node (lf 7600842271574581133446) (lf 1144008871808516140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1008922871609426004) (lf 1499191) (lf 1499191)) (node (lf 13208400242012121219142) (lf 108864402407486) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 864785690750451723)) (node (node (lf 100615985488019) (lf 1053941275965554740) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460897) (lf 6051162634893771505672) (lf 12953460897) (lf 12953460897)) (lf 3162371) (lf 116553870278663)) (node (node (lf 1008911880453079184) (lf 102260353335354) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314768067) (lf 7305676342096147333132) (lf 129207314768067) (lf 129207314768067)) (lf 3424567) (lf 98961818288152))) (node (node (node (lf 319495) (lf 139646433280024) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 119852807929928) (lf 3154468903) (lf 3154468903)) (node (lf 1843413) (lf 91269800181786) (lf 1843413) (lf 1843413)) (lf 3424627)) (node (node (lf 11879456905) (lf 8633895980591412068404) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629402) (lf 123152013983830) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 62129856929895) (lf 864790088797028363)) (node (node (lf 50031738740763) (lf 864791189785149494) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 90169080578056) (lf 1613893) (lf 1613893)) (lf 3178765) (lf 954875280517398604)) (node (node (lf 1351717) (lf 1008908577555529786) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 6272586620770541846548) (lf 114362968260804) (lf 114362968260804)) (lf 3506497) (lf 100063074762776))) (node (node (node (lf 352267) (lf 864785691287486508) (lf 352267) (lf 352267)) (node (lf 62126769446959) (lf 128649974808648) (lf 62126769446959) (lf 62126769446959)) (node (lf 139653010899150) (lf 111061412429856) (lf 139653010899150) (lf 139653010899150)) (lf 3408255)) (node (node (lf 12013723795) (lf 98961818452020) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 1053965465221365856) (lf 35738356244535) (lf 35738356244535)) (lf 202317723713616) (lf 100064886964278)) (node (node (lf 156132396138508) (lf 954863183406465078) (lf 156132396138508) (lf 156132396138508)) (node (lf 954875284410613892) (lf 7010429357724455305228) (lf 954875284410613892) (lf 954875284410613892)) (lf 3424537) (lf 123151745466379)) (node (node (lf 12282290339) (lf 105559961960512) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 6494019607249497178132) (lf 13893198023) (lf 13893198023)) (lf 3244363) (lf 1008911876090232856))))) (node (node (node (node (node (lf 286725) (lf 1144019866924613656) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 918839883811356736) (lf 1368229) (lf 1368229)) (node (lf 1958095) (lf 96766955749396) (lf 1958095) (lf 1958095)) (lf 3244369)) (node (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 139646433280072) (lf 11879702701) (lf 11879702701)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 9059893259)) (node (node (lf 29138736029715) (lf 1053941275965325364) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823216705591) (lf 1144037459110969440) (lf 69823216705591) (lf 69823216705591)) (lf 958547) (lf 100064618741814)) (node (node (lf 4228128799) (lf 100062269718582) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 5682272791614206427148) (lf 56630151028807) (lf 56630151028807)) (lf 3440925) (lf 1053962168901124186))) (node (node (node (lf 1597587) (lf 981901273039798296) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 981890278728876096) (lf 129205167022243) (lf 129205167022243)) (node (lf 123159329734800) (lf 87970996813846) (lf 123159329734800) (lf 123159329734800)) (lf 3408225)) (node (node (lf 1433745) (lf 8043735273822407524396) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1008922871206690900) (lf 12282388643) (lf 12282388643)) (node (lf 6913024035) (lf 96768432144426) (lf 6913024035) (lf 6913024035)) (lf 123151744958475)) (node (node (lf 954862087049461892) (lf 1053941275965440052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9371810785588483047582) (lf 11141029926) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8523800631) (lf 954868679756480523)) (node (node (lf 4362346521) (lf 100063075156022) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 7674539165976971395084) (lf 50033081294923) (lf 50033081294923)) (lf 3506477) (lf 954857684640038936))) (node (node (node (lf 13221568645) (lf 1144034160575987736) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 112157031759944) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 7674728322658879438870) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3359083)) (node (node (lf 2214731785) (lf 1008900882047959084) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 1144030862041186388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630363545429098538) (lf 130855037943876) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918828891312324652)) (node (node (lf 819742003734659206) (lf 1053941276368257076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 5682263782215928414216) (lf 5033746499) (lf 5033746499)) (lf 3416479) (lf 9328836680)) (node (node (lf 2885984291) (lf 1053944574500208698) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 108861046964236) (lf 1679437) (lf 1679437)) (lf 3473723) (lf 1053941275965161496))) (node (node (node (lf 1630343) (lf 8043591158634331406380) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 7516897352) (lf 7449600047) (lf 7449600047)) (node (lf 190221619118106) (lf 114359544709146) (lf 190221619118106) (lf 190221619118106)) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 8043618184630142189620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550758555) (lf 139646433263702) (lf 12550758555) (lf 12550758555)) (lf 69826572574767) (lf 954862086377865268)) (node (node (lf 837756402512576650) (lf 864791191529979958) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 104462731952136) (lf 55530505183301) (lf 55530505183301)) (lf 3162383) (lf 116557561380948)) (node (node (lf 10773132750418740527108) (lf 1008908577958264890) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114362968211596) (lf 7674539170375017906196) (lf 114362968211596) (lf 114362968211596)) (lf 3195205) (lf 102260353220632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807815192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 954868680830386240) (lf 11879620745) (lf 11879620745)) (node (lf 62127843418185) (lf 108861583835156) (lf 62127843418185) (lf 62127843418185)) (lf 3424597)) (node (node (lf 112709673787525) (lf 981879282807144492) (lf 112709673787525) (lf 112709673787525)) (node (lf 864788446912544912) (lf 954875276960628812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556703776) (lf 108862657576996) (lf 193520556703776) (lf 193520556703776)) (lf 100064886702104)) (node (node (lf 5704458261) (lf 918833286741590068) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372703) (lf 139646433280100) (lf 106115691372703) (lf 106115691372703)) (lf 811059) (lf 954865381221548043)) (node (node (lf 10805829787) (lf 8265123229802647207990) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 82472767504396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3195173) (lf 123152013983755))) (node (node (node (lf 872488965) (lf 116555749425176) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 8634085138372831739968) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107619411) (lf 90170020102166) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 1695883) (lf 8634031084182186917932) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 1144030862041071700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1603345245797105732) (lf 8781505956480817807402) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 6845300747)) (node (node (lf 47830433718291) (lf 981883681659109428) (lf 47830433718291) (lf 47830433718291)) (node (lf 175926223028272) (lf 936853183950094398) (lf 175926223028272) (lf 175926223028272)) (lf 3113076) (lf 1008911876090232843)) (node (node (lf 53330676293657) (lf 7822284280641524072506) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 7231844329804901122060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3391797) (lf 94564711235608))) (node (node (node (lf 11074183301) (lf 123152819290136) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 981901273039798344) (lf 11611185293) (lf 11611185293)) (node (lf 14295916693) (lf 87971265249306) (lf 14295916693) (lf 14295916693)) (lf 3375473)) (node (node (lf 5436088337) (lf 94565517017132) (lf 5436088337) (lf 5436088337)) (node (lf 104465887019174) (lf 1053958868554301524) (lf 104465887019174) (lf 104465887019174)) (node (lf 129207851638955) (lf 130855843250256) (lf 129207851638955) (lf 129207851638955)) (lf 94567328825388)) (node (node (lf 18143619751945) (lf 837769592020877366) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 5903651732698609958920) (lf 14161584323) (lf 14161584323)) (lf 3547567) (lf 9060515912)) (node (node (lf 15235063971) (lf 918836585276473402) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 7231979437793722482700) (lf 44535388872717) (lf 44535388872717)) (lf 3244351) (lf 864791188308672536))) (node (node (node (lf 9740205138888510980100) (lf 7527091331768779194412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1053962166686400584) (lf 11745452199) (lf 11745452199)) (node (lf 120410617757850) (lf 90170691190816) (lf 120410617757850) (lf 120410617757850)) (lf 3416479)) (node (node (lf 5570207763) (lf 864790090273521716) (lf 5570207763) (lf 5570207763)) (node (lf 1532085) (lf 1008926170815397978) (lf 1532085) (lf 1532085)) (lf 139654017663182) (lf 98962892029963)) (node (node (lf 2214813717) (lf 100063074910262) (lf 2214813717) (lf 2214813717)) (node (lf 97926090784102505085681668) (lf 130851011411976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3293455) (lf 1008922874092453972)) (node (node (lf 12148056197) (lf 1144016568390041658) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 7231844334202947633172) (lf 5302214727) (lf 5302214727)) (lf 3211591) (lf 102262098051096)))) (node (node (node (node (lf 1335429) (lf 128649974579224) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 9371900858127027437632) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901283135817486237712) (lf 7453367392674450538516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3359063)) (node (node (lf 918813498284261508) (lf 94565516771372) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 954875278705459276) (lf 3557187619) (lf 3557187619)) (node (lf 15101206689) (lf 93469628776486) (lf 15101206689) (lf 15101206689)) (lf 9060286488)) (node (node (lf 5704687637) (lf 954862083760619572) (lf 5704687637) (lf 5704687637)) (node (lf 140200551866551) (lf 128650377511014) (lf 140200551866551) (lf 140200551866551)) (lf 1859763) (lf 981886982677020730)) (node (node (lf 10671579287) (lf 1008906378800791606) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 7674521151578461880332) (lf 44535120453701) (lf 44535120453701)) (lf 3211559) (lf 1144037459110920203))) (node (node (node (lf 1409392645) (lf 6711590936) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 105560633278528) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 96767089967126) (lf 14698586323) (lf 14698586323)) (lf 3424613)) (node (node (lf 1433759) (lf 1008900880974135340) (lf 1433759) (lf 1433759)) (node (lf 12148170901) (lf 981901274516242516) (lf 12148170901) (lf 12148170901)) (node (lf 61029808365639) (lf 114361021104176) (lf 61029808365639) (lf 61029808365639)) (lf 819749699509993516)) (node (node (lf 84022336846697872777953286) (lf 1008905279423381556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575601) (lf 5460866824533992112136) (lf 12953575601) (lf 12953575601)) (lf 210015244697662) (lf 112159246352456)) (node (node (lf 105563922088080) (lf 864793389882146874) (lf 105563922088080) (lf 105563922088080)) (node (lf 129206375243971) (lf 91268860657676) (lf 129206375243971) (lf 129206375243971)) (lf 3522869) (lf 837768490630152216))) (node (node (node (lf 1105927) (lf 7517011992) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1053958868151468104) (lf 3288719399) (lf 3288719399)) (node (lf 1540295949585891398) (lf 7674566195271317061658) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3482023)) (node (node (lf 11879456909) (lf 8043600170231632674868) (lf 11879456909) (lf 11879456909)) (node (lf 855784546461073558) (lf 119853479051350) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207784521898) (lf 94567329038380)) (node (node (lf 1261025489527668744) (lf 864791188845625398) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235342531) (lf 7305631303900850290696) (lf 15235342531) (lf 15235342531)) (lf 3227913) (lf 128652189450312)) (node (node (lf 12013887651) (lf 954865382295502906) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 5682272796012252938260) (lf 114912724082829) (lf 114912724082829)) (lf 3408193) (lf 981884780365135896))) (node (node (node (lf 1138699) (lf 837764093523214380) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 123152148201544) (lf 16040452263) (lf 16040452263)) (node (lf 17114603679) (lf 104464342564896) (lf 17114603679) (lf 17114603679)) (lf 3539325)) (node (node (lf 12013707411) (lf 9371810779537410097204) (lf 12013707411) (lf 12013707411)) (node (lf 1482925) (lf 119854284439642) (lf 1482925) (lf 1482925)) (lf 139654017433774) (lf 837769595577647158)) (node (node (lf 1279039888104259596) (lf 954863182332723254) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 954875284410613892) (lf 5534689831825006821388) (lf 954875284410613892) (lf 954875284410613892)) (lf 3277079) (lf 1144030862041055243)) (node (node (lf 10846928735012479320070) (lf 981890277923422272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448519) (lf 90169885884436) (lf 14027448519) (lf 14027448519)) (lf 3490121) (lf 954868679756480536)))) (node (node (node (node (lf 1204363) (lf 1008918473160097816) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 105560633163840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322190992) (lf 5903651740395191353366) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 8265060173910305767468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 112157703045196) (lf 12550840499) (lf 12550840499)) (node (lf 7181475939) (lf 108862791794726) (lf 7181475939) (lf 7181475939)) (lf 116557561364504)) (node (node (lf 98966046916740) (lf 9371900851529957670964) (lf 98966046916740) (lf 98966046916740)) (node (lf 7084410014100092207262) (lf 936833392740794394) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 958549) (lf 102263910432826)) (node (node (lf 1302679) (lf 100062404050998) (lf 1302679) (lf 1302679)) (node (lf 1477224663142154308) (lf 84671790792716) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3195179) (lf 810742494416699416))) (node (node (node (lf 4630814725) (lf 1008926169741606936) (lf 4630814725) (lf 4630814725)) (node (lf 1351104630041640972) (lf 954875276826345544) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 114359276273686) (lf 14698569875) (lf 14698569875)) (lf 3359079)) (node (node (lf 1187857) (lf 8265123224305089069100) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1008922872280514644) (lf 30239992635415) (lf 30239992635415)) (node (lf 13208400242012121219110) (lf 114361960628286) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 94562832187399)) (node (node (lf 819742003734659206) (lf 98963563511860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624206496) (lf 6272523563778688778248) (lf 106115624206496) (lf 106115624206496)) (lf 3195139) (lf 116557292929096)) (node (node (lf 1008911880453079184) (lf 981886979388538938) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8043708269824413548682) (lf 7453250294686092181516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3522871) (lf 981883680853491736))) (node (node (node (lf 581639) (lf 139646433361944) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 123151745466440) (lf 4228243499) (lf 4228243499)) (node (lf 1835220) (lf 7305658335394219212826) (lf 1835220) (lf 1835220)) (lf 3473779)) (node (node (lf 14026940553) (lf 819754095744565300) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814563866) (lf 123152819290198) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 69826572574827) (lf 98965106786356)) (node (node (lf 50031738707987) (lf 8043645207327418089526) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530236715075) (lf 91268592222216) (lf 55530236715075) (lf 55530236715075)) (lf 3195149) (lf 112159514869836)) (node (node (lf 29140078338083) (lf 102262098280506) (lf 29140078338083) (lf 29140078338083)) (node (lf 936861435992506508) (lf 84672327663636) (lf 936861435992506508) (lf 936861435992506508)) (lf 3522881) (lf 1144014369366392856))) (node (node (node (lf 614411) (lf 7527136367765052981292) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 7517012040) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159933730974) (lf 114359947362336) (lf 123159933730974) (lf 123159933730974)) (lf 3441023)) (node (node (lf 14161207443) (lf 981883680853655604) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 123152819322976) (lf 69823350956091) (lf 69823350956091)) (lf 202317723713584) (lf 981884783653765174)) (node (node (lf 156132798791692) (lf 954863184077553718) (lf 156132798791692) (lf 156132798791692)) (node (lf 116561924366468) (lf 7231790286609372577804) (lf 116561924366468) (lf 116561924366468)) (lf 3490073) (lf 9328967766)) (node (node (lf 12282355879) (lf 105560633049152) (lf 12282355879) (lf 12282355879)) (node (lf 1695947) (lf 93468420816916) (lf 1695947) (lf 1695947)) (lf 3342667) (lf 105559827677208))))) (node (node (node (node (node (lf 548869) (lf 112155286896664) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 954868679890862144) (lf 11879637129) (lf 11879637129)) (node (lf 1712209) (lf 7231916391796985692180) (lf 1712209) (lf 1712209)) (lf 3342673)) (node (node (lf 1155085) (lf 918828887084433452) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 128650377510984) (lf 12953460911) (lf 12953460911)) (node (lf 23623114832) (lf 96768029491236) (lf 23623114832) (lf 23623114832)) (lf 94560952975371)) (node (node (lf 3556941843) (lf 98963563282484) (lf 3556941843) (lf 3556941843)) (node (lf 96114251522628260181950494) (lf 9371999954911015813216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 958515) (lf 864793387331960843)) (node (node (lf 2080595991) (lf 100062403936310) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 6051207673089068548108) (lf 56630687899719) (lf 56630687899719)) (lf 3490077) (lf 119856096477274))) (node (node (node (lf 1597603) (lf 116554944118808) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 981890279399964736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 7010483406417541988374) (lf 1728595) (lf 1728595)) (lf 3440993)) (node (node (lf 1695889) (lf 8265096202707324796972) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 116554944135252) (lf 12282388627) (lf 12282388627)) (node (lf 15772442819) (lf 114360618450986) (lf 15772442819) (lf 15772442819)) (lf 9060515864)) (node (node (lf 116560313360516) (lf 98963563397172) (lf 116560313360516) (lf 116560313360516)) (node (lf 9371806279240076607646) (lf 855777395541000234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7986798679) (lf 954868683447631936)) (node (node (lf 6509830169) (lf 1144014369366786102) (lf 6509830169) (lf 6509830169)) (node (lf 58829979623499) (lf 6272613637970259607564) (lf 58829979623499) (lf 58829979623499)) (lf 3211569) (lf 94563771711512))) (node (node (node (lf 10000375941) (lf 123152013983768) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 1053954470104891464) (lf 11611234445) (lf 11611234445)) (node (lf 12544308434414017740820) (lf 7674755344256643710998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391851)) (node (node (lf 3288473609) (lf 94565517000748) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 1053958868151615572) (lf 105015642841255) (lf 105015642841255)) (node (lf 131407411962059) (lf 114362497499206) (lf 131407411962059) (lf 131407411962059)) (lf 954857684640038923)) (node (node (lf 18143619768341) (lf 9371999930721760002100) (lf 18143619768341) (lf 18143619768341)) (node (lf 97322144410151951708749891) (lf 5903624711100845686792) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 3449251) (lf 119855827861576)) (node (node (lf 2886000675) (lf 102262098165818) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 111060070252556) (lf 44535388921925) (lf 44535388921925)) (lf 3506491) (lf 98963563118616))) (node (node (node (lf 1122313) (lf 810742498443296812) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 139646433149000) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 7305793443383040573466) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3219847)) (node (node (lf 1543675923) (lf 8264979113515059462196) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 139646433362006) (lf 105015911211163) (lf 105015911211163)) (lf 69826438324327) (lf 98961818288139)) (node (node (lf 981871590588432522) (lf 954863182198407222) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 107761266884616) (lf 55531042054213) (lf 55531042054213)) (lf 3211535) (lf 981901276328181844)) (node (node (lf 10773348923200854310916) (lf 8634085135074296856634) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 6272613642368306118676) (lf 5436465227) (lf 5436465227)) (lf 3227973) (lf 1008908577555300376)))) (node (node (node (node (lf 1106053) (lf 123151745351704) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 954868680964603968) (lf 1450149) (lf 1450149)) (node (lf 62128917192781) (lf 111060607123476) (lf 62128917192781) (lf 62128917192781)) (lf 3473749)) (node (node (lf 112711552868493) (lf 1008900880974020652) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 954875277900152908) (lf 1466419) (lf 1466419)) (node (lf 193520556703776) (lf 114360215797796) (lf 193520556703776) (lf 193520556703776)) (lf 102258473893899)) (node (node (lf 29138736029701) (lf 954862082821095476) (lf 29138736029701) (lf 29138736029701)) (node (lf 140200686117047) (lf 128650377511012) (lf 140200686117047) (lf 140200686117047)) (lf 679987) (lf 954865384912748602)) (node (node (lf 10805829783) (lf 981884781036519478) (lf 10805829783) (lf 10805829783)) (node (lf 113263053914246) (lf 7231799293808627335180) (lf 113263053914246) (lf 113263053914246)) (lf 3227941) (lf 123152148201479))) (node (node (node (lf 1409359877) (lf 1144030862041055256) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 9371954901322555981888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839151123) (lf 91269531746326) (lf 5839151123) (lf 5839151123)) (lf 3539297)) (node (node (lf 1302663) (lf 954857686519414828) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 981901273710936148) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1603345245797105700) (lf 104465416306736) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 9060614168)) (node (node (lf 30238650343447) (lf 8634058110177997701172) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028256) (lf 936857581996605510) (lf 175926223028256) (lf 175926223028256)) (lf 2089087) (lf 105559827677195)) (node (node (lf 87046201075363972919787536) (lf 864793388808405050) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 7305631306099873546252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3424565) (lf 94564845453336))) (node (node (node (lf 13221666949) (lf 1144037459110920216) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 1008922871206674504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 7010483408616565243930) (lf 117112149942421) (lf 117112149942421)) (lf 3408241)) (node (node (lf 5436219409) (lf 1144008871808647212) (lf 5436219409) (lf 5436219409)) (node (lf 104465887019158) (lf 9371999948313946046548) (lf 104465887019158) (lf 104465887019158)) (node (lf 130857656139978) (lf 7305793463174249873470) (lf 130857656139978) (lf 130857656139978)) (lf 1008900880973791243)) (node (node (lf 1261025489527685140) (lf 8264979114614571089974) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235326147) (lf 84671522357256) (lf 15235326147) (lf 15235326147)) (lf 3383707) (lf 9328951368)) (node (node (lf 11476983971) (lf 954865381355978810) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 7305766414088694906892) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3277119) (lf 100060390408216))) (node (node (node (lf 9740205143287027277830) (lf 8043600165833586163756) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 119854284357704) (lf 12819226795) (lf 12819226795)) (node (lf 15101288655) (lf 91270202834976) (lf 15101288655) (lf 15101288655)) (lf 3441021)) (node (node (lf 1812127763) (lf 8043645206227906461748) (lf 1812127763) (lf 1812127763)) (node (lf 1532077) (lf 9371954915616207143002) (lf 1532077) (lf 1532077)) (lf 139654017663150) (lf 98963563118603)) (node (node (lf 2214813709) (lf 1144014369366540342) (lf 2214813709) (lf 2214813709)) (node (lf 117111747289283) (lf 7231979435594699227144) (lf 117111747289283) (lf 117111747289283)) (lf 3326223) (lf 116557561495636)) (node (node (lf 810742502000967812) (lf 918839882200711232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449731147) (lf 7305631310497920057364) (lf 7449731147) (lf 7449731147)) (lf 3227975) (lf 1144016568389681176)))) (node (node (node (node (lf 1597573) (lf 7516782616) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 981890277923536960) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 7674728321559367811092) (lf 123709085573325) (lf 123709085573325)) (lf 3408215)) (node (node (lf 7527046280383705464964) (lf 1144008871808401452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 981896875664425036) (lf 3557187603) (lf 3557187603)) (node (lf 15101206689) (lf 96768163708966) (lf 15101206689) (lf 15101206689)) (lf 9328721944)) (node (node (lf 46732801122309) (lf 954862083894837300) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551866543) (lf 9933070356) (lf 140200551866543) (lf 140200551866543)) (lf 1728691) (lf 1008908580441292858)) (node (node (lf 12819095707) (lf 1008906378935009334) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 6051225687487578062860) (lf 40136939708425) (lf 40136939708425)) (lf 3260711) (lf 7517011979))) (node (node (node (lf 2483134469) (lf 6845808664) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1144019866924908608) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 104463671476246) (lf 14295916739) (lf 14295916739)) (lf 3457381)) (node (node (lf 1695903) (lf 94564711579692) (lf 1695903) (lf 1695903)) (node (lf 12148056213) (lf 9371927890719907987540) (lf 12148056213) (lf 12148056213)) (node (lf 56631493189671) (lf 130853695766576) (lf 56631493189671) (lf 56631493189671)) (lf 837764092583575563)) (node (node (lf 84023517438318590189256710) (lf 8634085131775761973300) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575585) (lf 5682227753418909384712) (lf 12953575585) (lf 12953575585)) (lf 17114718399) (lf 112155286896651)) (node (node (lf 123156108132496) (lf 918836583665827898) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314784459) (lf 7305658327697637818380) (lf 129207314784459) (lf 129207314784459)) (lf 3359031) (lf 98960878764056))) (node (node (node (lf 73735) (lf 128649974824984) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 116555749425224) (lf 4228259887) (lf 4228259887)) (node (lf 1540295949585891350) (lf 90170288537626) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3506545)) (node (node (lf 14026940557) (lf 8264961099116549947444) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 119854284357718) (lf 34638576050203) (lf 34638576050203)) (lf 1071985919098699946) (lf 819754091852234763)) (node (node (lf 1269787) (lf 7527136373262611120182) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 6272631650169745866760) (lf 14161633475) (lf 14161633475)) (lf 3293449) (lf 9060614216)) (node (node (lf 15235113123) (lf 954865383100809274) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 82473304375316) (lf 112713566560397) (lf 112713566560397)) (lf 3440961) (lf 100062269456408))) (node (node (node (lf 106507) (lf 7822257251347178405932) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 123152819290184) (lf 16040583343) (lf 16040583343)) (node (lf 17114554575) (lf 107762877497376) (lf 17114554575) (lf 17114554575)) (lf 3359103)) (node (node (lf 14161191059) (lf 918833285130944564) (lf 14161191059) (lf 14161191059)) (node (lf 105565599989932) (lf 1144034160576069722) (lf 105565599989932) (lf 105565599989932)) (lf 1144045712696787118) (lf 100064618414134)) (node (node (lf 156132798840852) (lf 8043735279319965663286) (lf 156132798840852) (lf 156132798840852)) (node (lf 112163408068740) (lf 6272559594774731063308) (lf 112163408068740) (lf 112163408068740)) (lf 3293463) (lf 119856096297046)) (node (node (lf 10847144907794593103878) (lf 1008911876090298432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712335) (lf 7231862348601457147924) (lf 1712335) (lf 1712335)) (lf 3162443) (lf 105558888153112)))) (node (node (node (node (lf 1335435) (lf 112156897542168) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1144019866924793920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791199888) (lf 84672461881366) (lf 114912791199888) (lf 114912791199888)) (lf 3391835)) (node (node (lf 1187979) (lf 918828888695078956) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1144026463994675276) (lf 12148170915) (lf 12148170915)) (node (lf 6778806339) (lf 111061815083046) (lf 6778806339) (lf 6778806339)) (lf 9060401176)) (node (node (lf 116558232961156) (lf 981883680853770292) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588751548590) (lf 10738376736) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 958517) (lf 1144016568389681163)) (node (node (lf 1564831) (lf 1053942375477182518) (lf 1564831) (lf 1564831)) (node (lf 1477220814650114056) (lf 7010456379322219577356) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3391789) (lf 864785690750451736))) (node (node (node (lf 9463472261) (lf 119853479051288) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 112155958018120) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 130851950936086) (lf 981901281160872082) (lf 981901281160872082)) (lf 3408231)) (node (node (lf 1140957193) (lf 981879283478380588) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 116555078467668) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400238163494748198) (lf 130854635290686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 94567060275244)) (node (node (lf 86871553228934) (lf 1053941275965571124) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 6493884492663606050824) (lf 1597507) (lf 1597507)) (lf 3227907) (lf 116553870278667)) (node (node (lf 123158188531856) (lf 1008908577555415098) (lf 123158188531856) (lf 123158188531856)) (node (lf 8634004080183119200394) (lf 96766418878476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3359035) (lf 1008905279020367896))) (node (node (node (lf 1122439) (lf 810742495758942252) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 6711590984) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 93468823470106) (lf 1794139) (lf 1794139)) (lf 3506547)) (node (node (lf 11879587985) (lf 9371765743541136310324) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 1144037459110920278) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69826572574823) (lf 98965375221812)) (node (node (lf 85232590957989897410068490) (lf 8265006136212335362102) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150531) (lf 6494019600652427411464) (lf 55530505150531) (lf 55530505150531)) (lf 3244301) (lf 981896878281670732)) (node (node (lf 55528894275619) (lf 1144016568389910586) (lf 55528894275619) (lf 55528894275619)) (node (lf 936861435992506508) (lf 7010456383720266088468) (lf 936861435992506508) (lf 936861435992506508)) (lf 3547567) (lf 864793387331960856))) (node (node (node (lf 1155211) (lf 7822284272944942678060) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 139646433263688) (lf 62126769446929) (lf 62126769446929)) (node (lf 139653010899102) (lf 130852622024736) (lf 139653010899102) (lf 139653010899102)) (lf 3473791)) (node (node (lf 12013756563) (lf 1008905279020531764) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 1144037459110953056) (lf 35738356211743) (lf 35738356211743)) (lf 1657386792661942320) (lf 1008906381149601846)) (node (node (lf 1302559) (lf 9371900852629469298742) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 7305577262904345001996) (lf 47833655337027) (lf 47833655337027)) (lf 3195163) (lf 9060614230)) (node (node (lf 819750800901554310) (lf 1144019866924679232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 7231889370199221420052) (lf 16040714443) (lf 16040714443)) (lf 3391821) (lf 105559961894936))))) (node (node (node (node (node (lf 286739) (lf 116553870278680) (lf 286739) (lf 286739)) (node (lf 1450151) (lf 8043735284817523802176) (lf 1450151) (lf 1450151)) (node (lf 62127843434569) (lf 104463537258516) (lf 62127843434569) (lf 62127843434569)) (lf 3375445)) (node (node (lf 5167751181) (lf 954857684640268332) (lf 5167751181) (lf 5167751181)) (node (lf 11879686289) (lf 1144042956669141064) (lf 11879686289) (lf 11879686289)) (node (lf 193520556703776) (lf 104464611000356) (lf 193520556703776) (lf 193520556703776)) (lf 94567328481304)) (node (node (lf 46732801122323) (lf 1144013269854912564) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691405495) (lf 128649974825060) (lf 106115691405495) (lf 106115691405495)) (lf 974899) (lf 102263641669690)) (node (node (lf 4228112411) (lf 100063075024950) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 6272568601973985820684) (lf 56630687948871) (lf 56630687948871)) (lf 3522845) (lf 1144034161448697946))) (node (node (node (lf 7158066364012550996100) (lf 116555078336536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1008911876358930496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 6272631657866327261206) (lf 5839167571) (lf 5839167571)) (lf 3473761)) (node (node (lf 1302667) (lf 954857685714108460) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 116555078352980) (lf 1482805) (lf 1482805)) (node (lf 15772442787) (lf 130853293113386) (lf 15772442787) (lf 15772442787)) (lf 6711083019)) (node (node (lf 1237015) (lf 1144013269855027252) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 13154295876) (lf 1581121) (lf 1581121)) (lf 7986798647) (lf 105558888153099)) (node (node (lf 6509830161) (lf 1144014369366868022) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 87970325725196) (lf 58829979639883) (lf 58829979639883)) (lf 3309873) (lf 981879282806915096))) (node (node (node (lf 11074117765) (lf 123152148201496) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 112157702848584) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685190164) (lf 6125039693076896153626) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3457387)) (node (node (lf 5435957257) (lf 1144008871808630828) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 116555749572692) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407411962027) (lf 130855172161606) (lf 131407411962027) (lf 131407411962027)) (lf 954857688331354156)) (node (node (lf 13745439023113) (lf 837769591081353270) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 81372987424776) (lf 13356277955) (lf 13356277955)) (lf 3482023) (lf 119856096297032)) (node (node (lf 11476967587) (lf 1144016568389795898) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 114358605185036) (lf 44535388921869) (lf 44535388921869)) (lf 3522875) (lf 1144013269854748696))) (node (node (node (lf 9739988966106397196292) (lf 9371756731943835041836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 119853479051336) (lf 12819243183) (lf 12819243183)) (node (lf 14698569931) (lf 7453376403172240179226) (lf 14698569931) (lf 14698569931)) (lf 3375485)) (node (node (lf 1812111379) (lf 864790089333997620) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 1008926170010091610) (lf 855786745484361882) (lf 855786745484361882)) (lf 140203773485263) (lf 981883680853491723)) (node (node (lf 981886983952621706) (lf 100062269603894) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55531042086981) (lf 108860778528776) (lf 55531042086981) (lf 55531042086981)) (lf 3244303) (lf 1008922871206674439)) (node (node (lf 12148056227) (lf 102262098395194) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 87970862596116) (lf 5436465223) (lf 5436465223)) (lf 3342661) (lf 102261292744728)))) (node (node (node (node (lf 1138821) (lf 6711476248) (lf 1138821) (lf 1138821)) (node (lf 1351817) (lf 8634031095177303195712) (lf 1351817) (lf 1351817)) (node (lf 62128917192777) (lf 114359142055956) (lf 62128917192777) (lf 62128917192777)) (lf 3490133)) (node (node (lf 112711552835717) (lf 94564711465004) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 954875278034370636) (lf 3691421747) (lf 3691421747)) (node (lf 1843409) (lf 130852890460196) (lf 1843409) (lf 1843409)) (lf 102263909990424)) (node (node (lf 46732801155093) (lf 8043735278220454035508) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117039) (lf 1144042956669141092) (lf 140200686117039) (lf 140200686117039)) (lf 13651122103079349665842) (lf 102263910219834)) (node (node (lf 12819112095) (lf 981884781841825846) (lf 12819112095) (lf 12819112095)) (node (lf 13356253318) (lf 7305586270103599759372) (lf 13356253318) (lf 13356253318)) (lf 3309861) (lf 123152148201483))) (node (node (node (lf 2483101701) (lf 119852807929880) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 105559962189888) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 6494019608349008805910) (lf 6107586627) (lf 6107586627)) (lf 3375461)) (node (node (lf 1433735) (lf 9371900847131911159852) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 981901273845153876) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13134604253569890156580) (lf 107763951239216) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 7516389387)) (node (node (lf 47832447000599) (lf 981883682330198068) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047604256) (lf 936859781019861066) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 210015244697710) (lf 1144019866924613643)) (node (node (lf 123708011454623) (lf 8043645209526441345082) (lf 123708011454623) (lf 123708011454623)) (node (lf 113813212455107) (lf 7674566187574735667212) (lf 113813212455107) (lf 113813212455107)) (lf 3473717) (lf 94565516541976))) (node (node (node (lf 13221798021) (lf 6845923352) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 116554944118856) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 7231844337501482516506) (lf 14295802005) (lf 14295802005)) (lf 3441009)) (node (node (lf 9731940489) (lf 819754093060210740) (lf 9731940489) (lf 9731940489)) (node (lf 100617260679318) (lf 1144030862041284692) (lf 100617260679318) (lf 100617260679318)) (node (lf 130857656139946) (lf 7674728344649111994430) (lf 130857656139946) (lf 130857656139946)) (lf 1008900883859898412)) (node (node (lf 1261021641035644936) (lf 837769592960401462) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13624729795) (lf 7305604282303086018568) (lf 13624729795) (lf 13624729795)) (lf 3178761) (lf 9060532296)) (node (node (lf 12013854883) (lf 8043735281518988918842) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920055308) (lf 7674728317161321299980) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3309887) (lf 954863182198259736))) (node (node (node (lf 9731907717) (lf 8264961094718503436332) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 1144034160575987784) (lf 16040452267) (lf 16040452267)) (node (lf 17114603739) (lf 96767761055776) (lf 17114603739) (lf 17114603739)) (lf 3473789)) (node (node (lf 10134659219) (lf 864790091347263540) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 119853613351002) (lf 1581237) (lf 1581237)) (lf 131407344681134) (lf 1144013269854748683)) (node (node (lf 1812111373) (lf 7822338321638029361206) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 7305766411889671651336) (lf 117111747289221) (lf 117111747289221)) (lf 3162391) (lf 116555078336523)) (node (node (lf 1368103) (lf 954868679756546112) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 7674566191972782178324) (lf 7449731143) (lf 7449731143)) (lf 3408201) (lf 105557948629016)))) (node (node (node (node (lf 1204359) (lf 139646433034264) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1008911876090413120) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 7674737328758622568468) (lf 123709085556881) (lf 123709085556881)) (lf 3473751)) (node (node (lf 918828891648401546) (lf 7822338316140471222316) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959873587) (lf 112157031956556) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 104464745218086) (lf 1859683) (lf 1859683)) (lf 116557292929048)) (node (node (lf 117110136283283) (lf 8634031088580233429044) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551833775) (lf 10067288086) (lf 140200551833775) (lf 140200551833775)) (lf 15168323762) (lf 102261426962443)) (node (node (lf 1302683) (lf 8634085132875273601078) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 6125012663782550487052) (lf 44535120453641) (lf 44535120453641)) (lf 3309863) (lf 1144042957541720170))) (node (node (node (lf 4630618117) (lf 7516897304) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 105560633294912) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 107762206408726) (lf 14295916691) (lf 14295916691)) (lf 3506533)) (node (node (lf 1695919) (lf 94565516886060) (lf 1695919) (lf 1695919)) (node (lf 99517749035156) (lf 1008922871475208276) (lf 99517749035156) (lf 99517749035156)) (node (lf 61029808136231) (lf 107764890763326) (lf 61029808136231) (lf 61029808136231)) (lf 837764098019508268)) (node (node (lf 84023517546408279781031942) (lf 98962892423220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691323553) (lf 5903588682303826657288) (lf 106115691323553) (lf 106115691323553)) (lf 17114710206) (lf 112159514787912)) (node (node (lf 123158188531870) (lf 954865381221662778) (lf 123158188531870) (lf 123158188531870)) (node (lf 129207314800843) (lf 93467883945996) (lf 129207314800843) (lf 129207314800843)) (lf 3408183) (lf 954862082686615576))) (node (node (node (lf 188423) (lf 7517028376) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1144030862041055304) (lf 7449485359) (lf 7449485359)) (node (lf 12618104419007622332438) (lf 7305649328194964455450) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3359091)) (node (node (lf 10805715081) (lf 819754095073476660) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629418) (lf 1144034160575987798) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1957999) (lf 837768490630152203)) (node (node (lf 6107389979) (lf 7822284278442500816950) (lf 6107389979) (lf 6107389979)) (node (lf 15235375299) (lf 6493992579054663139336) (lf 15235375299) (lf 15235375299)) (lf 3326217) (lf 139647037456456)) (node (node (lf 8338730055520019054755) (lf 9371900854828492554298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 6125012668180596998164) (lf 114912724033677) (lf 114912724033677)) (lf 3473729) (lf 100062403674136))) (node (node (node (lf 221195) (lf 837764095402262572) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 6845923400) (lf 1450033) (lf 1450033)) (node (lf 17114554527) (lf 108862389141536) (lf 17114554527) (lf 17114554527)) (lf 3383707)) (node (node (lf 10403111059) (lf 954862082686779444) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 123152148234336) (lf 1564735) (lf 1564735)) (lf 62129856716849) (lf 954863185889493046)) (node (node (lf 156132798840844) (lf 954863183272247350) (lf 156132798840844) (lf 156132798840844)) (node (lf 116561454579844) (lf 81373255860236) (lf 116561454579844) (lf 116561454579844)) (lf 3408153) (lf 123154362794070)) (node (node (lf 11745419427) (lf 105559827742784) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 91269397528596) (lf 16040730831) (lf 16040730831)) (lf 3195211) (lf 981890277923356696)))) (node (node (node (node (lf 1597579) (lf 112157702848536) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 8265123235300205346880) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322190992) (lf 7010456384819777716246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163)) (node (node (lf 1187975) (lf 8633995055385167888428) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 1053954470105104460) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 114360350015526) (lf 7181492323) (lf 7181492323)) (lf 119856096296984)) (node (node (lf 116560313360530) (lf 1008905279020646452) (lf 116560313360530) (lf 116560313360530)) (node (lf 9371810785588751548574) (lf 855771897982861344) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8523800679) (lf 105562176553024)) (node (node (lf 1318945) (lf 100063075139638) (lf 1318945) (lf 1318945)) (node (lf 1477224663142137864) (lf 7231817308207136849932) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3440941) (lf 94562832187416))) (node (node (node (lf 10000343173) (lf 119853613269016) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 981896874993221704) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 7305766419586253045782) (lf 1744981) (lf 1744981)) (lf 3424615)) (node (node (lf 3288473613) (lf 981879283612598316) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 1053958868151599188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925227) (lf 108864805060676) (lf 1925227) (lf 1925227)) (lf 94562832187403)) (node (node (lf 100065692762246) (lf 98963563528244) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 76974940848136) (lf 4765294659) (lf 4765294659)) (lf 3293443) (lf 116557561364552)) (node (node (lf 1335331) (lf 102261292859450) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 104463000387596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3391803) (lf 98962757812248))) (node (node (node (lf 1237127) (lf 7527082324569524437036) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 6845808712) (lf 4228243495) (lf 4228243495)) (node (lf 190221619183690) (lf 7305676349792728727578) (lf 190221619183690) (lf 190221619183690)) (lf 3252619)) (node (node (lf 14027071633) (lf 837768491569725492) (lf 14027071633) (lf 14027071633)) (node (lf 12819325099) (lf 6845923414) (lf 12819325099) (lf 12819325099)) (lf 62129856897071) (lf 918833289358835764)) (node (node (lf 120407194820755) (lf 864791190724673590) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042021443) (lf 93467615510536) (lf 55531042021443) (lf 55531042021443)) (lf 3293453) (lf 112159246549068)) (node (node (lf 55528894341157) (lf 981886980865081402) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362968260748) (lf 7231817312605183361044) (lf 114362968260748) (lf 114362968260748)) (lf 3359043) (lf 102259413696536))) (node (node (node (lf 1269899) (lf 864785692227010604) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 128649974825032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 139653010800798) (lf 7674737335355692335136) (lf 139653010800798) (lf 139653010800798)) (lf 3506559)) (node (node (lf 7748434236364146507923) (lf 98962757976116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1053965465221382240) (lf 69823350956087) (lf 69823350956087)) (lf 1657386792661942320) (lf 1008906381418037302)) (node (node (lf 2214846491) (lf 981884780365398070) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 7453151215494289850380) (lf 56629748359235) (lf 56629748359235)) (lf 3375389) (lf 1008926169741606923)) (node (node (lf 11879637157) (lf 7822338327135587500096) (lf 11879637157) (lf 11879637157)) (node (lf 1695943) (lf 7674611227969055965204) (lf 1695943) (lf 1695943)) (lf 3457357) (lf 1053947873035026456))))))
set_option maxRecDepth 524288 in
private def p20115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147415542af8a3a0aba223c51b088d111628d84448887146c22143ad80f60eb2220c51b088112c628c84b08957146425544ad8a3212b231fc6610cb118ce330863e8be319842f845b98cc216e22bcc6610af118ae33086328bfb19ac2fe459d8cd616722c0c66b0b0114f632f853c8b1b197c2c645f58cc6350a29cc6630a71177633185f48bb717742ed45c78bba171a2d9c5dd0b65161e2ee85868c5318ac31446198c561862307c62b0c1d17ce31585f28b0b18ac2c246418ca6191a31dc6530c8117fe32985fe8c6b194c31a453f8cee14fa1a2c6770689187e33b86428c0b19dc31d45d18ba218122f3c5d10bcd163e30f858e8b1319242c4453b8cca14ea2f1c6650bc5162e332858a8a5719cc295465b8ce214aa32bc66f0a55143e32e850e8bbf196c287453f8cae143a1a2c5df0689002e29f800a8a7b14f4005453b8a76002a29cc5390015351602c8d449aab03b402b8d549aeb14746ba45e181021782687c0811a1d0906040824099db018c6764ce181be124a1ddc0830775026603e8098812b01f404a43bd81060ef20fec06103f908b6040822c844b020411242278102089a114c08104510fe60408ce084570204115414380be050a049c07d0125024603e8090812f01f404b413d80be04f20b2c07f02c9058e03f816282d301fc0b4438f80c60e3a1c8c06307210d3e1a783f89b5f010c67a4cd780c2335a2cac05f0b2936b625280269b5703bc09fc05f027d168632985a08283017c0a04da981a201f412580908277017c0c6813a9aaf017c0c681408b37355c2cd4da785e206ca2e7c5cf060936960c884910369368e24a81b69b43037c2104d9f8922064423f4d9d9a0e11fa6bcc491036d173e30f85ce8bf717442fd4597801635e42cb4d9b81ca05140994d9980460de2671c08119c515a60218cee83eb01640fa409b8ad2026a6cbc0e11b2b0fd405c4d939ac202226c8c2850171363e27b84129a8b09646a245f78cca17da1dfc083077d363606e81b49b170b2419243c181060f026c4c3990821000615e80009aa300ac044456d8ada026a2b1c09b0ac6198c2a7806a9a93154c3014d438ac6026a2bacd4903e9001e02a80068aab030c036c05500d9001e0178066800701546a1400180aa000430f859703e6001c0018d50800301542aa85750001173632485cc9aa7002c04d8d530a75361e0cc82ca9b0b03bc6c04d83816e10826c0c05f033604f22f2c65f0bc935866b0809a8acb159404d4d7f8aa6157210dc2d5043535f613383209af701e410d4d6385f60caa2dfc66b0b7d091e03e80d3048e358a6bcc61f0a7d1876335861c8ad715ac04d4d778c3218ac33f46098cd618226bac291055535ce14882a98a3a0aa26b8c5210a6535be06886509abb033c6ae4d6d81ae06ca2ccc6630b31154e32f85528b7b19dc2de4d6b807e33d22adc6650ab53396287852b19ca195a6b4c6750a65359e66e862e9acb33fc2564d63808e02426b0c5630cc615626afc0bf046e0a026aec07d007a02422b3c567013517b632f85ec9ab703b42d3400180ce00040994d598ab6355e33285a49a0b020c1f880b88b4f169c04d45718cbe15c22d3c5691a0a04ca2a0c5410b4d194603e86508adf198c2b74d4d80ae00bc06181491a87019c04d8d430a9d16466a685909aab0614099457d8cca15f22f4c6630bd1354e332856482cf01fc0b3459581de04ea2b9c5730c9216526a8c13300ce353e2b78d4d8cc6153a6a3c0811a8d33f60418cfc9a9715042cb454d893613042a686428c8b19ac3224d498b2e026c2a0856a9a8f09b41144d45838a07ca6a1c6630ac5194602280908b7713ec2a3c5470ca10c7e33a8530863b0c7c059831c8a97152c2dd41cf839e074428b4d419a6e121269fc1a5091134f60ab81748b5719ac2d54d3b8a36109c2214d398a4a0e142294d33833a0c8405b847e8cd314ac2458d330cd119d633a854d8a9a199e333852a9a6f150c3114d2b8a3a34aa2a4c6290a9217641964d358a4614ca305c1ab065916d633b85b48a8b182c2a2866d8cda14aa699c66b0c4534c621584608b5b16b419685450ba934be33a86770b5134b615581cb8a56072c2d64d2b835234a61968d278ba6150e2a186690a55349609782c08cb319642874d238b063486330860a8c37186c33b857e8af715242bd4d1f8cee186a68ec5450b720b0268dc4531a33181c309c6770c25345e68885169a2b160c689c6610b59344601080230951343e13682248bc309ac1134431885210c41b5800b0bc2198c29c4d0d876a0f62211c52f09f219d433b864a8833106405284229a17146c21384408483071c120822488fb0d3c23e4d098142029423d4d07814a02d40da438d80c60e32682c6490ae5340e05580b1004d340628c84b119ff14ac31981cb8cc219b20e4c1c90396145a1fcc06307f20e3267ec3fb078133ee20180b899f303d421e4cf7832211ea67ac0d700e3017403841bd813e02b40dc41b7837a02840db4493892633ce1fa842099e302cc0dc447d81060fe41dd447988fa02d423c4cef80ba036c0384ced87e60e32675c52b065619a433585d299d3117c673c52b0c36339633b866699c709bc1144ce1839a0892318c66b0c61337e1d2846499bb19dc33a4cdb886a10dc0134cd984f6140266bc1cd04d607f266ac42b08bd334e20483850735) (ReplayFast.packedGroup 6 0x1ace5ad8c99072a326a343c62b0c9d11067038638864b0c9422086b70e361c54055809d0e121084207807d01022f1c6528233046a32cc1068c8c88831bcc38784590e1a1b0c34743258d66110419286cb08b21b1c34386c3884e311a192c32502ae006c0078459023a124471b469f810601f41ef43258d8611645c18e2f00fa006c007811d064a1dd43b2875d0d3e021c085812f16e50c9671780a9014e11bc192849116e91c060858d3a8dff146c14b83031c591bee11b8bb68df3188c59485428883110434d87008883110403e801f001e1b2c3b1874317061d6c043836106e62f0237bc4990a323392369c6d317260f145c646d3878e0f2462144418156029c220847a8d9f103c62446c3815200740fe4441810601fc34d846b084a2e0c22086cf0d8e1b0c369851b0dbb10346a04441970602ac04e807d003e003c20d837308821dac3ac873f010e10245e783630ed911065c1851b05de196c3078d3b0882044c36f83610db91ace35986ff0f061bec34d86f70df2146c32d860f084e31540cf8443020205ac71b4c5d8a3a315669b84888a8b151469d478388ba1c0605580a708f51ace359878302ae1c0435947838156029c041801b001e020403f86fb0d3611bc23585111c56047426987828e03020c03e800f010201fc62e8b9b042e08d43808c5505de3552721cb9b046a3152720ccdd0a612e0e041807d003e003c5c14e3f860632aa71ec3670955143e2878e3b8c1e11025cecbe717b605b45bb4b8386ee0f825bacb75173a0b545c14e0f895a2f9631a85ae97530a3c08482aa974b0a3c1554b9583be2e525cbce0f0a552e0e03e807f17062e723cbc1cb1ae51e0e5ba82170152029c3c1846f064a1e5c5ce4b7581022ea45ba816d02de2f925bacba900fa02045ba816b17491b8e21484428d37020c03f8b968d131b8c34481130d351b8e08581090dc534662948d24988f14a4097810b08aa34642214bd785562f4e2d98610972f10cc2354b83972e0af45e98c1b02e22e0a5cbc07d00fe311c5eb8171172d312632b854709f12fa632085c28b7716ec32b4bd98cae18d42554ba980fa020403f8b99189205c45ec47978e020c0c3cb44fd8cae151c27e4b9d80fa01fc5bccb9d16f22fa40b78ba89a3b347433d4b9d973a313271cc42919cf339c2304e3780fa01fc6258b9b02e22f6a71ac42107bd38ce1488d2c9c630be46944e2f8036029c0a14ba382e205ac5d14df99bf219b25eec54508812e765ee817117392de60b5816d16f138b610b86670b7a0b5a0e9c1d303aa145a20fc47f0142107a715c49108fd08fe02c81c10a710256069823f01290b960ca82e502c538a628f85309c4f0374712c1910171388e6078399181138862008390847b099411e8e1f838e089270cc18f1c31387602080708ebf126c25747339c3a1ccc1b2875e9c3b0d9c1b0874a96f70f1c1e28b7a9c3709ec6754e1984ce0c6a70bc08104da02e270ac0c500cd35ee02780268b37094413f859b1af5087612881c304620872709c19301ee050a2eacd130ba932ae10b84db1955384666e852e8f1f1264256476f89761c5e302862e8d5718a433f412581e2058a08fc1250022047a282c5050b0a01d403b817702f21c5c3c781a50d551c5e22c876f02161aaa375c5810c45141632d85c500ee01e4282851d05ba1bac17587169c1f161c0bc4e0d8a8a1112705c545088d0dee156850b095d0dc61b8801506f5140632b85470a0138261478e078b660aa2702c6090c6212ac28484409c0710cc2284e0185f60b6a6ffc299056d17062e08d131ae937f63048dfb8c4612126fccd21088537de0d5848c847309ec11c4df5822605e26f9c0fd02c537c62de857e9bdf161c2954ded8a3a199c14885bd05b937ae14882dc9bd314643334de7838e089a6f2c07700ea06a40bb4de3885211926f0c07d01a202e22efc63b0bbd377e02480929bbb0efc1e0834907c536560c880df1b29376e05f83c9006e022201ec03d0125376603f847108de02e400b81649baf064c07b81629bab03f414d81629ba7062415e81329ba3062c0b14dcf833204f26d6c4a71b59373622e847a9b970fd423f4d4584ce0a2a1a9c35306a2145a2b9c2bd01ca35142b98132849309246b745918382001c2c881f28ca3034c3284dc9849202426e3c03f00e1371605981b29b8702f4015806684bb09742b34dc1833a0c6a6cbc267033a365a67dc19d19f50e2619f83889b7f04f4011838c9b7b0d2c1bb4db5880636d267dc27519f536ee1ff83909b730d1c1c74db7819e350a6dac5351b2536ce14882d69b630fcc6d4c3470719366e01283749b2709d42794d89804207b26aac4d3094e07b26a8c1c903d935362a9806a9a8700f40384677867e0e2a339c0b7063519c629a8275064519be30c850e88bf347c22f406d8aa601b2335c5db06590d2e1a6834b0a2d19960338d4f1aa9198e0238da88cc318a4242465f81be106a32ec0ef0279196606a80908aeb01d46c9443180b215d2217c42f0861194e0c08d4c843701e410d4649818e3622323c1811b35190e03a8d5080d70154035406780aa019a034c05500d112be28c84ae83e701640f9408980ea022210ec0790439057603b815c8717016c1c543ab80f60eaa1c4c05b071104de02b8136826b015c09a413380ae04ca1d4c07b07510ab628e82ac8557)) (q (ReplayFast.packedGroup 6 0x1dba121c049012108fe021807083e300541c641c5896e1e5a0d6c59303e50596234816481630b7c120405385da024201cc331091a18a42ec4019807200645a2810109221c0a01cc019168a04045e7870280332d4c00c805d17c22da417183e7168a017c5a480e500c22d6c05780ad013e014c5a886830302032c5a186a1016215c46e98647026a2d8c15c837d0072026c2c481ad064e05ac1918dd9169900e6341805d00be2d24072806116b6014c12981f116c214f401c820d16b102c602e805f169206040308b5b00a6005c2b3825f04b205ac5b18e4f16bd006600c80c5017a0b8c1cb8395016232cc6578b33177902c600c80c3017a0b8c1ca80b1013e071420e8421047e0f5c725423f892a2e9a0e2c019017a0b8c1cb809f001a37245e341bd8b1e079200ccb45005a019c5a782bb171a00642488b4505c60e5c0568017038a38ac0de41c5815a005c1ea81bd978e05bc0de8b4118c500665a282e3072e017c61d80e500c2327c2a8854f005a014c00c800d199201ec1a1823f038a3234652837504860f7a5c6c2bb0162027c24a842085770aec5a2805f0d06153c2b7855105c60e5c016806100a631ec61d8c9f0c8e0604072813506fa0e045c6853a85770b8c1cb848f05752e360f885f4969f0b8c1cb83951a820b8c1ca8397175a33025a0c2e902c52cce04f800d17190b8e5a982e28ca709ec19842e380c60b8c63b400183120002171c2e316822d14031809f00c2017c0068b4f02d62ccc1cc8b8f0efa316c632809301220f54122824b18ce317c62b807b07ca308412c86529667018c5e88b3318d12e3e0318b3317852d3e0b88b44966702b404f8017001a2ccc04842e3815a018c02f801705c606040bf818318422d3c61f42e396822d140a580ad00c6018402f801702e239445da877d171e058c17082e3179a15cc5dc4e51813e003404983d707a6027c006809102d6052c061802d015a018c030805f00a6005c122824b05da058c6338c5718be319462d8c210682001c07281c50aa12d06031805d168a2d4c5a04243813e00341218090838b01e40e2853a96a7027c6d24b4f85c2058a5a0cb5300c601740b88b41015a027c031805d002e00340b58b4f0121393e1728b4c9c9b08dc0444e4b892a31d2724c1c103e5391e26e84b89c8b137417f8e289c6f18442d982ae97432d1c5d08c0a9c5f077c1578e2d97ca12c25a7cb33169d16962c585a49c57027c0068092968b04b45a28459188d381e63d839718ed35062478cc0968b2d140318c0a97c3123c5d64b8d87ae024a5becbe117da05b45be4b45968a2e345d08bad8162027c2104ba1872e303a5c6cb45072e2d2e2478c0e968b01745a34b43890604b2000c25f00012cde61b814918e92cd61ca8cc096670bb40b1477d8efa31440b78bac8efb05c40b58ba08e930ed42664741838210c2356c34307511aa63548b45166605b45a146a98d522cdc0b78b4a8d5305c40b58b348d2f077c258412d815a027c02e82bb025a1aa43a081bb0d2e0e5c1c98b65089e1c0c35646978d2e1d223a0c06300ba0064006874116ce0ddc702474180ba0064006839707261d0237ece0516cd1aa6349812d015a027c030805f03761c0c08086fd096a0b4416782f705421c1c38f86a90db616b62d68d74825b04b43a482ba8eef126425547498d5a1a4a3a0c37716c91c0e02f805d1a8104b60968b8d016202b423f412d8576116c09686fd072e0e64031805f187232fc0a3844f18151bf637a8741025e1d24056809f00be06d40d28c22825b1bf437a812d0e811bf615d86fd081e1df409687028dfb1bf43bb812d80be01740978b48825304b40948d529c0b0e5c1cc8cbe8d5b1a8420786ac888311043c74d998bc60daa6c5c51f1aab137421142bb816202b415d847e9a83310c6a08b4700be01746a6c1451691350602f8c4300ba2d42623c017001a0472621cc430292052c5ea4c4397ce051c6114bcf815a027c0da47458a661986330867e8e770cac399c5db0d011aa63a4869303561c7a352cd130c491a765e98d7485770aec05880ad013e018c02f805d084230ec6628b690c7e1a940a38c0f089e33040dd8395171a1d0409786f48d2f018c02f805d18722d9c0a48c768c7f1aa434983850d3912d6030805f090f0a6416742bb816202b404f8019001a10841bb86970d4a067c0dd8b8d0162027c210806300c2017c02e8b291876331464f8b6919821ccc1ca873b0e921bd43a78745090e149c15d84b5085218fc31246a580be017461d8b69029231ea34bc6930d421a945e786968e6701745b48063198a02c40578cc1072a1cec3a78733096e34342778cca979f1c3c6fd4bb78a4a19bc69c4b93890a184c3104b8d80c2017c18682d096e7043c69d443184a610c20c9c19302791e5e13081f48f0710446a68602880310041c6477584e2362a27ac0a5014614d427a476d86920eea3b5c257017e159a3b2c3570a2d11f6234847c826f062409b47639bba0f7a3aec75d0212044c412475d8f7e042c489475b88c2186e30d817686f70d941bd84450a1214342578be505550dee30686110c6a16cc1bd47598a160ab23a1c3650e7f126c255471b86c612aa387c3651c0917fe1da83e0879f195c2ff83ce8983136424f84c08e1b00446cc46f385fe0cb2365c04901311b1e6618b6b072a331a35bc51d0f2d) (q (ReplayFast.packedGroup 6 0xb3a2c7c1c10b2e163a12cc51f04b104d60a281349c9f1324727425b817e096a792c0ef16a504a602b81288b4f015c2d34135830204d2753c399006201a2198c5430cda174c6898ea70661382e28d8e0a97af2dcc1488bd69e47042c6fc4f2183463c6a230c42b02ae118278fc04d06e53c7613d8ee10d2d3c6e214810b0886348c69e4e2784d2389a768ced11e1d3c6605980b509e13c5e03e808307c13c56788846a9e27144c1664d4d814e11fa3e4c2fb0f9133c60ce83209947028c6784c8398862d446a68b468df7328c37d8c829e23020c788426584ca09a42674c8784ca08925dfccad177e08dc6434f118692009a136c0b7044904d60728134845b09b4116435586aa0eea6e7c2cf1b9e0b2a778c0a11de13c3e17d832c9c0f381c5a84f0d9d6a11aa785c2fb128d3c2616780fb81f6145a783c0a301420c82782c29d053e009a781c2a3054a009a780c3f508353bfe28a82ca92970bec17f894a8fdb0be43f64efd93560c0c4ab40f381e603d428b4efb814a02d40dd4ef9854a0b2a77bc291051e25326eec2fb187d0ebe1ef8ddd075e33f2716c28f03be0aa671682a89dcf09a477343db99fa0f6a35ec0190d793bd613282128647028c05083229d7f10a475f4c6789b2319a779c90906c623da298c27b0a6119ae3358e549de302942404eef85fe19d633a8c3e9ddb0d9c1b28a3e9dd714640ef8d648c3f136430f4ee9882e105405c4ee7851202e2772c51918a93b8e1b684509aef35dc22a4ed98a1a1182733c1e703d6009a2cec59d0ba5187e28c85430cce399c326861f09f608c476c4e4186ce0d94523445f88be18ba325ce410c950dee087837a9dc318e431885db0c9a0cac3cb84fa9dbf3b3c23d4edd8be618da76dc5190a852f3628c8bcc9db3126c261459f83be08ee2cf823a9daf14740ef8ed58cda344c3158ed38552142c2564e1b84f6386c756c54305ee193475685368c17182c768c5d5055515de2d585769d9f100c29b4ecd87f611ea21ec02508793b2e0878e569d9318dc2f9839e8c27184c3334e8b86ce3a2a763c977104a04bc5524ec586a60e32761c5191ccd2f5e0878bd6879b102c1e64ec18a3637e2757ceaf08d53afe2138a149d7b09ec27e879719d53aee00c87548b7709ec2dd44fd84f613f26fecdfd1a15195631486549d73147c52f4e81821e3a0275bc0a508fd3ad61fd83bc9d6706ac19842bb8a460aea71ac07d010602740558e348d2700643494e5b827a0b42698ce5b1a610efe1fd83be9d63127c26c84c29d5f0fec23f4e57851e34b266cc40f19b137661f080d50841337e3338d1f19bd356e02b8d5a8a5f19d42974d558a42355239dc4250a1a3762298c73b0a61376672b84508b3f37642cf4def835237bc0bd4ead89ae13ea755c27b09f53aa669383309d4f08dc1574ea5870a2d7a708c6670a3e13747084ea385920b9a750c1a9091105d60d281749bdf14746f74d2d8a3a34b274fc2ff1ae138260ef8e089d3b01341ba4e9b870a3a660978c388e8303243a04e97809e012c2284e098a3a382274ac2a10a2d38ee1b287431c7618da749c51b0a853a460ef8d009d1f0d9c1b28a449d1b043c2214e8b88522f72744c10b0f8d3a1e315878e97c3077c5f04e6f9cde18da29fc28f0a4e14fa742cbe5055d39362138e4d17492f7628d8bdc9d07146c32d860f16e53a065eb8b729cff09dc6754e7d83be1264707ce0f1ced39e628e8e789cf7011c04c4e7983be399a73bc28f05511d961aa87649ceb126c5ec4e099c1214aa739c5b3055939c600c86f49cdf183c2234e6d86ae12a2735cdef02e919ae33586809cd30bfc6b44e6789363592732cdf51be337c45a64e6387e21082730c1a90346211272fc1a518a9397605a83228eaf00643ab471f80321c7a6f5c1571bd506560ca832099cb14946724e5b8c3a37ea72cc023002a0482272c4e515dd395e08082aa9cab148c17f85309ca7044c28e8e32888b1114728c60f0c6d393e1fe826f1c9d1e5e26b87969c9f08b401283c09c9b2f4c2214e4b835205ea723c49917b138ae28f84dd0a5d385670a8aca9c53304427b8c0e9c2b13745624dd99a260aba6e9c4db09ca2a026e4c4db09ca2b1a6a0ccf90a2d0cbe693832e98d313645644c67870a12e2632c5250a7d317e1b28d0a8d071a0c54245458a36151262dc51d18af044c6fc4c3f89ba38a2610c18b01712f8628d811317992f3e00c86da979b072c1574bb9834a1fea5dac5b31ae92eb60d48669881e19a2375c1a9091a1bac0ba4b97888614341554b8f8a36044c5cb4b8d84de13c23c1c0c70f052d86027837496bf147c723476b80ea1daa20fc3f5083d15ce0c4857284b700d4726421b84b6086a275c3e509d52d660cb816496a7063409e477583321dd20c9c0f7032519c617f8d348c87067433843f9817a190a058c26d016109ae13583f8969f011c0f64b4d80ee01e46f54b49880609bc05c4b4583be08ea5a1c2a105952d06290852e96670c3429b479785ee14da3b7c0d101211c0e429881f06ce20aa350c68315061364543468389ba136c53f464791fe17860898a4e8b1f070412f81f2807b033c01e4589807e03bc08e44ed832e0492275c341078a0ea20e6c1cd0bc10b8e25283b309990b7e0168e14857f13ac05b84ec85771374298867b0b7218cc15f850b0975096624c878f09ba) (ReplayFast.packedGroup 6 0x1241ef4be5895a2f947dc4ea985223e72653cca7179208cc65a458b9d522d8a14acc7d187a05245b541e387ee108201ac2a101fa3742002c1c100b208dc01a80750b2600142c5853b03c60a540828d2c9c4f0b2c71382ce9f7f146428d8a4e9f7b12647158d8f9b1e2d7a613c4d3099a09bc279464b8c9613e25c3c4dd0d0d2e162278c268cbf125432f4b5d809a2d72042c085170a2e1a7ddc12f0aed3ee614882ac9f6f36041664e859d0a1e3a7cdcc6d185a05245ad4e5f842609c613881fc9bf3397c4438889084e04047cd8df89cbf11643cf8f9b1cbe22327dac1b719053e6e28c888e9db3042472b47cf893219e433d86310c661f3a76ac3e708253b4e28e8ed49cb3077c31885ab1da539067c185111e85054602b805502a12a4e7208a5506c62a4a154c291055116fe33c85bf0c3a3b6416c4c4187f63e6a617c6d31881309e0268e5906ed02160428b85184e08dc6174fb3810a08cc37d4fb18026008408e4dc5814637127d7c04d1b793eb67d6810b02261f027d6c827021224527d5c19904e20c6a7d4c9bd035626a24fec2f9060627f20dcc18f0372028c18d4be9813a029c0dc44c3842e3ac216bc4c317d20b5a7d3c045012515de084814d0aee2e927d2c353071d25664a589589eef3ddc48f4fa3804a0894115826f05c52bc620684f88eb31d6425644e595ea13945784d2f9cee34bc72a4fa186de11427cfc24d05da393c1ef4f9d821234b27cdc34907813e66011801502353e5e085810912313e560858109121d389604183fb1c493e4e61d8c0f028e2da27c8c02307753b360cb8ecc9f1f14541664f8d840e0cea7c5c19305991a1e24c86869f1303846794f8782261a742234f85833a11fa111c027094e088c7c1c3b509a53e0632c83e09c73146c71c4f7f8a260b2a7b9c11f19051f6e0648f728f931f243ed82ff06061f727bec0491e213d0615f84f307fa134a6a7c4911e81001e0998d4f000d01ae018839900d53dce12b85668cef0f9c1c986769e830fec7b94d7b87ea11ee247847a85cf0af40f941cd85da07341734c2987d2098c2b34c19802a01c2602c5d108210e261c9838886a30d442284bfd818e08a20a1c19902852fd61f28341075503ee07c80fa850313dc1404b9d830609542fa4b8987ee14d4247847e952b0d2c6bd406b818e01aa4f5c09107c527a640e8a95151a280c79089ca801300245ce49b397ea2ff41188c049343282c17d89d292bf26cc4f582f9134925464d08a3505f227a24a7c94f12be0c0c4d8494f85fe0bec4a747ed93660bfc17d89508fb71f243f688028f931f243ed4b85970a08d41188b88970b2e141198c28982b3a24416479b8f36042408588608f371e8c089879a97032de45c0800917cd2e06194800918052dee5bd8c1496ff2dfc60c83c917012dfe1e583c516fd3c2e1e28f409da30d241bb47c98f921f2a744c1131d11287606d8dc693bb0bfc78549d792fa275c17c8a12931327744c482f914393ae62908eb89cd70bbc08f4bbb881a12325ccc1a31cd5110e214810b08851c6610b808300fa020403f808717762e641d281570e31166e6078bf318062fec066859a8de71bcc3384bf1846a08cc5f8454d8a321532754cc73029230d25bec147180d2d5e1488ed0967b02ac053869b08b211ea59dc1a91d511df63be8b7c96732cec5ab8b3904622cf25abc233046a2d5a192c0a9014e0c9418d4d4d810602042694b5d889e0dda5aac0ab1a992cee59d8b55046e2d727a8cf5108d53dee06980929ef30a5408282aa9aff35fc1fc47cf8f1e12ec0ec81ef04251ec63d881130f9d3dde492840f11f13dd6085890c9ee711a467b4f7187a603541f8841c9edf077c22041f584a607d27b6c3d71bbd3dae0fe82129d4f031c7534f698f72044c4104f678a460c0c18f4f6384f63b82784c2c50a2d389e18c813c9b370b2c16781991e1204f26cbc51919fd35de276846a9a37004c6cd4c4b818a001a51cc0450131169606b81b48527100c713427f85260aaa017c0c504a2070c017823104fe16940f145339b2e14da278c5211aee14ca22fc42909360d9c25583a508bd127668584271a350d7620184f0801328e46258f62800b08dc00480050b26156c2c5825b03ca12741ae8bd8947305c47b149b3947226cc1818960989f02f40354bab880613ba399c3f307211bce39986f2973f2e7c0b7816b17552e7e5cf8171189d3d965ef816d17d53d8e5d3816b1735312e0b78c4a89e309d42784f618042046a7afc01f06e93d760e982249eb70fec234876c9eb3074c6874c1f8306307a7abc02b00d13d560b18f4d80223d327a9c29705b13d460cb81629e9f066c0a0459b838608c42cd4f4d80460dd20ddc0d7031a06ea7a5c0d703753d260a0813f014200440384f47835206943fa484d909a28b40d28802909b06a40d1884c9e8b0d2475a4f43876a11aa7a0c3e508253cfe02781ec9e7b144423583571d693cee1fd83ba9e73102c1b1868789f21a1c25545df8bbe12e279bc42107620f8279ac30b06753cce17b81ef0595363e31d867c9acf30fc6b3878e8ac703346c7422980aa158a0eac229044a07542664f3181ee2d625c6c4c9171917be30485ee9a3b148468e8d70885b039421684549e5f32f425b8cb89e5b13241de4f2b85220b62794c10917a9114e21384529e4f044c69645978a26)))) (q (q (ReplayFast.packedGroup 6 0x12d6201847e84471ed40ef880e82c300341ba8f4302c2088a1d6c00d1b590c567558edb0c9907a618a84e90a6d04b632a8af081f717ec1d640af8a921232056c80d08de205a003c0c5000d006607d813c801b0064177812d08b2003204fc49f18cd018e19f836a80bb365c3c7401786ca12647e4400d813e005c00681211b4a0172030c51508a1017e1478e8080bb017c02e8c830d25006638f8063096a017c03082cf051a006416882f700ba1d2c36d874f0a3211040ec8e7f0425018e738871f00ba018c29180190eaa1d2c0568e550cfa151c27d82770f9e1d3a056c4dd0e9d018e3ab871f015e027c030805d00323aec37a874f0e9607a4109828b05da02bc02e871f00321bd4056806300be0c6c38382f9025a32e45b18459188e1244621863e83d307643c786390b6639dc5e781e91ec61af2369c5191c8d198e0ab8d308b4f1334269826f1eb90cae3cb832a8ae715cc0b7816d17dd15ce5bb816b175d00f61ec803c890f055c6f6407f80fe3082233c467178e03345de4467817e0304659443b810e2dda118c231176110e62158ce6879b01dc6ad435588ce0fec1aa43b7814e0bac190433799b6114216fc42b140d094621d8439004d091e3698c2f17220f2c62242418a6e120206ec0dd066e0a2a11ec3630799086e4fd81a914e9062610d818503020624626421b843605fc0c38c248437307c60d420b99ae133a0ffcb7d16c5070e1358d47059506e61fe8f2c832b02045a4418b94862a3c1b28a968277028405a842081f3077c35b4047808e03e209acf9702261f1207ccbf9180213dc5ff404797e22dda017c0ab076e11ac67d851109a9000660782eb0002375c63182f3005e011c6ff402f85e60bac0008dd718c6303c01780f9056e011e023816f178d00be17580011bae318c607816b027631ea000c18b196604d40178c3b05d60bcc17786630ede35746468dff00222da47c98dd118c6000465d849103710006625854f0b3203140008c9f04d632940e182310435062e09a802f18760bac6078247056e37fc17982ef053a35746438f93194a386465d8573040e327a09ac02f05d6303c5e38135056e0a7c6e88194826b07a4607802f18760bac09a8cb3047a07fc6528c9f0316082c2b98cba8417063c19b8267090e0c6a0c5c20b1f2504d66078bc700ea30ec17580bf0316071c1358e1f1a1e09bc64f80b3049e32ec6658189057a04d40cac16f18c504d60178c0f18760394175816705de04d42d383ed0481062e5e38c0f005e05bc631818b05de04d40ca8ca50466303c01980bf0aba02241e1802f02de318c1758dd10316059c011801108d233246ed8375198109062348cc8832b154c0ca82df16d106560c58d6c826b35b47c9402f981e31ec0178171178d00be17782f318f60bac1538d5d16d2011c64682b71bfe0a7409a80a30142034c112831b1966329465d8329005d04d61798047056e0a7c63d8c0f012e3d5c0b58b5918c5011e023809101a231ec60782eb026a30ec6eb8faa826b028c05080d31966034463d8c0f019e2da40a582ef05d604d43f7816b03520ca4631880d1976059c2378194826b03440678c7b181e2da40698cb30176029405080a305d60904652807904a204d47d5c16b18c504d602a8163004604d42a78f86826b06042b785f5026a0e047cac38d19893e1e01680c30296019a7b6c0e1084138f61b38e6f1c793d7e28c852a9eaf0f7c12183d89e371884242471b89321c6a39dc5b306b21cea787c5250ded1b8e69086e2976b2ed431c4bd397a61b8a766c1a51e35357e0cb81668c170be4305469d821e1a726acc25b1ab2357a764c9dd138d3a260078f5e9ca3150c244c623035612226fdc1090fbd349e6938f0e982b01f41264a2b9d123054084891a91c3006c08d47bb9f2a208c08987ba8f67238451587b291c3042408588e08d3b1a7437143cf9d26188c28d83610812382c2468171079d379e28d851d11d132b665d8cad09ee32f26cecdf31a2e058a69cc1a316ad34761b28f869457044c08487e09093301c63981451869097e0e0800504bd1ffe3ff8a2b03462122669c84b03522002627cbd31f7125460b58f0e929f253c4a84b8985f63caa0a1c0f9028503f607e816885cf0c0c69a419d833a2e2212fc25f05cd158e1f485628d5b0fac35641e381c2078a1c4c3e7071114d61648faa86bb14d41ae4bb7817a3d5a5c6c02b189d25161fe8b8c928703547b6450f8a36143a1a8c34706a124f61a78db107bd24e62348ecc926b09bc2648de68dfb1bf4662492d8a263e923e1c4990f851ffe0d281a90ffd248e13c84df09f500e60d4803892073b7466946158a32140222ac455126a250c30a8623090a103c48149178a86103c6fd48d98e360d8c76447c39ca2342a387c1911b391bce18182971a39185e0d486f28c2b3b6c49c44559246240c7e38fcd128a11bc496842b127a14941c289390a3212643e18455176e34e446c828d0c2e18ec16781ef09791156481893d0a4a10ac097845508b2185438789169f9b240c4a1893d070a3ef449c4fcb852e34627e3c9231f8e149449e4fc99ca2317a7e3c459122e248c213851b024e3f16309845489df07ec2774ce782ae339a7e1c34f07b1192e26e851f0c953c8e213851b1e453f060c783350365394672884aa9e2b145415082a302c63c527cec37106ee) (ReplayFast.packedGroup 6 0x68c329432f8076116419789f70d271fbc22189f4865f00ec043851908b20cbc10dc21b18aa29d2197c51908b218fc4de880d03460cbc44682f31d5223f231fc1a91dc9021e01d845914e206a46bc8b1d14f618fc197808711fd0cbe13d832f0f2e16ea32ac01905a10a0e14182870171191e22c81b6816b029405a81b28c8b2e2c6158235186119061d684d48c7f1474728880e8c733a1c33642a983be0aa2305c2910c15184606c80708c1b23f43da8443834a3b920acc289088500ee01d82e902b116b60698096866f068c7dd400d801a0cda0cac00d032901fe006807e84a30034128402f801a00ba299c00d1e29143e0068e24898300346824487801a3df222fc00d1529110e0068d90887700342994293801a0a4a217c00d1e2110a60068f04874f003477443a5801a3c0a1b4c00d1ccd0d7e0068e1686af00346f04355801a3652198c00d19f502e600680b8804f003401342d7801a336a111c6450c7905660ac89ef00763efc4038a550346150c2e9865305da221a0acc03b1f7e088c17588e70226196c3078158844700ec1118a7b05d6241408982ed1126298c0ef88151c6e2dca111c03b1f7e0b5c11182ed0cda18ac32d860f0b0a0cc43da879f03be1e3c40843318346042c0bd8d3b11f20cc444442d98226042c3da42d785ae23fc4078e8314b90b5e40781a31d26174c3298086855b0d9c402422385d600ea10cc4270a4a1264287415b834604242d6403b8076116a0accd3b13e103e613d8b3a819b085c16b403b88de00ea043c2f3111d00ee01d8087136e293c17788f705e203e44434087819a00ec0ac815b0432021c47d888b10160a4408781df055a16bc31a878f14d1021e043803b019a05640ad821905b2088c7668443021623f444686110522077c73942d9801a088c16c830d16663b3c2398491091e0cec34f8ee684471e7c3da822302262f4c7dc42d988520b6434e86c311f10b6643488cf03be043c6278e8c843323fc4078bd714b9056e177803a82b326fc4dd887308520bbc46f87df03be043c746860d0c2218d42d98758819b0bc401dc08707863efc0668a4b136e2954527815911ee1ce439e866d0c56294467386d30f1e00ec0ee842e82b33efc17988871c3627ba066cfbf02b23efc0ad80cd1ca623ea066cfbf0199056e17980cd14da27cc445827b0b76135c29b82f7065e068c4054159937627144d4842902b2315c46f415985e6386c43941239f3a0f62066c42919cd021e0438123147e26d452280cd13da29145218a41148e187c1aa40cd94763efc52386570a8e190452087350e62290c26c86d3124613047588c4909f60d7c1b483a7043203340ac8e388247021c7df812302b6292c776835682b7048c7df82d908be056a16cc123010e294c74786d314fd048e04381231f7e0b645274123938626fc09189b682b70e943338d1f19aa29220acc15902b6354a1abce7514d50b6653c8a670852055c66f412388be26ea043c08702460b6451d435585e2221216cca3f02aa38e2091c355024627bc5278a5109323efc31f8707110d048e1aa8a4f010e294424c8a551496048c0aa8fbf0cce18fc2de8887090e16ec28684d705b214da1aac35506ce10ec7458355810e055471c8a6685b30bdc16c41238c7226d2043c35706aa14440438a3f148626d47df812313da0bc437a88848247291c33385bd099a134c26b82150b7622141798deb11e9021e31c835706aa10947df86930246292c52a8a4f14a2126431f8887090e27bc323888709d2387c11282ef002623dc04c8086890f1b4c75e83c519d1048e09183671d1610ea091c6391f7e299c091848713ed048e1ab83550d260bc409186478a6e343c21ec0210879048e2748225002600840914639937e26dc1b38654890f203c0ab810b173110ee3698a6886af3efc31c83a106ae28fc51d842919d10d5e1fd83bb06ae005401284870876292c4db8a55149e294424c863f110e293c7df84cf09ae16ec4f782ef013223dc0f68087810e055c5ca463f85e618fa21dcfbf0876299c5348eed1c8d10ee745842907f60eec00a80231f7e29ec35e888f0dc627dc091c88f05de191c091809908751af617986471d81121e1fd83bb004a08542648537090e343a31cc6390d7a1a4c523888514861b6c4f686f594823efc32b86350f1e077c17788f48db73efc37a46938d7a1a4c7df86db1d16295444386f513de2944383c6570c6a1e3c0ef82ef11ed1bd62a1864d1d56135c26846db8db6223a371cebd0cb6183c2148a5d19d20f1468546db949e26fc26884d70db60bbc47f8647010e055c6fa86e30b051b6e53d8fbf0b7627da35ec2f309a6125c31f8a3f136a28ec5208a4311ea28f421482911e1d18fe7df863f14ce292c52c8eed084e1af231fcfbf0c7e1b6c4db8a5111ee292433382910856319236dc42906ce1af636989010226383232ac6d3138118fe7df89bf149e29dc47f8a5d08520a446724639842a18fc29b81d309d20894243c2f3090e1a4c7df86390caa10a41b386d319ce2702349ca67149629a477686d28c7f085417b8f5905e618fc243ca3f136a121c47a463f9f7e1a4c533863f14951a4e7df86390c7e19564db848711ed18fe1b386670da616f44e08db3120118e64df848711fd05861b6836f02c117ee04c86cb008a11422a4cf9d1a19148e1da8db509a1)) (q (ReplayFast.packedGroup 6 0x12947d189709397309c05b8a3a9313028c05284f281530afc1d684c70152272a4acc2690515085e28c8216929726244ac8303129626b253fcacf18d22b3253eca7714f60b1c4b38eef13ed2596258878f06ce062a4a3cfbf14a229544a389ef1dde259253cc94f1292110c3e789d78a320d9472349539d86340452b88c906ca1264562494993ae126e77e82fb05fe252210bc51b164a085c55f43cf879e3b0c46443cf8a3219b43158a570f1e126c57f8953079e2a7a4cec51b133a2caa439c873088529d6107856c94d7146428d88248e071c0c223882a94cf06dc28c88f5163d296e05980a1148927fe2888d4d05ad25be47a8c728d071a0c65e409f9066027c4294873929e1f3c6cb849909561c6c1b2887312de0be44ff4a598c7a2d7a414c5091d8620a251fcd01129d01764a7805d0f9d1d5605181fc885302dc3aa429b853610a47d18a3e94af14646b24a53871a10041a780b70e3d293e01189fc949702cc050828a8c2b09ec30a4a498e7a1ff2523cfbf0c8129161458f6a948309ac109426d872209b426a43b987721c1a51fc51312e210a251dc2250e8d0c7e26e831e93fb0ee47a849cb894a1cdc68184f292e30ecc26947ed8a32146c56044d989b21fb2464ca7914fe2a146b38a86913b1a0c6538df88dff272c4b88a99113a1bfc54e41ff83fe30d23acc759118922ae4c989e115f2230471f8afc8eb31d644cf47978f2e2b0244fc8c9115617bc44f475996222b043ac8b0c93eb0d9465b486980fa020c04e80ab10d127ce71a83ac93db30ec65d82bd193d279622784c29387214c1b2882a8adb270c2b68395073233424e1cccf16da0e5c66646a98efa1aa41ca8b9f16ee270c0b68bde93bb1db461349c996fe2dec60949c397d60e545f6481f80460dda40dc12f010908f63d587af047a1e82406c815100a1034406456d96de0e4c5b840fb81f615b2409c81f1096102c40d44d5869e13523a9c75316b51a860a38c388447088c40946838d421a0a40fc409081e207a171c37106ee0d2417184a509a609bc175822484532ff411480bd178d190640a8811102e13744e144c1883a0fdc26080ab0c81135671084d493871f7c3e68f67102d1d4e64d8397193d1d1e7a084ce8e6f133c268808307591c6602683768e1302f40618ba68d831d4c39b87090d821c643a349bb8046005408e48d9814602cc0da46fd805a00ac5bb46a18d42270a111c2231029130e37e89bb166a2da20fac1c1000a07d2111c8110f3e187c40740cd844620e406687d106061f8a24fc40b11b1033641a87a50fa21f8c24f84d90199088e2138e3b013f027c3d5884f04461f9a10bc9d3042e229a111c22309851d0e1b28e6f0e85270e6e98a88896b3c6425a49bb9c0a0e4c5b2439f88160e7a4dbc04d16ba008c08e49b59a0e36824cbc66719ba19a44cb8aff13ca0bf4582450986ca146c32b8bdd0c6a142425546838d062a1a2f7c4991c790e7e1b0810b073e17bc223409f90a6027c42749a982ae2bca235c43313520d242354951971225446ba453f84e614da17ec303187d0b06215853e82630bf409882c085bf3afc16f49a988663c32441c1a511052676546840d156d25b608981090fe512f61c284bc92bf2c345838e45161d254e5628a910e36294a39cc739023904d609a8f971055251e01d8a5691f7267c4cd899d013e260a47ace611772289a06ec26701b90b1e01d8a7c82870b1c0a148df886a3b8a467c5190cd9163e02c858e8a670a94299488d84ee3eca40cc0c9173914fe28e853e813f149404f473186ca0d8c4b78819025e2a2a1dec7070e620ef2445c36506c62062442c515086e10d41b482b690e70d941b189c8876f02a41db486988420f72405c5151dc60a7430d8fa108510b7e16f8a049013069424647ed89b62c2a3e7c7ed12bd033614b80cc82bf09440af846a8f2f0d8454d47598dfe279a3abc36115391d56052828a8e9f11c405c474b81e6047239ec1a30352211a39ccd1101e51cd637a8f568e630fec383471f83aa1342383c4331aed1bd60508eb68dc710cc28b46db807e114230dc1190c351af623f819708d51a4e61d814916d107361508b431f16073231fc4031665186e08b8026836306c4306c289067517566b985d51ac516fe07782ce8b5f0c0c69a81570b7d110e2218953088627f44d444439d920be44ee896c83a7074c115421b8a322f62056c61b08c9021e0d28fba807702b401d80870c7e183428c821b0f6a0a3c3338d1f05d21f7c4048461101610cc3da8d2d020211443498810843718fc04380ad0d7a1b6c306821b0a320ae43718f4f088623f452d8109175204bc5ea85af09da0bc42d08577183a22340b682d516891b8e333852b0b6a16cc7e58ba911f11b6e17480868437086c46f460d901e3b6447f40ad815a18fc0438a7b102a241408482e9138a0bc444981df17ca126454040ad8d7a18fc043852d0db61464371830d16660ba476784d705e2183428c852b0cae16cc2a384fb04ee0cec0cf8cf71dca02b44de888d0212077c7dc46e38f9a233c37182e9128d1b8e0848e328db718fc4078a7111fe1b0e0d28c5c8d7b116401d469386b21b4a31fc2ef010d0cbe5d5853682b70be40ad421b9bf6395a043c03b010e27dc22c8692810f00ec197808708b2146410d863f101a068c28c85430ba6194c176888c8d3b) (q (ReplayFast.packedGroup 6 0xf3c25480270a2e113478b420b910a003428b8d1104150f3e1b68765079d132e1d685171b3607e416b441d8d361072257c4990975129e26e8eaa888721d44548ddd115d10d60978a1a885f1d5c163441d875a1b8a057c1ab015d0ee628c8eee863b113c4db42ad925a1352136c085028e2ce2132cf170739086e76883de8417117c15b411d900e0ab440740f580c211440f381eb13fd02a625380a8819b03d422c8371019a0adc0f58dbc819b0bcc17585150a260a7410d405d85de0bac066805d05e6047415a81e708b2110c18e84af03b2083c5238443063a07fc7df8141016628ec1058a7c823b033417782eb08860c7425782ef05d60334221831d05e604746ae8265056e144c14e8a3b016637146ea8b7884cb35746fc803f13b9047602e8459019a0bcc17582ef023a0adc289829d148104766d58fbf08860c7432084910b15033606681eb056204746de8dbb05de0bac066805d023a16bc18e848f14e9085e4198385109d082e24b8a56823b116402e40cd80ba0bcc066820b056e0a7414f845906e204746ae804319de074e21783de823b0bac17782f300ba082c15b851508b216bc0668513053a0dc410d831d03a6085c14f813f06b207fc08e809e8437169c51d83b1076a08aa105c05d019a075622c89b6823b33fc08e409f813e214208ec73f0eee215207ac2f305d6116421a8370819b0bbc17582f3023a03d415b851503a6075406680d71b4903366ae82b7053e04fc03085af063a086c132820b1092033442842659092107210dc0610b5e0c744fa820b857e2a1207ac11d00ba0bac179845903aa357450e83b901e9075617782f305d60c7402e84590b5e123c2b6411d85de0bac18e82f3023a0adc0308513053a16bc51d80a3016609940d98dd503aa35745bc41d592b2082c109411d80ba0bbc175831d05e60acc22c85af03aa086c07ac03f023a01c407a8d771de1086e1368a1d069e00fc6ae83e304221d2c24b8cad04362c2457083851971086e549821a84db00fc4c4807083ab16bc18e856d04da132c268826b1dea0752265c95907ee129c613426d863a16bc2b6810109b23dc41f8826d094e132c52d84950b2a162c535841d0cce33742f985090c57151441945f3904e30fc416441d8f5e270c543426d899e09b4135841d01c2084a136c4cf04d609b22d7c94f0f9e252400b894a89b313144ac89451e8207dc0eb443592e21c621e7cf8107b10ee61f189bb1d69018603082b6873b2214228426d8fe2025a115c0b30901025e1dc8a790425017617782eb05e6025c0ec82b503ce07ac02e8e3504da08ac1ce843512a60c7410b82bf0eb229f432b85430c7619e465e84d911f6257c518439d91be00341c78359073a0f3a257c2bf0d050f3e18e81b712de0c7453386570c6a12bc3af849916261ffc4cb88c884db017404b82b103d6079c15a82f305d60bbc1e78dbd03b209b47df8a7d0cae18d42d785ff0cb234322d7c78f138225a453485af150509b60ec843504da0c7453a813b0cb226742ff80df01b6059c35444358886253c4a48365147d0f3e17582f3012e079c13682b103d60ad40ec82ef063a27fc4e58359073a0bbc5338cff05de06dc28b8497095625ba0afc3b502be372c39a439d8886253c3e7878f0c6e252c0db87c90be60e141ce8c431c2605043be80a10121017604b81e703b20bbc175831d05e61064315822b057e017421a83710fda0f3c3ac8a7d1156229c20786ff06c2333a21ac2ef05d60bcc04b862b056a079c0f582b1086a0d2c1ba44359cf61144701800d086a10dc0b480ab17d21b041c6820f0d5118ae1798097083207ac0f382b503b20bbc175831d04e6272c43987ed0cda18ac1368a7514fa25944a3426d94a6129413649cb93fe1142139c3751e9a10bc25289ca812f09cc15b80971c6a202c22d4a4192b228ec267826514812a2e73183e084e7116c159809705de0bac18e82f30232045c0db8dab04e62a2c547858b0446113c18e8a8d0ad92a3e221844f0896145c49684c3151b04ec6e542739c6a0eb41398a8b0426113c13283b894f33574522ca1d07c509ce66b89f30e6e09cc3a3499d9e6e0f8a1dcc651051603841f1409785d6025c1dc82b70a2a0a7c22d84511e8a3d4423c43b98772116a2b6c56d07220e3c05b80a5004a29121dcc09705d60ee401283bd08f10ee622582b3012e0bac28b8e6d0e0e11e204bc2f305de0bac18e8a7907720adc289829d053e28ec05180b31946025c0b18b788fdb14644ce87ec947b0d9c51e43b988b60bbc17582f314f20c7408c81b71b56299c04c83b91bf219042c589dd80e203645df43b9823210641dc80251a360e3c545856c8773045c08c80a91a9a09b451d861b014602dc1dc807113ba15b2054c3ad0152020439b4a798886252c3e7838514f20adc289829d053e09b451d80a30166328c04b81630ef929e6221894b0f9e0e144a784990a32149420c8a790232045c76d866d0c7a18ac25c877709ae0d6439b8081075a13341a784c315171bd403847f184ca084a1a9c3531a063b122f7c7fb0fe61fc42f787fc950f32a46488235179525664c48959148a09cc10944c18982130a3cbca930f2d1c5e05b8e5c89fb29ac41587a309fa1fca256c49909721c5c25648a793a62b0c55f8cab114d2a1665e8a7f94fe372470a4a81957a2b0c26e8ac092e3) (ReplayFast.packedGroup 6 0x6665bc8a6b0442391c2848826810b0004042800f1e2e38d422c8376810b0004042845b0332045c08c844b13e6145a0ccc05d08b60bbc0db8f4f0002099415b844d06b207640f3820f1abe320c0cc8d0f0a45066601d853709ae08ac3fd87fd0f961fd42938198845708ac5338d01108a23d462a422b9a0208863f382f90fa9021602e800108b211bc11082b51f5e3ec467c808514f209c428b83e107c6084c262843a8443017422c803b1b760adc0f381eb041e0b8c19241d7874e0f7a09fcd230e0102c60fc83ce81530adc0f3834c81330e1461c40859aba194402282130eaa0242017c09d00e100061758000803b35dc73685168003000402e80a9053200bc042801d013207ac39c40998152000402e8299005e021400e82ef044207e40fd873913760044254851719e236047c7408580ba0a641778dff03ce07ac101813f059e145c6eb8f3c805f0004054802f056a021402e829905e60bbc11081fb013233c416680ef0d05021602e84330d36293c08b836903ad00be054800100ba0a647d282f305de37fc04281d903ce07ac73d83790406083c09f82cf0596145c0938dd705ee3c1c0588497005e367c52b820b045635a428d850309e22a92115c5210a3e2b7a105c6a9058d06661c284ac827f09441db8efe81eb017415a8220816f0a646ff81e703d6082a054c00100ba02a405b80f501670a647d880b281eb000422c8478816f000402e829905de37fc10182cf0596066419080b7045502a609f82b500020174179813f01ea02a40098015099a08840fd823d1e76134211ec40309e502a6000805d027e03d414c82f305de08840fd8099015203bc10bccf1059904fe177800100ba0a646ff81eb04060b3c16580b103320c8405b82750e6e3e4426840f5800201741778299010a045c08c85af099502660fc81fb1475021602e82f31bfe079c0f5827301e9018620788c0808f1444252837508a100761de87650e0d0006000801d008e11bc22d83bd0e0e0acc3b2404780020074237845b1c0611dc7aa846a800300740008047053201846dd86ff0832082401d89e508b501860238299003a02646ff40478002116c0238001023236ec20c803b089e342438c40478002116c0008dbb00761064684804703ce083c2618f4d1d120ac422f404785e60bbc15b829d04e2018411f821314b6351476f4001803a116400082990dfe07e410180b3056d000601d845906e200746dd848f00021ce401f84c280030bcc01d801d0002027c22c888b0922123c6af83711b76130c6db853e80030074179831b05de12442478f4f1abe00ec22c83711b760efc2618c431b6e083c108823d042e0d740238001010a102c1cf40479392011c4f4889f0e86225a042c001081627a40428509112d0216042827b028a1cc463840b39376135204cc2030dfd007600e82b3027e0e7409f845b003a0a7417980b301fa144c26783bb01321244004423d8f2e14fa10bcb8106a60e7c1b1840b198104fe00e829f053204fc14e85130a2a0bbc123846f149e1a6c0db82f305620acc0308f51004e09c41ac86cb0742010c01d84191906296c109881302c609dc64383ad099e135c27f864d042e17f411e841d16ee08d45ff441d97461d5a1d6c1b719a61d5a10bc64d0c9e18c42f884b1042e0e6a123c01d0566007414e85130a2a0bcc05982b10b4e133c03084e70ed90076123801d073b11bc22d437983d61c341bc801f0ad9091e00e8247022e046420e4247803a10cc52782b716c2380a00ec39d003a26ec78f82471b76116c239865d059e082401d832508b5091e1ce801d13763c7c6dd845b0076091c1078325891e130a123c01d073a26ec67c82ef05e6040451c8fb11b56145c24b80b308b600ec6dd8f1f08e611c423d8f3b09a2135c19284c30bde0194108839f048e0eb421a8962875b127c1a9439f90f6280440d895486a7282c1cf89e8864b0c943458a93095618dc2c2860f088e1c0c4ea8ab3034634f2192c3250a32142479c85bb112d0c964f4840b048e312428d8ec6803b0e7408b8119064a16242658e27003a020404e80a706a6082401d8e8909810c961ce8119022e0bcc22584590a2e0eb405383251dbd0e7617982b703d639ec6af839d1b76083c6de803b0d1e116a345c9e715822bcc7908852873b1a2c15b82031c4e006c7a6839c8d170bcc15b8e7b03d6083c3458dbb1b7a116c01d8d5f0d1f1244354468b856e080c10782ef05e611640db8f4f1abe320c22683250d162dd4347444d856e07ac0f382f3110a03fc226453f973e3d945bb427183fa09c429f47578ae6314a18dcce31a8e14da112c31b065d02ce1128d0f016602dc27482408e973d6472785368777005400984e909ce08941dd84d28e7f082426147359026203238cc07109850f3e08c8117079d1bfe713861b9a22366a26ac4a91a81088614c82cf1b0e13520ebcdff022e04641d6829905d60bbc2198a4f0c3607e40eb822119e21b0672d819b05a11a0e6788d811e2519660fd8cf0899b09ac6878c87099a0b42320c119022e132a2f9c0db042516be05383b71a9a04f478945958406373a26ac29905960bbc6ff82eb1afa135212ccd671e6609622c4c31703f60b2a2b6c1e704a227f41b444d98c0a199a26ac2cf099b1624109444d875a009c3b284cd09a613a4112434d8a2e11441a684a8879f))))) (q (q (q (ReplayFast.packedGroup 6 0xcd40b68be683171e6c1a68ca68123303c60483931815022e174804702b20334185801905ee116408f802101160a7c6ce822b1906088c116818b07220e3c052801501220022116cf3f0666084a115c3350199022e0ac80cd0616006418482f7008e116408f82c5040e3e9419a8c830446062c1b88dbd04560e9c045846d0171062e15f84590d8e29fc1a6818b0c5508ae1b88dbd074e01241d740cd819a011a0acc04708b2047c01082e9019a0c241788d0f02b236dc10484910e8e165c0ecc1930011062e22c85190456062a0acc047019a008417482f11a1e0c2c184822d055a056423682f103b20334184830b00420ba4687822d09220ab42d68459023e059c004434d826a28ac26e8fac855b008410981ed0e8e004409e8596845b033401082e905e2343c156877508b2047c0ec83710922320c11684c3080a0d343ae862b10490d3622c818b05460474190c135170e3eb2116c4590f6a203c40381130315033607e820709220cea054c071047e1b6a023c0cd05d20c2c184845b0642011c1168478808f0bc422d82e90152011c23c43219f0a0332116c4330459033606680fc85ab301c5fd8bdb05aa166a18dc53f0efa0e4c2b98c530ae62e8c5f1430794e20e1457b42eb869e1ccc6dc83d885c712143558e2a85a70a7478986590b2d0b2e28d851d122505ee68a817a8583023407142b595161062142cf9906a108ae09a8fad0cea28aa110cf1309a507ae0ab8f2a8317116407a800103160884284854503d6298473c88f8844314643368633058208ac165418b831607642848545147a382a0f5c5090a8a22220ecc02101ea0a140f5418b804203d414280f508b20ba4000811f0042146411081eb031619b431982cb03b2343c13582b4859722b445788871152066445041d986e207640ef8ef3136507ae07a82e9044211644b882b103d61202160c4551232245430f88608317340452b8499031502a605283b101521c7a00cc0191a2204f2116cd9d045903363878f8c808f0334116812502c6004402342b79f32237a15acef91cb5022e037808b01c50ace2198f4308ee37cc7c542b1814a0ec420a8f56850b0ba41428333040e3dfc51d41eb891e07aa151c839102e20b400b8858853f144428a8d9a853b064c0cd822c8537116c219800105323d0c5c2836f06da064c1d282cf04123ed214ccd0d0bfe03546794275884e11143bb423d902e099440a4161886608f47a185130dea064c67982cd02c234ca139c63d095d099628c8e1084a30d8c481871a848f0d3c49e83e08387103c6aa418b83160d9c0e1423d8e923e0c7a186f5032e0652116c4331d5d06c60c98f4281eb0c3431f8473036203d405c422b83be2f32047c08f001908860d78f34842f0c4c5a1420d81023052010c021054607e46e7420b9a363d3424341618866058468641eb876a15220f3c04b1b12046a0eac4990581074624c8eea838b126426e84ba83870d8c528419989323a920afc81d104a0d84407411d9116047207ac30d166613a40fd80f50ca902161528084825b00046a84123830a0f3208cc5210e89033621980cd0dc5045e183822c81fb3be436040f58a260c342c4832e819b37cc75740b78f42042442f40b3876a1d242018c26816335fc6e140a987ee3d5a04fc1c1000a071204bc43d039d021618c813905a5018604683d509a2017627484e7017100760968bba80030bac030805d010a000400e845a80030a641798001022e02c46e74085803a017403080011c6a02dc22d401d80c201741798299038600041778459010a0afc04b8101016607547d880f5003a081c1048739084a01141f183e1080a12541d0889d013e02a42848a7f0a9a283a054c20b0a1229fc2a68aca813f0afc7608a7f01fa2b0c4d085351979025e14c8dff0406186c2ca408580ba116414c80610dfe11bc10180b31bfd0176042845b00c20174042800108de123c04b81d50e7226ec02283da812f018402e8f4f05e61244042803b012e07641078c831052027a04bc05d091e11c4237800105e60adc14e80970ec609c400a8db70122034c109409799fa123c091408580c22cf4042844b063a046400082f308b20bbc53c82b505660f3c28b81d1012e084c0518f8913d50216000880b110a02a2030c061019a116a030c001019a021414c8e350c82021400080cd1c6a0bcc4b880611bfe079c0f5836902be11e2066c061010a0bbc14c8459019a03d40fd81988417146428085090cce09ec66e84428333361410b40fd95020a5427e40cd80c20214179800108b2033478b8971071e0bbc14c8dff03b207ac101820f06d20b3c6cd82cb1bae04e424b8f07036602443548fbf14ae29ec4478a7713ee082c26e85ba80c303f422d80fd010a0a640008e350c82021400080fd1c6a00ec6dd829905e60bbc6ff888503b208341018517059e125c6eb8f4314ae06dc47a822118de018451089b1143228bc0ab819880c309ec03088bd116a21dc33188c08443279c58489a915c206661c28c5080c309ec03040fd8002021414c858908b22e0c23983a7007636ec17980fd1bfe3ebc53c84c281fb079c0f5820f05c6130a042c2f3000225c402e803b05de021428a85130566169c04183fb076a1d2c405829b01fa133c22d84e90c8612447a78473091e02e4045806f07c6320c1ac81990ff61fcc3fe80170fe9) (ReplayFast.packedGroup 6 0x132427a421d8b32029410e816d097e316423483c082cb000c64f83c3078e32741a4837481e3010c06a80df87860f1c64e834902e20dcc2278bf681ab096c044c20f1901000e06a80db17662d6c04480031b8502760b68c5901e20592001c0031942388464d80031942036c5ad805501be31b406a8bb301c2325404e83eb193a123c49c819d82da316204ec54f00ea20640ce8c968113036c5ad80df18da028404e400381b62d6c06a8bb30056037c63680bb000608f4359808900d209067cd814b1b0a2fda044c23d19360fbc0708c9504ae036c5ad805501aa2ecc03a80df18da02ec2a780890bea05fc62c423d81b62d6c06a8bb301be31b411e816d18b202246e1423d81b6037c05280a11b7e3e6a116cbb7013b3e6c0a5823c811315442ad854f000632640708c9504ae036c5ad805501aa2ecc015807501be31b405d809d103217d464b8181185a03dc04483c91e623272044c08904660b94649409d8142028c04e83ef07da326c64e847d08d20e9c68440039b62326c1f780e1192a095c06d8b5b00aa03545d9802b00ea037c63680bb014208b43b5855300063e1c7cd823d8cba2fda116c0df18da060c0bf8181192e3164616848f1c261bd41898dd6845705c45fb42299b8214da0fbc1f704e1088e16c8807021223da09cc1391491088626c84b8832b0d7c0ca8240843f0584295417b82122ea40d2817a842f0f4420c821588b20dc2105c661168107e628c82ca83b323bc3e081ab1265004e0098f60839b01e412e41c984222dac25b820716b502ae22e8478814f000400c40818002006417882e901020c2418680ab010613cc38f408180020064040801b0106029c09e82208373323c65a8237179103360c4803b151203346b886791db629ea066ca7b00762a24066896b05fe27ec17789050372382444941b980762a24066896b05fe06e2066c2f70392271401d82a114f6146454482cd024e033422c829d031229b4290842b1f89033615082cd168629ec52a81cd019a000410f890517c2224a0e4c03b15120bec4fd82ef120a3aa440a41b985e227ea0d8c5ab0c1206e20c4c1b1031106e6155850d1d1906c652e8a5f0076299475c81b1137206e453182fb0a3a0c7a0dcc9f1036226e41488a5f0882077c1788888836300ec53282e913e2297c53184dd062a0bb44444189800223e20b1c5190a3a23fa017c00f005d05862ed85b30b8e25420acc4b707de10c20aac2531c9104e639e81a51451046e0898e0a81ff0f941e2864881e70e4c76a40ef887a072205bcf471061023e29b847300b9022e008881e810b099c29b406187220e3c0528c18809b0a141c7404b80aa016c5b340459c52300a01ac011054a36f200ec2530039003640b8859070a20e2003c00d0076001c02280351b76012c01f804d0426130c023c1e308750116006800701fa0c6414f845b004201140308e03008e010c7a685331c4d01860228019000e085c0db8db71abe0022022c007042e00640db829f08b60084228804508ee011c7a68f5102c6082c0044047856e3e8401383a5008e06c41674045800e0a7c22d8021042e00642288045009201847bd85fb0496084a030c049056e009c042804705ea09140304045800e085c6af8019011500d67cc811b074a16fa006c019000e0a7c22d8479053a0b442cb8e951a65001e00c8035000e00ec6dd8209040e080c0ec80070412116c6dd803b03f607e400c82b7001a0c7422584c302b204ec14c8d7a801b06dc22d83c304060824176822f03f607e4006835906de11241d281590a2e125c022847708ea0acc14d8f4301720bdc2918155011a085404788f5095618bc31b85bd0c520b6c3ee8ea10fc9023e5a880b1174d01166af836f0892009c1d2813901fd001e02280190406081c104841903f6001c08f8f99071e3a74261816108f21bd47d3824d011e0bb408d80290dea3e9c7cc8e9d023e0a742198419098604040db86831ea213b46788517037206242c5828d052a098c05b884d1f520bec69688e6816f31dc5a88ba718f60f9c03a8228811f03cc17682d2800f116c6dd81b708f20a740038222808b2a3400c808f063a3e640fd83e3008a046c1d280ef059a0bb4678408f88b6080c10481f9016e0036047800c816f0adc00c81f906de0b5c01380b7008d088e6418161901e08f4408403588b607ec0fc80190412081c1018035007636ec0b081d98832130c7a68b851b0206dc003c41917420ae47038c830e6a2da46598c8d187603940c0800683172cdc0a48395187104e616481391dbd05860b08515086e3edc18982f482c30adc0ac82f506263a5429b8f13098e03320acc32f09523c2201ac035086611e201ac035054211e414e82cd06220b84757411783b2320a066c2a103263a8a05bc16108f1022e0db800880a30fdc2794047854a345a01ac01905e90036028800c803b00147244019808e0c3407e8207008e0ba4178830d01fa09ac0fd863f07222ccc26b8021007603d4193833b033e33dc0c8835506ae169423384c31e7e00647c782cd006a14cc014804d05aa022c3cd8fa10039022e15c8b390df6191413686651c85007605b801d116e230c465825111890076205801d1f261ea200cc193003204f47208f4c808f0bc40ac80cd0616008408b82bf008e116408f82e9011636dc1088209053e36740c58bdb16ee)) (q (ReplayFast.packedGroup 6 0x326c1a183eb1932024c1c5803d00c6020c06180c9192a078c0e4408380c60fd40088c9d1b76326c1f58343193200f4041803117ee016c03d800302ca159412780c500fa02e4011c19700450316001806307ea004401e83e10835018e0088c9d1b76326c1f58343193200f4041860101260e2c02d807b193e032c785821d049e137c6508403007613ca01ecc99002232740188bf70036120c2478c9f00c600f45ad4093802232746dd8c9b06860fac2f585ed0c06020c241848f193e032c1e28410810717dc0088c9d0006024c64f83f508360f0c04183a8812717dc275808388ba00ec23c40558d7a11e2029c48f084100460298bb3002201b46364053802231b40188bf70046000c2348b5900a6357a008c0cf176600441f883d30cbd004664f80d10036024c64c80d916b63a9c2ab85d10a9e17a42a980c700aa033c5d980030cee03746168b53018a06340a0801118b201dc0418187192e0fec28783171b3d020e1f380931932020c0018567049e02e41fe8ca1039a137c12b8c9301e6325404ac3c3012903761f3801b0126326406c8b5b1d4e154c06380550006124449c850f18b2093c03b81850acd036606780d59766000c6a140cf80622fdc6a780ce81a30d3c64d409380622fdc0498bb302e205bc6368d4f18b1031607b8b528127012400183d50125014e0088052818305c45d9406d806208aa01ec171007a2eca031cea71a9203fa018c06d018200c464c844f068e091c78f40318062031403680031b8e2d6c03183e501a9030601880c1018b123c64f40c1880a000c7d3806d1f8636e4036c0030062371c5ad84831936030464f875307ce031c0318c99089e03141e1841100da180a062c0631932031c01884830036000c6ef8f1f17660d245db8c9d0aae0f1c60240c1891e00c2031c0310906006c0318ea71a92192204ec0030fb609546508331192d01b65ad801b00d9018e00183c3018100c622d803107860312018c09d193e113c64c80d1087e006c0018dc716b600c475385510bc6018c1b58c9b06820352068c0030732371c5ad40c5889e326404e8c9f087e006c00180c51936371c1a78b5b193a0e640188ea7078a0d0406840c5889e326404e8c9f07260312068cd990aa1031600d8003100a03061e58fa7176502760018f01078610fc00d8a1d089e2d6c64c8031013a030464d86b300c6179c2ab8bb700d22ecc0628249192903061f981b705de0adc1c6409d993228745ad800318da027435983f3084102760618031003601a42a885e300c60dac64d833d19d901ae00080190281006e00d8c9f01b231b400184928037000c06c8c6d00d6006c0d9406b81b20644636401b80d6006c06c8c6d000606bc04e8b5b018235bc3b78bf70022051c09e8c2c8183000c06c8c6d00d606bc6d3409d9b4e3572035c0d918da000c0c881b480370364636819101b231b400181b30006006c64c806b185a08fc5ad814717ee113c735406b976603646368f250326033c5fb4041800608fa00dcbb30182000c1e5801b07260e6464d8b5b041e01c41088c81002a325411b825b0802157c650854104ae0a0200dcbb3079600dc1ac840500820274068806b010632741ee834106d6000421f801b001e1b7c090810f17ed01ae13b8b5b00aa0f2c01b80c100ea03646368b2301e201ac3c185510aae154c241855b0ba20fe4209822f1b1a195c06e817d0a8e325c61484fa81a301045ad8bb30bce034204ec04116b632545d9809d079615742fc860307f2096c2b1822f046632046508c93038e24d41378227193a12fc5fa40419766037c00a804119020f2c01b80c10422325412d855d0ac217942e885631942100464d83e700c6104421f848308b503c61f482931941036600180d916b603c461681451b8e2fda078c19301e2008c5fb40f181b22d6c01f80df800601c206cc065033e090206ac34f193903462ab8b8c819f05bc62c40898306060464b81431859008e0b58c58800736ec64d80cf176603440448c990006327c1e580228113034406b8c6d019e2ecc0018c9f0086037c06880cf176636ec64d8023804600ec06b8c6d0006327c1f3802301761bd4778848308ba104430085f7011103460678dbb1936008c05280d118da00ec6cf40d197662d6c0018c9f07ce008c05d819f01aa03642fc860301a23264078841102da0f0c1e38c591eb63272078c003193e120c684845d01120f1c64e84690339022605081710d5a0222068cbb70aa2178c2a785e900560f2c1c481710a8a018a067c023019e03445ad8c6d01b215542a780f100460332078cdbb01a231b40698c950006327c64d83e700b6008c27b8ca101e236d464b40f185ee0ca440c833b0e410366636824116b50356032819f004602842a9822c813b154c5c6408997ee027464e4023811238846508003193e0fa404480bb014a02846dc834f193232741c6839900f60f14011801516b633d406c80cf027a31b464a8bb3185a035412b805703023582044c003193e02ec3a98c9b01b2033c06b805b07ce0e4c64a8bb318da326403a80f10ab602246508257043b15940b2c17f030231640c98c2c8113036464a805b0006327c1f380d718da033c5d9807501e2156440c8c970bba010c0b28089193a0d0c1d584bf06b9022606c8c9501ae31b40678bb300ea206464b8349047a324c10e8088847b) (q (ReplayFast.packedGroup 6 0x2d3407b409d8262050404e40f780021bba04ec45d00e601dc07b8001013a1b62098c13105e60bb409f81419bca161c3168ea0827f01cc03b86d90e0a02765a685c50b0a0274348413180e601dc03a81310e560bb417987050db22d342e285851bea1164391413185da04c403482f30dae01dc03a8b8f08b21c2a098c07700f23804098807700f238042e386811bba1412098c5c50b0a04c417986ec826301dc03a87911bea11643b840ff80ea01e411c859d0ca501ce07f8072824701dc03a86850d9204fc6fa40ff85de116409186e10d32042407d80fe82470bbc09085831a2634840918113172d048e01e87010dc9048603b80751bea05e4082c10b007903fe174870a81f717045a6407381f603fc000807300ee01d403c803d034a05dc2bf85bd05d21b5c16e829700321b5207fc0ff020a0484000807305d20064378412181fe01dc03a8079169a170c2e285a10b0a2d1404e86a6820b01d40bd82e900ea01e43468b4d0b8616845a286a681ff01dc17882e90d0a1ad46f8809c81f703ec17886cc81f70004041807500f203ec3518109047503ee0ef878a81ef1ca4397846f0e5503ce00788e081e336bc7c940eb83221692074c34f19da0f72071c0a31b05017e043805f0021032e20788088047008c3d8408584d20212059c1911e95018e031879d03521ea2031c1a31105015602a86dd00aa0f0c20680b309c61384241852100c614b423c841f08ba032c0d281a70342038c7c2847f1656065c0cd83031636048c58c40e387f60ffc5978b2d00f6016c1a180fa819714b424180550786107c206870f164102ce290842280c714b425f84db0a5e107c25a8b3080ab037c02a852100c6146476d852f0c46136c69f885480c70254583840f00c5015602a80df0166188c69f884f0a3210e441f40b381be187476d846115dd0156065852d09060ed4059851100aa1bd467984031eae0f7c12284d081bf09940e180948197037c5218e2b0cfe18a469f80ca81bf103c0e184850c463b6c54b40dd8002245206ac40f05c5034606a80cf01a21f843368d210fc6317c3f340d181a2116403440d58a3a014a068c7e70fd6146448b80ce80bb0004003402581a2017417680dd05da033c17b846f0a3a1164012852b0a12171c0f587e080bb034406f846f08b214dc7678b8308e61244247828300ba083c125876301c6023a02ec473050611bc06a8db7011a084c02e80b909de07da06fc2ed01bb033c22c82a301121fa472988268113022471540d9811230fa06ac24d1f3e105c0ca40d18f4a033c22c87a301a218dc3078c5e81a30d943bb87ac819f0334065c0cb05e21e7c17487df05de00f414880951ede2042065c7ef019600ec40b8001007a1474777881081971fbc065879f04f6000401e803b019e1f7c3e682a1102e02540ef82591021033e40b879f0fde17540ef809481971f34000803d0d2a0bb43ef8291000e1164793880680ab0ed402a40c98eba0d8c1b2811d02122422063c5430cf219c2062c5290261030e11b8dee813b04240ba4095813a27dc17788ff05d226fc1488d2d013a27dc17788ff0bc202544b3809d13ee0bbc3a680c188b2001a04ac0c1012a26fa060c09d13ee0bbc47f82c705ce19e42d58ba9101d027600088ff02c60b1c33685430a56344c2e985c7012a25444df409585d227dc16380cd05da223c00081630b76137453b409385da01a2044c49909ba19e433d867d0c6218cc2a3877716be0e4c27c407d8a4e137403e408391fa1ba40038dbb1266247c1c2803d11aa3d3c74c407d85fe14c2036cd1f08c501a64de89e1000201a438a800680d3278c03489d7002101a600088e50fca01b44ec894d025e3bdc1538529137a2ea408485770b5216c4034819f0b6a15ec6d5844f1f320b0c0a78b37031607bc1cc8ced13d901b677b87e5129a276417b8d190b6e16ac5d440698fca25344ec812f1e9e2f52031c4db0415014e000803d807a1efa020c7c10f8e1ed43e280410f7a103c6aa87b8808311643da87bf0a121eda01ec7b50f821f1428c803d122e1ef201ec7b9002e11643db403184463eb41c28f68805b000446d4025905e20fc41180171079008e085810911a10056012801503d9004601188a500220bc4504402380022444016802313a100b600882e91411009e0c785a480230c9c55d800112222ae40088ab680471adc0ef8ab68023282428c8ed31bd21b4c2a1866d03be18143268d13114a248c008802305da2742011c1e103ba12643b387691aea29341ad81050a76164c7248aa30a4a12f2008c5191bd216f476981df1cae00444e882f91ea605ac694401185da2292001c01118da000c6d240119b760044011806d01aa1d4a011c00300370fd4029401180622fdc001803d00c6006c0188bf700822d6c01680c300d2155c2e8854f0aa600f46dd8c9b193e01b45d98049002230b40c080230105004601e806d1766012403e8c9f031236ec64d8011193a0fac1a1801b00622fdc0208b5b005a030c034854f0bd20e2c29285570ba2154c02d807b00062c8c0cd808302fe02240c18c59192e03dc1988ca1069612cc01381bf0a7203a4075866f0859020e03e8011193a0fac1a185e90716016c03d80030bea093c04e80b9192a100c65081cd09be324c04a84128083010401e406387ea123c20d83d7018100f60088c9d1b76) (ReplayFast.packedGroup 6 0x448e897f15a220bc0b28ad4812b000404a88d3007a04bc37982e911c5025604a80c7021200ec41f80d51081031e3618e570fa502560008083131620ec1478ba90b5216d404a82e900d1006e06d801a807700040a0803b019a033c0c484590906031c1118d750b62183c3808156812b14841818d24807700ec17480c7138100ee06389f900760504063851d012a3b5c44882ed043e270201dc0c700762a0a0a0c0c71201033600080c71202031c066814113f21d440534141812a031c0a089c11dae0bb44484141807614740638a8305f63ae46b440cd8312050417780cd019d05060638141000224020a0c0c700762a0c4b4814713f10336063890112d2021c53940c7830600ec04a80c71ebe16cc00089070282033a063c095007605fc06381d11129031e04a81850d7605f428c85430cae193433c80c7019a058426e84fb187e248c13e81790602352c0a740c78a32031a0c2c09503a205fe0be80010076241c42e8edb0c9a129c066417d82fa0bbc0bf803b120e060e04a8265019905fe066817f0076225428e8e1082ff074404a417d90f2025400081d111cd05ee7568cea82c33ef41f38d8a82b337740b0868082af29cc22c8a50828f1474063412784a6056207dc11f191203245f94035806a05ec5604035957a03ec6dd812700762a941c28825187211bc556848f006a051c150816913a6055c63041478076389c1048b670986051c7d78c0a806b00ec15280350e7e0b3a093c46f155a2af401d8aa508560e14292800103f2049c309845681f725dc01d8825157a2a946dd80fa82f7004401d800103f2245a0b2cba90d4a032a005c4a3094206f40054097812e09c203bc6fb00ee08c45de40ff807a042c48440d995be036455380fd8a12062206cc0d900021dec06040d9800224844c2828f1a5a042441a4089941a282c0448a13000223a406c8a110a321c9407e84d70a6e0c4c4d582911ede21f44f780ff0a6e0c640008471091e0a0c08f896d008903f60448a13000223a406c816505da0c4c43e80fd1ede39640f7850704e505960448a13000223a4508851913560a444f7816508de281416f8f0e81fb03f406c4089811227ba0bcc51f09ba126431a863b0f1e055425d40898112284206cc957141a282c06c82ed10fa000473e88e881b305e45058a0d13de28444d580d9142600042378d5f11d2281c0ab811f12da2f6a06cc49b01b105e650889ef002200046f3891682ef2ac426d8ab282cb1b3c008415982ca06b2036c06d02b105d6036874082e701b42c7416f80da354a094c06d02510596036853a82c701b429c409b80da026a0a7c06d0ad5002e036800a828701b429e4141821235d417689c6827f11c40ca413183be383a091c52d018504860618a2101eb030c41e80ad00f2030c3c08ad301ea2bbc6dd898d01f73d3c74d40f795e6030e07b80c301f62aca07bc017018603ec07b40ff922e004207bc00101ee14643368d13121e0bb44e787bb1ae903ee28480ac81ef01e400080f701f6218c13d8079000202b41b28ee10eee24aa07dc0ad00f203dc1b280fb01fe18dc3078d0b116103fe05683650eee22fa07dc0ad06ca3c7403c40f78002243c09088a2802f030c07d8001002e243c45181d1155d005e056800101ee03fc4958017123903fe05680ff06f503de07b80ac81ff02b40ef88bf002e22c207dc0c305e202b45038a23002e285207bc82f002e20fa061c0fb01ee03fc06180f708b220ec28c8bad015903fe17887f681f703ec07b80ff0f4d048613d8e59062a174c19540ff83be146431c883e81f7030c22c8001010602b428c891681ef116407b8b3d00b903de22c80c3015a146407b891715a103de7a78459015a03dc4c5812f1b76026457440f7922e02b2061c78508b201744208ad508b2263c000892f010e2baa056c03b00f302b455a807915e902b600089310f0e116402e845915da210c56b8087132101ee08781b080f301e4000893080f329bc1b2811a80ef1bec4468235190901d6793850d18b501ce1c18387031101b603980770d2201b435c807500f2000436c81090b3e1cb203bc06d00ee01ec00086b080f701dc036807b0d9a37942c3862d03521b4435f809d881e123203dc07700da116409186c480ef027435780010dda068c03d807700ea04240b985830b0a344c2ec82af0f22030c759409d80f601d403c82390b4616842c285d71bca1a74351407b80ee01d403c807b013a1abc11c85a30b0a37d422c8698813b01ec03a80790346042407f859f0f2901ee000803d034603fc376406d81f6000404e8073024201b43bf87291bca15fc2de80f680db01cc07d807700ea01b4395872708561d6c0d2869080db03ec03b807b00ea01b43bc842b015a068c351406d80ee01ec6f2806d0afd048603b807b00ea1b9c36c80830dca06a421580ac81f7116403b807b01f615fc68f85bd0242378c232842b0ec10486000809d0dce03de5a680f681f7000407d807300ee01d436c8df50e4503ee000807700ea05dc09081a30d3103de1768710813b04c407b809d05da1c7207bc09d08de024c04e807305da1c146f285810912034204ec131013a03dc07d84590f2503ee000846f010603ec23780010106042435140f7813a01dc03a80f7000211bc0418e65002103de098807700ea1dcc09f85c50b0a37d407b413f8262)))) (q (q (ReplayFast.packedGroup 6 0x30604189991c5a2bea054c12f1e51029660780f10235024600982ef001236e4227835908b202440848c0f181638bc063830715b1024604181a5018e009e37c848c80270024177803d06b2009c04882e901a20024177803d1b72113c22c80a5108a20cc42780c7012e004a052c00906b20aa2048c51d10a633fc34b402788b200246d788d9089201ec19c8213039e07f2009cc1717a205c463f400985de1164079802f1b6e084410782f105d2001c004808d010a02a40098d6b143a02843068d0f07c6049403b80a50122009c39a40918122006446140a598f6318c0b68bc6804f21ac42f889b010e2262004c45901e60ba410880a508a210dc060800901d60cea004cdb7004e0022052c0f308b2371c05080a51b9903ce22c80f3010a05f409d80fa82fb0bbc026807882f3079c0bbc0a3042503ce1778f99071e116407989b500f103ce17780f3014e0bbc17881e71f320e3c009845902ee0a2432882b500f105de72f833a82d3376420c41679986332c06d8cc682cb36e43998cb7019632ea0b0cad913022b741dc8ada82af055c3398dcc82bf17c44674055852201520acc0970075055e6e68ecf0155050606686a1181504fe04e8c08825b031c27c40558da601547af412396d6330c0678cc6823b04740af409d968e033c605401f88b2000404e811f003e30245a580db0196302c0308b46803f1164000811f013a0dc46dc8c0b091e303c0668b47003e08fa04ec00108b2003c7d68a2b0246008c17487b3013a0c0c01e8f9705fa19ec2dc8fcb1ee9027622c82f10246000404e41238002116434480a68243019410c411b9876051463d411986461c5c21040fb87ea373207cc623018e123201dc39b007503de1bf803a81eb0df401d40ef870200ea06dc39300750356203803a819f0e5401d40cd872e00ea065c399007503261ad803a818f103c01d40c388ba059a060c45d02d1005e1da8016817311d400b40b3801e02ca051c1cf04e1025e1c2803a8123102401d408f85fe0462046c433002d0216701801680df0d8401d400f810a003c247804f812e00ea007cdbb011a083c042806f091e00ec22c800f0002047c04880fb0eba03240278f9703be330420580fe811b0214247803b08b20004046811f0121023622c800f00021e6a042c21500df123c007806f0146021412183df010a01bc051848f0d3e003c2378001188207a4047830f05e90216247803b07b20f8c1a78db7098501be22c848f0d3e11cc23880b90922003c6dd801f0002047c01d84c306b2022c6c08c831742013e01e875d1d221e6a00fcdb700de086c1f1400f801e083c2478dbb001e092c007846f08b203bc01d84c306e2013c04581d2801f0234143808d08e200ec22c8085001e007c017838d17060dcc1924085810a11cc05c408d811a0934060846f08e604fa060c46f041a023406080c301b6035c22c803b08de00041768d5f1b76047c18d40c381b601bc22c83710142028c0eb83af07660dda060c4591b7603041b8841709220b02060c325007502360468459091e00ec6db8371012f36ec261408d841a02346db845908de084c04b847303f61d3a012c03d08b21d740128134813b1d740118fad1cfa1e6a04aca1b0076025450b8a190a32196c31480cb0fe9025601d800111d628643fa809d10fe077c1bd8094813b03643fa803b14320bb44d6845901120d940878bb50eed025622c808880f73a5c0964079898600ea00cc40b0075005e00c883d002e116400c8823000200f408d806586ca00ea00cc03b00ca068c00b8065012a116403c8019011201ec31e8a25024228840cc8a22812b00640d18a1480cb01e400b84590212000408f801917ce02d46d18065168e36bc67a81f1012101960328e231b522e8203cc001002e247422c8f23121d015639d86f6802f025404e8017000224bc4ef8019144a06a428e8d2701ed005e03c80550032005a02ac019012a01e404e89af00aa285203cc09d012a000406088e3123a015403c81231251030604e81a90a3a02b6334803a813b025400c8001143e020c0348ae715d6030c0ac8ae8812b0274573809d012a006450f80010106051c061409d813a025200bc0171441027600c8001015a23b40d4809d1db624a204ec5d30c46027419640ad803202b472b81090fed02b628e81a91a5634dc04ec2ff015a027407b4095812a006400088d312b6262c4c7851d01f20bb4436409581820064063809505da220204ac0c1012a031c17688ba812b033404a80c1018e06a428e807905da22f476d8d290c7a0bdc5a188bf03de147c0e240cd8002030406382ed10c5031e00c8001018e020c47681a90ca6175c2a38cd90075031e00c851d1dae288407c8ae6818300645128aeb0352000462e892e812b14b407b809502462b9a04ac095035214b4056840f0246122c31685db0ca60bb445e40958032048c5104019812a006422d4095812a0004040cb3d0181006622c80c7012a0ba422c803b01ea14b40668081057e000408f81091822006427281771a3a1c4a066c001008220f40688d1d10450256066809508b2031c4bf8aa11d9620ba066c09508b2031c28e80cd12ea208c0e58ba8819b0254213845918b6031e000803d121e3c8c48e40998a1200ea04ac0c7012a01e47a78123107a01e4091898d00f2048c01d812f15de36ec04c40c78076) (ReplayFast.packedGroup 6 0x300c00180bf1b2607040368c108187000422c811f006a301c00780cb0722044201ac00108b200d408f800f01862f540828b470092000400784590186047c01a8bd5020a0446016848f000904166db8b77041e08441048bf31806097c00140c39456008c17f80c3020a0222033c0671555037604489791592051c06e410181322bda02dc05b018e02da021c0431b6e074a07dc083018e24fa01ac51b006903e62108f6d0be503de06c8687106503ce04a8987106e276c3058ada816b019403780b4801300240ab40f180120462076c009027102ce00480b280c7002403140eb801208a2073c00903b1035e0048224819f002452540cb80121c5a061c00912d90306004884c8177002419140b980120bd205bc0091451025600480948113002404440b58012280a058c009146502be0048a26815b002414540a1801206da04dc0090ff50246004880080ff00243fc40758012200a039c00911dd01c600488f280d700243fe405f801228ba02dc009146d01360048960807f00243e540338012258a017c00912b900a60048a34804f00242144005805e33040138005181e00a400080311b723312017c02f004e001460780290002002409a803d12da003c08e875d069a0c54012402f88b6009e6dd8cc508b200a40178033012e009c4234033805220c4013c19f004d00be0048dbb198a11640148c7b016e025c09c40059b7604040008029007a2ca45c280791b6e083c1088bc7041232346598003000a395c0aa4029801200a463d8647005231ec248845a805300a45b4814b0d2636146074029800200a4017811b181e00cc22c811e806700a4017811b181e00fc3088cb31b6e2f1c6e380bb18762ca422d844f198200dc104820f00c2000c6468cc5038207d41298005067e01cc09481f2805f00bc000804d181e064c63180e71b6e116c7a48bc7001e0ae40198a2b026a082410780611f5a000c6468cc501ee05cc325402f88b200bc02e8f48809b19740508dc68053124406b804d005201c2026c04d0412000a026c009037630ec7a5818f19763bec06b8ca300fe318c0768daf1982013470e8c8c809b0af40b9833d067e3e5201ccc7716a2033c63a40138002020c00980750069004e0048a2d001206dc0048013109a013442c8b030056031c5728087134e1e64003402b8212123405780390dd6188c312862104aa061c2c085ab0af2392c5d48f79055e0aac13f8d7502a2054c0a680bf00560c1411b850b0a1a172c2e485cd0ae216340a1857d0ab6026c09b81e5019203d41a2815d0746096a026c009109a004c0268c7700b6003404b807302122b9456e80c7091a02bc01c86eb0c4609e413e81870b56053c5d48d750b9d004e009803d0122068c03589271282025c02f80090c8d01ae0048091001e06dc01e81a31b7602b4492806b127d02b60078083018e37dc057862705ee151c29b84d7001e04b40414091801200f4009809511e6003c04181b7034a23bc040cdbb00d7025c63b405f809a31da009c4590106017c0d48ea10c46004c76d893a8027004c772893680bf0024478801311dd00d600480890122029c00880350c2e017c00088d080bf002400880890352317201ac009015a000404480a7002206a40488081006a01ac48c897b00be20aa056c009014e0044000891b0a3a02240d480ad159d029e0488081014a003c000891b12fa00240448337105902960408521012200040fc80a512f625e44bb809709ba126411040a5801202040488001014a029a054c2ff012e391426e807d057619e433d8d2f00b216ac3198ba51ef22d7c08884990015029e004808911a2246448a8913012e391424c8d8e814b051c04440918012022400080a50122246409a882b15822b1c0e88d39115a0bb44ea4091801202940488001023e020404480a9008a244c05389148153209441380a79db6126404b8a58814b00240008091023e003c0448acf1236011441640918012022400881a90012000408f81b717ce1a2400340458012003c0d1810917ce371405a849509e60e446078045042200b2040caa50002002404480810022003c555890d104204240d18ed716ae228417689cc8103002404481a9155201ae76d80f880cf00240448973028e2432025c0650f8501266dc87331812032c6074017802e02e40b4401f8a3e148406c40098012007c22d403b818e149404b8b9308a500b65a380cd1815004e06382e28013002422c801305e2090c37a80090892004c178824300921dbc069833b1b6e01ec186817680270bc400480130ad236c4025844f08920bbc22c89b5083204ec1748217078638d40358c83007a01ec0168b5117ce308c63b8c6b174e31e437e80e51b8602c41a1854f03b6058a016cc83005a2d1c0b88b3e805b1bf438480670a9e17740168c0b16ee30340b686ad01862f6a016c16b02e22e6c5e18bc501861ab2009c2ef002600b401d80810f5e0424432403b8f5e0bbc22c8871116e230c0438864805b004c016800906b2116404887ad0f561e943d48097018e057c01d40918012113c177845901223d3c04188b3015221ba048c0c71e9e0292009c02d002502060048db9089e303c60580a7019a00bc5a3402d85de0202009c01305de00246dc835908b2024406080eb005a24fc49281a5012e04bc63b8d57187103ae075899f010e2b82075c1091c5d)) (q (ReplayFast.packedGroup 6 0x2422c811f001a00840018b4f0426009c069839104860092001c003001600040038459023e003400880150426009c0678391002e00a45b58cc71822033451583210eb900a600080070012116408f82b9069a098409f8b77168e2fcc016808b017a1644002813d19c23dca00ac00b0002001c0048459023e00340108f3f002a03a4012c13f069a048a005c001000e116408f800d03f236dc108820f0412000c005879b069a06e2011c777093218bc31886050c9a12e4755809701290076011801d119a22e413a88c6803b38bc5718b0b003a00a2011c00100e225044338927003b09ec04b8cb0801b0074008800708b2000408f8a2b001a0dc400ccc0900ca10ba006c009000e116400e80011456047c008802105d6005c6058c09001a022c00c802d000a33844a18116803b08bc00880070002004c00d810b0049006e00380110012004c175801708b2000408f80211812022c08880198ad2010a00bc00108b2047c0fc80650eba02746db8211041e08240058002802700040038459023e0044009811d00ca01bc05a8a9b008a242a009c00708b20dc4000811f002230241a6875d1f5a04d46618b871c42006465f80ff021e00c2008c00708b2029a005c0090572300c5bb801d17e5001e004800116aa001a004cf4f00460024008800b0a5a0364009809501fa2b844c184dd018e0bfc00280e301e2014465e401382c20252005c0230012004400f8001002607e400d801701060404036828f084e025c090806d051e2bec3c4803509ba01f408a81071a5e002c2ef40178036005c06f8097093a114c0328619133e19fc74f4017802e2c244cd80c7011d005e0328d0b1bfa181c06380171345006e015801b00b6017c0328dfc8037037c04b801b016100ae05b804b015d006e032849c802f33743384011801214b400980230112004400f800103f2019c06e80df1cd225ea009c00900460004009803d0036005c0358617108d005e00d801710a620cc06f8844802f005c30b884b015220c200dc7d90faa09943eb401780d60994048401380460284004852d0046004c00b8a1d0ad202ac0424017800a004c0308db7001214b41048211041e000c2338017003600bc0158b1d18de31d45d38c6b047e027c4c48c7c805f36dc58b8c37171630cc615823f013e262461e402b800a0f9c0308db7028a00ac5938caf17823024644809f1b8e26240b3402b83020184227823f162a300c5f98105131202ec7978174803730e465f8c77089e0514605401780b2036c61c8c77178632c46458181079600dc12982371ab203542ba40138002320c5c2804f001214b40118a8c8013008c000802f006600ac6dd803f000a006c4da800915b620dc0d58c83170a00e2004c03b0046004c000802f006600ac01f8005136a006c071800905da01dc00b8c83007a1f444198e7d0f49005e000844b02f10026011803b002600040178033005600fc00289b50036038c09d800901d6005c26b8359089e320c07b403f9eee00fc0638ad9130220c424c813111660bb40ad8068807f261c5708837093204c445b82ed021203ca01dc02308b500ae019802300560284040402b8046116c015802f000200f401980971b7630e429281810076302c0728171178636dc5b38f870a9e15bc0998e610352126409880550126018a01dc02308b600ac00980411b7600045c2844b10d2028c01f80790276011c00b82130076002201fc001170a36dc522402b802636ec0198097005e008c000845b1872015c095812f005602040a281ab0292302c041899316ce2e147428209042232fc0f081dd000632c40648126805702cc6708b67000a01e42278140802700cc01780230026014c0d5802b012e00fc00989a7018e001439989b518ed00ae011802f00a6013400981ab15ca031c01540539072008c0098033012e216c02080c7000a0bac4da80c118ed0136019802f0046000446e803d002600040d58927007f025c0978c391846341c1c84033805e008c01980530fae211c42b884f018e147430a87ad05da03b471880d08067008c01989a501b2004c0008087128100ce01780d9009a00cc0118af713362c240d5812f018e00fa026c0010046235c07380fb025e00fe6118ce1000900ce28c8dbb01b2008c019878d16022654097828f187234b47698f5f02f603d40778103021a07742a5827904fa03140b740339db61222017c095005e00fc03a806b00460004019807f007a024404d80c7000a01cc1ac804d002d01ce0ac8edd0eed01360ea8f1a802f008c071813b011a0fd400b80a301ae03e401dc2ed00f500ce044804b015e00ec0584017802e1062017c02300e601340178033018e36ec04b8005136a069463b40738002008c0978dbb1872025c05b808700e501de07080ac80db02644c9404188321cd400240359326393456c4023806a003c01180610722032c0b28b6280471164000806d001e28ac01a802300ee010408980a480ef000422c811f001e3dcc0ff80bb1f81008e22c800100da008c7d6800f145600d403b8003018602fc25b8c35187a032c6c940c3801e030a03bcdb70002335c100820500ee09343cd40c39b6e32e45e180bb1f8205c463b40bf9f5a00c404b84b7028a19ac04a406d806a000422c811f001e301c5ea80cb01760e447e08c0b17ce06040618db7041e08441048b7717e6) (q (ReplayFast.packedGroup 2 0x408f8013002a0062001c00d000e00240008003057e0ac405c8d9309e607ec5a140038002001c22c8011001a005408f83c30016000c101820718222d1c6018bf3000a012412b8b77002e356400d801c802b28ac3cd834d0eba3eb409a801f00ca008a002cb47009204fc01683d70009000e0058001000e) (ReplayFast.packedGroup 1 0x8b3d00050006000800f00ba0022001c001001e116a000c00708b2000c1b8800d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20115 : (runProg 6 (evenMask 217) (s20115,get4 s20115 0) p20115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h107 h108 h111 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s20115 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4835 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),(R Z5599 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z7117,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3690⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5239,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5699 u100 100) u115 115) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R (R Z7491 u28 28) u92 92),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,Z3886⟩,⟨⟨Z440,(R (R Z5358 u100 100) u115 115),Z440,Z440⟩,⟨Z1563,(R (R Z5844 u115 115) u120 120),Z1563,Z1563⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4356⟩,⟨⟨(R u7 Z710 7),(R Z5474 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z6896,Z1770,Z1770⟩,Z3452,(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4859 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1062,(R Z5626 u114 114),Z1062,Z1062⟩,⟨(R (R Z2081 u100 100) u120 120),Z7181,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3758⟩,⟨⟨(R u71 Z320 71),(R Z5268 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5753 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2521 57),(R (R Z7596 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z490 u76 76),(R (R Z5385 u107 107) u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1603,Z6329,Z1603,Z1603⟩,(R u57 Z3030 57),(R Z4423 u100 100)⟩,⟨⟨(R u14 Z762 14),(R Z5498 u114 114),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,Z3531,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4880 u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1107 94),(R (R Z5657 u100 100) u114 114),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7266,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3789⟩,⟨⟨(R u7 Z338 7),(R Z5292 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5776 u114 114) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7743 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4208 u100 100)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5411 u115 115),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z6724,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3326,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5527 u100 100) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,(R (R Z6993 u28 28) u92 92),Z1923,Z1923⟩,Z3593,(R (R Z4794 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z7355 u28 28) u92 92),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3861⟩,⟨⟨(R u71 Z370 71),Z5330,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1476 94),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2833,Z4275⟩,⟨⟨Z644,(R Z5438 u115 115),Z644,Z644⟩,⟨Z1723,(R (R Z6829 u28 28) u92 92),Z1723,Z1723⟩,Z3380,(R Z4555 u107 107)⟩,⟨⟨Z884,(R Z5566 u114 114),Z884,Z884⟩,⟨(R (R Z1975 u110 110) u118 118),Z7061,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3632,(R Z4816 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5610,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2041,(R (R Z7129 u28 28) u92 92),Z2041,Z2041⟩,Z3708⟩,⟨⟨Z270,(R (R Z5249 u100 100) u107 107),Z270,Z270⟩,⟨(R u84 Z1225 84),(R (R Z5706 u100 100) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z7523 u28 28) u92 92),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u14 Z452 14),Z5363,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1584,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1584,Z1584⟩,(R u57 Z2945 57),(R Z4376 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5480 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6906,Z1787,Z1787⟩,Z3472,(R Z4649 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z4864 u76 76),Z35,Z35⟩,⟨Z1073,(R Z5633 u115 115),Z1073,Z1073⟩,⟨(R u57 Z2089 57),Z7204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3762⟩,⟨⟨(R u71 Z325 71),(R Z5272 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5758 u107 107) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7652,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z496,(R Z5391 u114 114),Z496,Z496⟩,⟨Z1614,(R (R Z6549 u28 28) u92 92),Z1614,Z1614⟩,(R u57 Z3034 57),Z4439⟩,⟨⟨(R u14 Z774 14),(R Z5509 u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1893,Z6937,Z1893,Z1893⟩,Z3563,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4885 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1116 94),(R (R Z5663 u100 100) u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u108 Z2164 108),Z7295,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3823⟩,⟨⟨(R u7 Z342 7),(R Z5303 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5782 u115 115),Z1384,Z1384⟩,⟨Z2761,(R (R Z7754 u28 28) u92 92),Z2761,Z2761⟩,(R Z4219 u107 107)⟩,⟨⟨Z551,Z5421,Z551,Z551⟩,⟨(R u65 Z1692 65),(R (R Z6754 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3337,(R Z4486 u100 100)⟩,⟨⟨(R u65 Z845 65),Z5532,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R Z7000 u28 28) u92 92),Z1931,Z1931⟩,Z3608,(R Z4799 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z5210 u100 100),Z163,Z163⟩,⟨(R u71 Z1165 71),(R (R Z5682 u100 100) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 Z2336 111),Z7378,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3874⟩,⟨⟨(R u1 Z395 1),Z5342,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5818 u115 115),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2866,Z4288⟩,⟨⟨(R Z650 u78 78),(R (R Z5449 u100 100) u115 115),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1732,(R (R Z6843 u28 28) u92 92),Z1732,Z1732⟩,Z3386,Z4563⟩,⟨⟨(R u84 Z901 84),(R Z5576 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1987 7),Z7073,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3642,(R (R Z4821 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4844 u76 76) u100 100) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5614 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2052,(R (R Z7136 u28 28) u92 92),Z2052,Z2052⟩,Z3715⟩,⟨⟨(R Z294 u78 78),(R (R Z5253 u100 100) u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1242 57),Z5713,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z7531,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u14 Z457 14),Z5375,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1591,(R (R Z5861 u114 114) u120 120),Z1591,Z1591⟩,(R u121 Z2961 121),Z4391⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5487,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6911,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z3498,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4869 u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5639 u114 114),Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R (R Z7228 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3776⟩,⟨⟨(R u71 Z329 71),(R Z5277 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1319 94),Z5764,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7690 u28 28) u92 92),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z4191⟩,⟨⟨Z512,Z5396,Z512,Z512⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6685,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z3233 u61 61) u64 64),(R Z4469 u100 100)⟩,⟨⟨Z804,(R Z5515 u114 114),Z804,Z804⟩,⟨Z1900,(R (R Z6949 u28 28) u92 92),Z1900,Z1900⟩,Z3569,(R Z4784 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4890 u76 76) u114 114),Z87,Z87⟩,⟨(R u7 Z1132 7),(R (R Z5667 u100 100) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7300,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3829⟩,⟨⟨(R u71 Z362 71),Z5317,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5789 u107 107),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7777,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4243 u120 120)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5426 u115 115),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R (R Z6783 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3352,(R (R Z4496 u100 100) u115 115)⟩,⟨⟨(R u65 Z853 65),Z5544,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z7017,Z1951,Z1951⟩,Z3613,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5219 u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5687 u100 100) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2435 111),Z7436,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3878⟩,⟨⟨(R u65 Z418 65),(R Z5349 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5824 u114 114),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R Z2875 u120 120),Z4315⟩,⟨⟨(R u14 Z663 14),(R Z5458 u114 114),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6851,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3425,(R Z4579 u120 120)⟩,⟨⟨Z928,(R (R Z5589 u100 100) u107 107),Z928,Z928⟩,⟨(R u71 Z2007 71),Z7084,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3654,(R Z4827 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4849 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R (R Z5619 u107 107) u114 114),Z1041,Z1041⟩,⟨(R (R Z2077 u100 100) u120 120),Z7158,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3722⟩,⟨⟨(R Z298 u78 78),(R Z5259 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1265 121),(R Z5739 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2509 57),(R (R Z7589 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4011 u76 76)⟩,⟨⟨Z486,(R Z5379 u120 120),Z486,Z486⟩,⟨Z1598,Z6213,Z1598,Z1598⟩,(R u62 (R u57 Z2970 57) 62),Z4408⟩,⟨⟨(R u71 Z748 71),(R Z5491 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6920,Z1831,Z1831⟩,Z3517,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4875 u76 76) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5646 u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R (R Z7250 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3783⟩,⟨⟨(R u71 Z333 71),(R Z5284 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R Z5769 u115 115),Z1341,Z1341⟩,⟨(R Z2634 u52 52),(R (R Z7734 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4203⟩,⟨⟨Z531,(R Z5404 u114 114),Z531,Z531⟩,⟨(R u94 Z1646 94),Z6717,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z3317,(R Z4473 u100 100)⟩,⟨⟨(R Z808 u78 78),(R (R Z5523 u100 100) u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1914,Z6975,Z1914,Z1914⟩,Z3575,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4897 u76 76) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z7322 u28 28) u92 92),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3837⟩,⟨⟨(R u71 Z366 71),Z5323,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5796 u107 107) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2826,Z4263⟩,⟨⟨Z615,(R Z5434 u107 107),Z615,Z615⟩,⟨Z1712,(R (R Z6796 u28 28) u92 92),Z1712,Z1712⟩,Z3372,Z4516⟩,⟨⟨Z864,(R Z5552 u107 107),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),Z7056,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3618,(R (R Z4810 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5235 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1191,(R (R Z5694 u100 100) u114 114),Z1191,Z1191⟩,⟨(R u111 (R Z2448 u107 107) 111),(R (R Z7447 u28 28) u92 92),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,Z3882⟩,⟨⟨(R u65 Z427 65),(R (R Z5354 u100 100) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5839 u114 114),Z1554,Z1554⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4336 u107 107)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5468 u115 115),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1763 u114 114),Z6892,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3434,(R Z4595 u107 107)⟩,⟨⟨(R u84 Z945 84),(R (R Z5593 u100 100) u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),Z7107,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3665,(R Z4831 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4837 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5602 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z7118 u28 28) u92 92),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3691⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5240,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),(R (R Z5701 u100 100) u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2454,(R (R Z7502 u28 28) u92 92),Z2454,Z2454⟩,(R Z3895 u76 76)⟩,⟨⟨Z443,(R Z5359 u100 100),Z443,Z443⟩,⟨Z1566,(R Z5846 u115 115),Z1566,Z1566⟩,(R u57 Z2936 57),(R Z4358 u120 120)⟩,⟨⟨(R u7 Z713 7),(R (R Z5475 u107 107) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,Z6901,Z1771,Z1771⟩,Z3454,Z4636⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4860 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,(R Z5627 u115 115),Z1067,Z1067⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z7192 u28 28) u92 92),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3759⟩,⟨⟨(R u71 Z321 71),Z5269,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5754 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2522 57),(R (R Z7633 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4023 u76 76)⟩,⟨⟨(R Z491 u78 78),(R Z5386 u107 107),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1604,(R (R Z6409 u28 28) u92 92),Z1604,Z1604⟩,(R u57 Z3031 57),Z4431⟩,⟨⟨(R u14 Z770 14),(R (R Z5500 u115 115) u120 120),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1873,Z6927,Z1873,Z1873⟩,Z3533,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4882 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5658 u100 100) u115 115),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),Z7267,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3801⟩,⟨⟨(R u7 Z339 7),(R Z5295 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5778 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7747 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4212⟩,⟨⟨(R Z545 u107 107),(R Z5412 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),Z6732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3331,(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5528 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z6994 u28 28) u92 92),Z1924,Z1924⟩,Z3594,(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z7357 u28 28) u92 92),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3866⟩,⟨⟨Z386,Z5332,Z386,Z386⟩,⟨(R u94 Z1481 94),(R (R Z5806 u107 107) u114 114),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2834,Z4276⟩,⟨⟨(R Z646 u78 78),(R Z5440 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1724,(R (R Z6839 u28 28) u92 92),Z1724,Z1724⟩,Z3382,(R Z4556 u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5567 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7063,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3633,(R (R Z4817 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4841 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5611 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2042,(R (R Z7130 u28 28) u92 92),Z2042,Z2042⟩,Z3710⟩,⟨⟨Z286,(R Z5250 u100 100),Z286,Z286⟩,⟨(R Z1232 u120 120),(R Z5708 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7524 u28 28) u92 92),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u14 Z453 14),(R Z5367 u114 114),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1585,(R (R Z5856 u114 114) u115 115),Z1585,Z1585⟩,(R u57 Z2946 57),Z4383⟩,⟨⟨(R u71 Z733 71),Z5481,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R (R Z6907 u28 28) u92 92),Z1788,Z1788⟩,Z3489,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4865 u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z5634,Z1074,Z1074⟩,⟨(R u57 Z2095 57),(R (R Z7205 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3763⟩,⟨⟨(R u71 Z326 71),Z5273,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5760 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7659,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,(R (R Z4031 u76 76) u115 115)⟩,⟨⟨Z497,(R Z5392 u115 115),Z497,Z497⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6581,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4443⟩,⟨⟨Z777,Z5511,Z777,Z777⟩,⟨Z1894,Z6938,Z1894,Z1894⟩,Z3564,(R (R Z4778 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4886 u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1119 94),(R Z5664 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2166 108),(R (R Z7297 u28 28) u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3826⟩,⟨⟨(R u7 Z343 7),(R (R Z5304 u115 115) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5783 u120 120),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2764,(R (R Z7762 u28 28) u92 92),Z2764,Z2764⟩,(R Z4220 u107 107)⟩,⟨⟨Z557,(R Z5422 u107 107),Z557,Z557⟩,⟨(R u65 Z1694 65),Z6764,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3339,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5536 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z7001,Z1937,Z1937⟩,Z3609,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5211,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R Z5683 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7401 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3875⟩,⟨⟨(R u1 Z396 1),(R Z5343 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5820 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2872 u115 115) u120 120),(R Z4295 u115 115)⟩,⟨⟨(R u14 Z653 14),(R (R Z5451 u100 100) u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1734,(R (R Z6847 u28 28) u92 92),Z1734,Z1734⟩,Z3388,Z4564⟩,⟨⟨(R u84 Z904 84),(R Z5580 u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1990 7),Z7074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3644,(R (R Z4823 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4845 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5616,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2053,Z7146,Z2053,Z2053⟩,Z3716⟩,⟨⟨(R Z295 u78 78),(R (R Z5255 u100 100) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5714 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2489 111),(R (R Z7568 u28 28) u92 92),(R u111 Z2489 111),(R u111 Z2489 111)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u14 Z459 14),(R Z5376 u114 114),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1592,(R (R Z5863 u115 115) u120 120),Z1592,Z1592⟩,(R u121 Z2962 121),Z4392⟩,⟨⟨(R u71 Z742 71),(R Z5488 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,Z3500,Z4671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5640 u114 114) u120 120),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R (R Z7238 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3778⟩,⟨⟨(R u71 Z330 71),(R Z5278 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1320 94),(R Z5765 u120 120),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2625,(R (R Z7692 u28 28) u92 92),Z2625,Z2625⟩,Z4196⟩,⟨⟨Z514,(R Z5398 u115 115),Z514,Z514⟩,⟨(R u94 Z1634 94),Z6713,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4470 u100 100)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5516 u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1903,(R (R Z6961 u28 28) u92 92),Z1903,Z1903⟩,Z3570,(R Z4785 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4891 u76 76) u114 114) u120 120),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5668 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7302,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3830⟩,⟨⟨(R u71 Z363 71),Z5319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1393 u123 123),(R (R Z5790 u107 107) u114 114),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R Z2770 u118 118) u125 125),(R Z4244 u120 120)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5431 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z6786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3353,(R Z4500 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5545 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z7037,Z1954,Z1954⟩,Z3615,(R Z4805 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5223 u100 100),Z194,Z194⟩,⟨(R u71 Z1174 71),(R (R Z5688 u100 100) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2437 111),(R (R Z7444 u28 28) u92 92),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3879⟩,⟨⟨(R u65 Z421 65),Z5351,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5825 u114 114) u120 120),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2876 u115 115) u120 120),Z4316⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5464 u107 107),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1760 u100 100),Z6884,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3427,Z4587⟩,⟨⟨(R Z938 u20 20),(R Z5590 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2010 71),(R (R Z7085 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3658,(R Z4828 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4852 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5622 u107 107) u120 120),Z1044,Z1044⟩,⟨(R Z2078 u100 100),Z7173,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3733⟩,⟨⟨(R u7 Z317 7),Z5261,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),(R (R Z5740 u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2512 57),(R (R Z7590 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5381,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1600,Z6273,Z1600,Z1600⟩,(R u62 (R u57 Z2971 57) 62),(R Z4412 u120 120)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5494 u114 114) u115 115),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6922 u28 28) u92 92),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3519,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4876 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5653 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R (R Z7252 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3784⟩,⟨⟨Z334,Z5285,Z334,Z334⟩,⟨Z1355,(R Z5771 u120 120),Z1355,Z1355⟩,⟨(R Z2635 u52 52),(R (R Z7736 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4205 u100 100)⟩,⟨⟨(R Z540 u76 76),(R (R Z5405 u114 114) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1657 u92 92) u128 128),Z6719,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,Z3319,(R Z4474 u100 100)⟩,⟨⟨(R Z809 u76 76),(R Z5524 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1919,Z6976,Z1919,Z1919⟩,Z3579,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4902 u76 76) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z7325,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3839⟩,⟨⟨(R u71 Z367 71),(R Z5324 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5799 u107 107) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2827,(R Z4266 u100 100)⟩,⟨⟨Z618,Z5435,Z618,Z618⟩,⟨Z1715,(R (R Z6808 u28 28) u92 92),Z1715,Z1715⟩,Z3373,(R Z4520 u107 107)⟩,⟨⟨Z869,(R (R Z5556 u107 107) u120 120),Z869,Z869⟩,⟨(R Z1972 u110 110),(R (R Z7058 u28 28) u92 92),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3619,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5236,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R (R Z5695 u100 100) u114 114) u120 120),Z1197,Z1197⟩,⟨(R u111 (R Z2449 u107 107) 111),(R (R Z7448 u28 28) u92 92),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3883⟩,⟨⟨(R u65 Z428 65),(R Z5355 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R (R Z5840 u114 114) u120 120),Z1557,Z1557⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4340⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5470 u120 120),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6893,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3437,(R (R Z4604 u107 107) u115 115)⟩,⟨⟨(R u84 Z948 84),(R (R Z5595 u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z7108 u28 28) u92 92),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3670,(R (R Z4832 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4838 u76 76) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),(R Z5608 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2030,Z7120,Z2030,Z2030⟩,Z3696⟩,⟨⟨Z247,(R Z5247 u100 100),Z247,Z247⟩,⟨(R u84 Z1213 84),(R (R Z5702 u100 100) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R Z7512 u28 28) u92 92),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u14 Z446 14),(R (R Z5360 u100 100) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1579,Z5849,Z1579,Z1579⟩,(R u57 Z2937 57),Z4371⟩,⟨⟨(R u7 Z716 7),(R (R Z5476 u107 107) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z6903,Z1773,Z1773⟩,Z3456,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4862 u76 76) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R Z5629 u120 120),Z1070,Z1070⟩,⟨Z2083,Z7193,Z2083,Z2083⟩,Z3760⟩,⟨⟨(R u71 Z322 71),Z5270,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5755 u107 107) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2550 121),(R (R Z7647 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5387 u107 107) u120 120),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1605,Z6457,Z1605,Z1605⟩,(R u57 Z3032 57),Z4432⟩,⟨⟨(R u14 Z771 14),(R Z5502 u115 115),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1879,Z6934,Z1879,Z1879⟩,Z3546,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4883 u76 76) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1110 94),(R Z5659 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2161 u46 46),Z7278,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3803⟩,⟨⟨(R u7 Z340 7),(R (R Z5300 u114 114) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z5779 u115 115),Z1378,Z1378⟩,⟨Z2757,(R (R Z7749 u28 28) u92 92),Z2757,Z2757⟩,Z4215⟩,⟨⟨Z547,Z5414,Z547,Z547⟩,⟨Z1680,Z6733,Z1680,Z1680⟩,Z3333,(R Z4482 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5529 u100 100) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z6995 u28 28) u92 92),Z1925,Z1925⟩,Z3595,(R (R Z4796 u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5205 u120 120),Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R Z5679 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7370,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3868⟩,⟨⟨(R u1 Z389 1),Z5333,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5815 u107 107) u120 120),Z1487,Z1487⟩,Z2836,(R Z4279 u107 107)⟩,⟨⟨(R Z647 u78 78),(R Z5444 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1726,(R (R Z6840 u28 28) u92 92),Z1726,Z1726⟩,Z3384,Z4560⟩,⟨⟨(R Z887 u20 20),Z5568,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z7070,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3635,(R Z4819 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4842 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5612 u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2044,(R (R Z7131 u28 28) u92 92),Z2044,Z2044⟩,Z3712⟩,⟨⟨Z289,(R Z5251 u100 100),Z289,Z289⟩,⟨Z1235,(R Z5711 u114 114),Z1235,Z1235⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7526 u28 28) u92 92),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z3995 u76 76)⟩,⟨⟨Z454,(R Z5373 u107 107),Z454,Z454⟩,⟨Z1586,(R (R Z5857 u114 114) u120 120),Z1586,Z1586⟩,(R u57 Z2947 57),Z4384⟩,⟨⟨(R u71 Z736 71),(R Z5482 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6909,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3491,(R Z4653 u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4867 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5637,Z1075,Z1075⟩,⟨(R u57 Z2099 57),(R (R Z7217 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3764⟩,⟨⟨(R u71 Z327 71),(R Z5274 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z5762 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7688 u28 28) u92 92),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z499,Z5393,Z499,Z499⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6633,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3211,(R Z4447 u114 114)⟩,⟨⟨Z783,(R Z5512 u107 107),Z783,Z783⟩,⟨Z1897,Z6939,Z1897,Z1897⟩,Z3566,(R (R Z4779 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4888 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1125 u118 118),(R Z5665 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2171,Z7298,Z2171,Z2171⟩,Z3827⟩,⟨⟨(R u7 Z344 7),(R Z5306 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5785,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7769,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4227⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5424,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R (R Z6769 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3341,(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5542 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7002,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3610,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5214,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),(R (R Z5684 u100 100) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2429 111),(R (R Z7413 u28 28) u92 92),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3876⟩,⟨⟨(R u1 Z398 1),Z5344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5822,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2873 u115 115) u120 120),(R Z4303 u120 120)⟩,⟨⟨(R u14 Z654 14),(R Z5453 u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1743,Z6848,Z1743,Z1743⟩,Z3390,(R Z4568 u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z5587 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1993 7),Z7075,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3645,(R Z4825 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5617 u107 107),Z1023,Z1023⟩,⟨Z2058,Z7147,Z2058,Z2058⟩,Z3718⟩,⟨⟨Z296,(R Z5257 u100 100),Z296,Z296⟩,⟨(R u57 Z1245 57),(R Z5726 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2498 108),(R (R Z7578 u28 28) u92 92),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z460,(R Z5377 u115 115),Z460,Z460⟩,⟨Z1594,(R (R Z6129 u28 28) u92 92),Z1594,Z1594⟩,(R u121 Z2963 121),Z4396⟩,⟨⟨(R u71 Z745 71),(R Z5489 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6918,Z1822,Z1822⟩,Z3503,(R (R Z4683 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5642 u114 114),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3780⟩,⟨⟨(R u71 Z331 71),(R (R Z5279 u107 107) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1331 94),Z5767,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2629,(R (R Z7696 u28 28) u92 92),Z2629,Z2629⟩,Z4199⟩,⟨⟨Z515,Z5399,Z515,Z515⟩,⟨(R u94 Z1635 94),Z6715,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u111 Z3257 111),(R Z4471 u100 100)⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5521 u100 100),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1905,Z6964,Z1905,Z1905⟩,Z3572,(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4894 u76 76) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5669 u100 100) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7310 u28 28) u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3831⟩,⟨⟨(R u71 Z364 71),Z5320,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R Z5793 u107 107) u120 120),Z1461,Z1461⟩,(R Z2771 u125 125),Z4255⟩,⟨⟨Z599,Z5432,Z599,Z599⟩,⟨(R u65 Z1703 65),Z6794,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3357,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5548 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z7043 u28 28) u92 92),Z1957,Z1957⟩,Z3616,(R (R Z4807 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5225,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5690 u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2441 111),(R (R Z7445 u28 28) u92 92),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3880⟩,⟨⟨(R u65 Z422 65),(R Z5352 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5827 u114 114),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,(R Z2877 u115 115),(R Z4322 u100 100)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5465,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6889,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3428,(R Z4592 u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5591 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7087,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3661,(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4853 u76 76) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5624 u107 107),Z1046,Z1046⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z7178 u28 28) u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3735⟩,⟨⟨(R u71 Z318 71),(R Z5262 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5742 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2515 57),(R (R Z7591 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5382 u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1601,(R (R Z6309 u28 28) u92 92),Z1601,Z1601⟩,(R u62 (R u57 Z2972 57) 62),Z4419⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5495 u114 114),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6923,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3528,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4877 u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5654 u100 100) u107 107),Z1103,Z1103⟩,⟨(R Z2131 u107 107),(R (R Z7256 u28 28) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3786⟩,⟨⟨(R u7 Z335 7),(R Z5286 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5774 u114 114) u115 115),Z1358,Z1358⟩,⟨(R Z2637 u52 52),(R (R Z7740 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4206 u100 100)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5408 u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,Z6720,Z1659,Z1659⟩,Z3321,(R Z4475 u100 100)⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5525 u100 100),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1920,(R (R Z6982 u28 28) u92 92),Z1920,Z1920⟩,Z3589,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5196 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R (R Z7333 u28 28) u92 92),Z2295,Z2295⟩,Z3840⟩,⟨⟨(R u71 Z368 71),Z5326,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5801 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2830,(R Z4268 u100 100)⟩,⟨⟨Z625,Z5436,Z625,Z625⟩,⟨Z1718,Z6818,Z1718,Z1718⟩,Z3375,Z4524⟩,⟨⟨Z873,(R Z5558 u107 107),Z873,Z873⟩,⟨(R Z1973 u118 118),Z7059,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3620,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5237,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1202,(R (R Z5697 u100 100) u114 114),Z1202,Z1202⟩,⟨(R u111 (R Z2450 u107 107) 111),(R (R Z7452 u28 28) u92 92),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,Z3884⟩,⟨⟨(R u65 Z430 65),(R Z5356 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R Z5842 u114 114),Z1559,Z1559⟩,(R (R Z2902 u54 54) u64 64),Z4342⟩,⟨⟨Z705,Z5472,Z705,Z705⟩,⟨Z1767,Z6894,Z1767,Z1767⟩,Z3443,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R Z969 u115 115),(R Z5597 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2019 71),Z7110,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3672,(R (R Z4833 u76 76) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4839 u76 76) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5609,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2036,(R (R Z7128 u28 28) u92 92),Z2036,Z2036⟩,Z3707⟩,⟨⟨(R u14 Z267 14),(R Z5248 u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u84 Z1220 84),(R Z5704 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R Z7522 u28 28) u92 92),(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩,(R Z3984 u76 76)⟩,⟨⟨Z450,(R Z5362 u100 100),Z450,Z450⟩,⟨Z1580,(R (R Z5853 u114 114) u115 115),Z1580,Z1580⟩,(R u57 Z2941 57),(R Z4374 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R Z5478 u107 107) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,Z6905,Z1782,Z1782⟩,Z3458,Z4648⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4863 u76 76) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5632 u114 114),Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z7203,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3761⟩,⟨⟨(R u71 Z324 71),(R Z5271 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R (R Z5756 u107 107) u115 115),Z1288,Z1288⟩,⟨(R u121 Z2551 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4027 u76 76) u114 114)⟩,⟨⟨Z493,(R Z5389 u107 107),Z493,Z493⟩,⟨Z1606,(R (R Z6537 u28 28) u92 92),Z1606,Z1606⟩,(R u57 Z3033 57),(R Z4435 u107 107)⟩,⟨⟨(R u14 Z773 14),(R Z5507 u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1885,(R (R Z6936 u28 28) u92 92),Z1885,Z1885⟩,Z3550,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4884 u76 76) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5660 u100 100) u120 120),Z1114,Z1114⟩,⟨(R (R Z2162 u44 44) u46 46),Z7294,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3806⟩,⟨⟨(R u7 Z341 7),(R Z5302 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5780 u115 115) u120 120),Z1379,Z1379⟩,⟨Z2758,(R (R Z7753 u28 28) u92 92),Z2758,Z2758⟩,Z4216⟩,⟨⟨Z548,(R Z5419 u100 100),Z548,Z548⟩,⟨(R u65 Z1689 65),(R (R Z6738 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3335,(R Z4484 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5531 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z6996 u28 28) u92 92),Z1928,Z1928⟩,Z3596,(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5207,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R (R Z5681 u100 100) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 Z2332 111),Z7377,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3873⟩,⟨⟨(R u1 Z392 1),(R Z5340 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z5817 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2865,Z4283⟩,⟨⟨(R Z649 u78 78),(R (R Z5448 u100 100) u114 114),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1729,(R (R Z6841 u28 28) u92 92),Z1729,Z1729⟩,Z3385,Z4561⟩,⟨⟨(R u84 Z892 84),(R (R Z5574 u114 114) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),(R (R Z7072 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3641,(R (R Z4820 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5613,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2047,(R (R Z7132 u28 28) u92 92),Z2047,Z2047⟩,Z3713⟩,⟨⟨Z292,(R (R Z5252 u100 100) u114 114),Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z5712 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 (R u108 Z2485 108) 111),(R (R Z7530 u28 28) u92 92),(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,(R Z3996 u76 76)⟩,⟨⟨Z456,Z5374,Z456,Z456⟩,⟨Z1588,(R Z5859 u114 114),Z1588,Z1588⟩,(R (R u57 Z2948 57) u61 61),(R Z4388 u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z5485 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6910,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z3495,(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4868 u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5638 u114 114) u115 115),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z7227,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3775⟩,⟨⟨(R u71 Z328 71),Z5276,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5763 u115 115),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2585 u54 54),(R (R Z7689 u28 28) u92 92),(R Z2585 u54 54),(R Z2585 u54 54)⟩,(R (R Z4039 u76 76) u120 120)⟩,⟨⟨Z503,(R Z5394 u120 120),Z503,Z503⟩,⟨(R (R Z1630 u30 30) u64 64),Z6653,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4467⟩,⟨⟨Z794,Z5513,Z794,Z794⟩,⟨Z1898,Z6941,Z1898,Z1898⟩,Z3568,(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5666 u100 100) u114 114),Z1129,Z1129⟩,⟨(R u108 Z2177 108),Z7299,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3828⟩,⟨⟨(R u71 Z361 71),(R Z5315 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5787 u120 120),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7771,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4228⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5425 u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z6772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3351,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u65 Z851 65),Z5543,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7011,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3611,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5215,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1171 71),(R Z5686 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2430 111),(R (R Z7434 u28 28) u92 92),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3877⟩,⟨⟨(R u65 Z415 65),(R Z5347 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5823 u114 114) u115 115),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R (R Z2874 u115 115) u120 120),Z4311⟩,⟨⟨(R u14 Z657 14),Z5454,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,Z6849,Z1756,Z1756⟩,Z3422,(R Z4571 u115 115)⟩,⟨⟨Z917,(R Z5588 u100 100),Z917,Z917⟩,⟨(R u7 Z1996 7),Z7077,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3653,(R (R Z4826 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4848 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5618 u107 107),Z1032,Z1032⟩,⟨Z2071,Z7153,Z2071,Z2071⟩,Z3721⟩,⟨⟨(R Z297 u78 78),Z5258,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1248 57),(R (R Z5738 u114 114) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,(R (R Z7588 u28 28) u92 92),Z2507,Z2507⟩,(R Z4010 u76 76)⟩,⟨⟨Z476,Z5378,Z476,Z476⟩,⟨Z1597,(R (R Z6193 u28 28) u92 92),Z1597,Z1597⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4403 u115 115)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5490,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1825,Z6919,Z1825,Z1825⟩,Z3505,Z4720⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5644 u115 115) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z7249 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3782⟩,⟨⟨(R u71 Z332 71),(R (R Z5282 u107 107) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5768 u114 114),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2632,(R (R Z7733 u28 28) u92 92),Z2632,Z2632⟩,Z4200⟩,⟨⟨Z519,(R (R Z5403 u114 114) u115 115),Z519,Z519⟩,⟨Z1640,Z6716,Z1640,Z1640⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4472 u100 100)⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5522 u100 100),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1911,(R (R Z6972 u28 28) u92 92),Z1911,Z1911⟩,Z3574,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4895 u76 76) u115 115) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5671 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2213 u44 44),Z7313,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3833⟩,⟨⟨(R u71 Z365 71),(R Z5322 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5795 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2825,Z4259⟩,⟨⟨(R u14 Z609 14),Z5433,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1704 65),Z6795,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3359,(R Z4510 u100 100)⟩,⟨⟨Z859,Z5550,Z859,Z859⟩,⟨Z1963,Z7055,Z1963,Z1963⟩,Z3617,(R (R Z4808 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5229 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1182,Z1182⟩,⟨(R u111 Z2443 111),(R (R Z7446 u28 28) u92 92),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R Z5353 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5838 u114 114) u115 115),Z1553,Z1553⟩,Z2888,Z4332⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5467 u114 114),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z6891 u28 28) u92 92),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3433,(R Z4594 u107 107)⟩,⟨⟨(R u84 Z944 84),(R (R Z5592 u100 100) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2013 71),(R (R Z7097 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3663,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4856 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,Z5625,Z1058,Z1058⟩,⟨(R Z2080 u120 120),Z7179,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3756⟩,⟨⟨(R u71 Z319 71),Z5264,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R Z5743 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),(R (R Z7592 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z5383 u107 107),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1602,Z6313,Z1602,Z1602⟩,(R u57 Z3029 57),(R Z4422 u100 100)⟩,⟨⟨Z758,(R (R Z5496 u114 114) u120 120),Z758,Z758⟩,⟨(R (R Z1844 u44 44) u52 52),Z6924,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3530,(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4878 u76 76) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z5655 u100 100),Z1105,Z1105⟩,⟨Z2136,Z7258,Z2136,Z2136⟩,Z3787⟩,⟨⟨(R u7 Z337 7),(R Z5287 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5775 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2719,(R (R Z7741 u28 28) u92 92),Z2719,Z2719⟩,(R Z4207 u100 100)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5409 u115 115) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z6721 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3325,(R Z4476 u100 100)⟩,⟨⟨Z811,(R (R Z5526 u100 100) u114 114),Z811,Z811⟩,⟨Z1921,(R (R Z6992 u28 28) u92 92),Z1921,Z1921⟩,Z3591,(R (R Z4793 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5197,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7336,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3854⟩,⟨⟨(R u71 Z369 71),(R Z5328 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1475 94),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2832,Z4272⟩,⟨⟨Z638,(R Z5437 u114 114),Z638,Z638⟩,⟨Z1720,(R (R Z6819 u28 28) u92 92),Z1720,Z1720⟩,Z3378,(R Z4530 u114 114)⟩,⟨⟨Z882,(R Z5563 u120 120),Z882,Z882⟩,⟨(R (R Z1974 u110 110) u118 118),Z7060,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3621,(R (R Z4814 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5238 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5698 u100 100) u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7469,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,Z3885⟩,⟨⟨Z436,(R (R Z5357 u100 100) u114 114),Z436,Z436⟩,⟨Z1560,(R Z5843 u115 115),Z1560,Z1560⟩,(R (R Z2903 u52 52) u64 64),Z4344⟩,⟨⟨(R u7 Z707 7),(R Z5473 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,Z6895,Z1768,Z1768⟩,Z3451,Z4623⟩,⟨⟨(R u84 Z997 84),Z5598,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7113,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3675,(R Z4834 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20115 ok20115)
