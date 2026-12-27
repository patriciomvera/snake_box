import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s41305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7969741114352389636108) (lf 155653)) (node (lf 11476983971) (lf 94564040146968) (lf 8560289168072744091736) (lf 11476983971)) (node (lf 117111747289283) (lf 963869283418030132) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 1130493676355878932) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155211) (lf 3506557) (lf 7305658333195195957270) (lf 1155211)) (node (lf 26941055131685) (lf 7114276888) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8855473083357955145782) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084387) (lf 1130511270018580522) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 3422773267) (lf 918833289358835764) (lf 7453250307880231714852) (lf 3422773267)) (node (lf 12550840499) (lf 1080949679992815644) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1080969471202246720) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 5534689829625983565832) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897410068490) (lf 1008922874092453972) (lf 8781695105466144456742) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 8855401020266358947884) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348761) (lf 1117024657037197402) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 8560081958509419560968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7453160227091591118868) (lf 1335435)) (node (lf 6912532515) (lf 1080962874132037656) (lf 6912532515) (lf 6912532515)) (node (lf 1035941177349128326) (lf 1116991671688314932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638225061) (lf 1130512368188047382) (lf 15638225061) (lf 15638225061))) (node (node (lf 112711552868493) (lf 102263641554968) (lf 8191210135125922136086) (lf 112711552868493)) (node (lf 3288719403) (lf 774704903854850076) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 954865382698156090) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 1071953476190060592) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 918834388602028086) (lf 7969930278730879074340) (lf 46732801155093)) (node (lf 12148162708) (lf 7822230229749414133804) (lf 12148162708) (lf 12148162708)) (node (lf 12544308436063486509076) (lf 1117004865827717196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798647) (lf 7231799291609604079624) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361557) (lf 126453166162010) (lf 7674737344151785357360) (lf 10537361557)) (node (lf 4362575917) (lf 9150666019036560490540) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 138001460928574) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 7674737322161552801800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 8781505944386189901844) (lf 11074084997)) (node (lf 3288653833) (lf 1008908577555300376) (lf 3288653833) (lf 3288653833)) (node (lf 5436383241) (lf 8486367065097252634678) (lf 5436383241) (lf 5436383241)) (node (lf 108203214755541699262988326) (lf 1130517866014703642) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695889) (lf 131950455947288) (lf 8560262110191096102934) (lf 1695889)) (node (lf 16040452267) (lf 9150395794262824747036) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1116994970223198266) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 1130517868967493702) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 1116992772206690358) (lf 7969786164642314584102) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 7084387488397454164012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232775721043) (lf 1008922871206723668) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905708339416) (lf 7453223270889304653832) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6375858207) (lf 1080990363466727526) (lf 7969903271426765963326) (lf 6375858207)) (node (lf 106115691372719) (lf 8264979113515059462196) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 8781623031379431981064) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3473779) (lf 8781623037976501747732) (lf 1630343)) (node (lf 58827831877675) (lf 112157300195352) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 954863183674900534) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 1130534359360454692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 918828891312324652) (lf 7674737332057157451802) (lf 5435957257)) (node (lf 106114751766673) (lf 7822284264148849655836) (lf 106114751766673) (lf 106114751766673)) (node (lf 7584096337) (lf 963875879414054976) (lf 7584096337) (lf 7584096337)) (node (lf 132506722107568) (lf 1130534362313244752) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1677910037) (lf 105562176700480) (lf 7453376409769309945894) (lf 1677910037)) (node (lf 4362510361) (lf 9150449846254446313516) (lf 4362510361) (lf 4362510361)) (node (lf 122609976631447) (lf 117654858448982) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 8781397851398063046664) (lf 3195139) (lf 3195139))) (node (node (lf 15101075601) (lf 918820090991050776) (lf 7969930297422576746566) (lf 15101075601)) (node (lf 5570650179) (lf 918833286070501428) (lf 5570650179) (lf 5570650179)) (node (lf 123160269340830) (lf 1130496974353940492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522881) (lf 8781316788803793485836) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7969786150348663422988) (lf 548899)) (node (lf 15235113123) (lf 1080958476085461016) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1035926877187555380) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 1130507970007253012) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155085) (lf 3408255) (lf 8191102048734865047574) (lf 1155085)) (node (lf 26941055082509) (lf 1117015860944044056) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 864793389076840506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030076604459) (lf 1130522265135022122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 7305703376888051138596) (lf 12013707411)) (node (lf 12282388643) (lf 8855446047466539712540) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 1126035161941164210) (lf 7231790284410349322248) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 837756402579759242) (lf 117656804606038) (lf 7674728333653995716650) (lf 837756402579759242)) (node (lf 11584825526706189451290) (lf 94565114265644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510288981) (lf 1080987063388291168) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7453340364479616499720) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3375457) (lf 7453178241490100633620) (lf 1597603)) (node (lf 127005875298467) (lf 918834384642424856) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436399685) (lf 7896044233139708969014) (lf 5436399685) (lf 5436399685)) (node (lf 15571108004) (lf 1130522263792844822) (lf 15571108004) (lf 15571108004))) (node (node (lf 112711552966797) (lf 112159514787864) (lf 7453367393773962166294) (lf 112711552966797)) (node (lf 3154468903) (lf 8855211860285916020764) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1008908577555562554) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840614172431630340) (lf 963870385144250422) (lf 6494019617145101828134) (lf 83418980840614172431630340)) (node (lf 4228309043) (lf 8486313016404165951532) (lf 4228309043) (lf 4228309043)) (node (lf 121510330785941) (lf 9150593979034708475980) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 8191029983444245594120) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 136348770959450) (lf 8781587024572645507120) (lf 121506572230805)) (node (lf 4094009373) (lf 7822239241346715402292) (lf 4094009373) (lf 4094009373)) (node (lf 136354006221012) (lf 138003608412254) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 8781541966586139164680) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 7969876226739257507860) (lf 13221601413)) (node (lf 7046750217) (lf 954868679756480536) (lf 7046750217) (lf 7046750217)) (node (lf 7047159889) (lf 7822338321638029361206) (lf 7047159889) (lf 7047159889)) (node (lf 131407277777095) (lf 1130534358689366042) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 774704907143184412) (lf 6272640667264605274138) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8486322014807327686684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 8265060184905422045248) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 1130534361642156102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 963872584167505978) (lf 7305766428382346068006) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 8486340038001930223660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1117009263874228308) (lf 47834326425623) (lf 47834326425623)) (node (lf 892989) (lf 8560027915313891016712) (lf 892989) (lf 892989))) (node (node (lf 1826975) (lf 1117019159478976523) (lf 7674737355146901635140) (lf 1826975)) (node (lf 864796144299327646) (lf 9150422829054728552500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008927826794610844) (lf 1130517864806744072) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139273) (lf 3408249) (lf 7674539171474529533974) (lf 139273)) (node (lf 90068884478223274941366282) (lf 116554273030168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 8265105215404137693238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161895) (lf 1130511269750145062) (lf 7584161895) (lf 7584161895))) (node (node (lf 11879456909) (lf 1008900883859898412) (lf 8191327230915257237530) (lf 11879456909)) (node (lf 864788446912544912) (lf 9150449837458353291292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 1008911876090445888) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 1130531064717836382) (lf 974931) (lf 974931))) (node (node (lf 1677893641) (lf 105560230330375) (lf 7674755353052736733222) (lf 1677893641)) (node (lf 8120606745) (lf 8486421102795223040044) (lf 8120606745) (lf 8120606745)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 7453250292487068925960) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880251736208) (lf 1008892084880637976) (lf 8560262136579375169606) (lf 1008911880251736208)) (node (lf 14161584323) (lf 8855355988668131672116) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 6493929530858903093260) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 7969876222341210996748) (lf 1204357)) (node (lf 11611185315) (lf 864790088797028376) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 1130525562193559572) (lf 7181459523) (lf 7181459523))) (node (node (lf 42333143932933) (lf 100064886702087) (lf 7010528442413815775254) (lf 42333143932933)) (node (lf 97318390292621) (lf 136347495776280) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 8855301948771138011194) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535279146) (lf 1130507971886301232) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161207443) (lf 98965107064884) (lf 8191147092427720228900) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 9150620974244193681436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7969660047360073564168) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 8191327239711350259754) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 1008900881645305900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 9150666050922397696102) (lf 5973385241) (lf 5973385241)) (node (lf 3211543) (lf 8781505937789120135176) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 7453223277486374420500) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1008906378532012056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973352519) (lf 837769593363054646) (lf 5973352519) (lf 5973352519)) (node (lf 1892455) (lf 1130494776270176282) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 9060433944) (lf 7674737329858134196246) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 7084360458003596869660) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1116994970223067194) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 1130531062570352702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 1008906381418037302) (lf 7674611237864660615206) (lf 99516339626117)) (node (lf 34638307581975) (lf 6863008545114027376684) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1080976068272013388) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028512710705334) (lf 7453178234893030866952) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572181645) (lf 123154631311456) (lf 8781695110963702595632) (lf 121506572181645)) (node (lf 4362592311) (lf 8486322028001467220020) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 8560199052099731406856) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 8560181044298291658772) (lf 7231862348606289805445)) (node (lf 303113) (lf 1035933474257109016) (lf 303113) (lf 303113)) (node (lf 12101532535097922191368) (lf 8486421108292781178934) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 127008828350631) (lf 1130500274499485732) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 954848891969896476) (lf 8560036932408750424090) (lf 1695903)) (node (lf 4362477613) (lf 7822257242551085383708) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 9150503900445091135552) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074449) (lf 1130531063375659082) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279781031942) (lf 1035930178205564986) (lf 8191210143922015158310) (lf 84023517546408279781031942)) (node (lf 8120623157) (lf 7527136367765052981292) (lf 8120623157) (lf 8120623157)) (node (lf 103367511405016791359471638) (lf 9150593983432754987092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986864223) (lf 7010510420318724866056) (lf 7986864223) (lf 7986864223))) (node (node (lf 14966579351) (lf 136348770959466) (lf 8781560013969997512772) (lf 14966579351)) (node (lf 1581121) (lf 864790090541957172) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130531058946473992) (lf 6510338135) (lf 6510338135)) (node (lf 3440955) (lf 6493920523659648335884) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 6493992586751244533782) (lf 79174032212100)) (node (lf 102815948431523) (lf 1117009263874179096) (lf 102815948431523) (lf 102815948431523)) (node (lf 113263389532298) (lf 1035927976699183158) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121098345) (lf 1130517866820010022) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940553) (lf 1080958477897957420) (lf 7010510435711887654948) (lf 14026940553)) (node (lf 1080969475564863632) (lf 954848890023739420) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579089) (lf 1116998268757950528) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 6051162634893771505672) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 112159514902604) (lf 8781559997477323096102) (lf 1269787)) (node (lf 991257) (lf 954857685043019820) (lf 991257) (lf 991257)) (node (lf 9076798001593970114710) (lf 123152416637018) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 8781415865796572561416) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 1116978477548142616) (lf 8560262138778398425162) (lf 2885984291)) (node (lf 15235342531) (lf 8265096207105371308084) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818520) (lf 1130514566540247052) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8781695091172493295628) (lf 1204359)) (node (lf 11611185285) (lf 98962086723608) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 1035926877456089140) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 1130494776001740822) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 98965106622488) (lf 8560081966206000955414) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 6862963500321660567580) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724033677) (lf 8486421110491804434490) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 1130517867491098672) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 1116991672963498036) (lf 7674737337554715590692) (lf 1220629)) (node (lf 3557072917) (lf 6715425585324827770924) (lf 3557072917) (lf 3557072917)) (node (lf 12544308436063486623812) (lf 1008918473160212556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974951) (lf 6051207670890045292552) (lf 974951) (lf 974951))) (node (node (lf 1279055281468424212) (lf 1117010364392734806) (lf 8560145030894435418160) (lf 1279055281468424212)) (node (lf 4094124085) (lf 8855473077860397006892) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 137999045009434) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 7969876220142187741192) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 319525) (lf 1116992771199516696) (lf 319525) (lf 319525)) (node (lf 5973270537) (lf 7822284278442500816950) (lf 5973270537) (lf 5973270537)) (node (lf 56631493189671) (lf 1130507970409906202) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 126450682494987) (lf 7969903249436533407766) (lf 1187979)) (node (lf 12819243183) (lf 8264952078723155656732) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 9150593969139103825978) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 1130522266879852612) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 810733704834072708) (lf 100064618692662) (lf 7231916401692590342182) (lf 810733704834072708)) (node (lf 105015642742935) (lf 819749696221659180) (lf 105015642742935) (lf 105015642742935)) (node (lf 972894631594852500) (lf 8265105231896812109908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775456473) (lf 6272631650169745866760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 7674737351848366751806) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 7084387492795500675124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 1130494775062216712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 8560226073697495678984) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3506545) (lf 7969930269934786052116) (lf 581639)) (node (lf 860209) (lf 954875276826345496) (lf 860209) (lf 860209)) (node (lf 58829174317131) (lf 7896161326730020814902) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266394278) (lf 1130514568150859812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 7969786158045244817434) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 8486340029205837201436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510223437) (lf 8486457142587358347328) (lf 6510223437) (lf 6510223437)) (node (lf 132507124957392) (lf 1130525566220091472) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 963857191810515078) (lf 1080966174479351866) (lf 7453367402570055188518) (lf 963857191810515078)) (node (lf 450585) (lf 8265006130714777223212) (lf 450585) (lf 450585)) (node (lf 122610110881991) (lf 1080980466318524500) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640652382) (lf 7674593206973476683784) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15101075615) (lf 810733698323546136) (lf 8560262135479863541828) (lf 15101075615)) (node (lf 12953567408) (lf 8855301945472603127860) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162959) (lf 1130488178260787212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 7453151215494289850380) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3391869) (lf 6272640665065582018582) (lf 106507)) (node (lf 837765199746654346) (lf 117654858416152) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 8486511180285328752694) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 1071947978631921702) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 819754097556504628) (lf 7969741127546529169444) (lf 1204243)) (node (lf 3959873587) (lf 963856089278496796) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823360118928) (lf 9150593972437638709312) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 112159515033676) (lf 8781587019075087368230) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 8855392013067104190508) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882133) (lf 1080990361923141722) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7453277314084833198088) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 864785690750451736) (lf 8781623070961850581072) (lf 11208532131)) (node (lf 1613893) (lf 9150539922645040398388) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1044912087216488460) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375437) (lf 7969732107153134878732) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 7010528436916257636364) (lf 548869)) (node (lf 12013854883) (lf 1008900880973791256) (lf 8781650096957661364312) (lf 12013854883)) (node (lf 13758931139) (lf 8855401024664405458996) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961617) (lf 1130494775867523092) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1269899) (lf 3539325) (lf 7453232285785140805654) (lf 1269899)) (node (lf 33538393350187) (lf 136347495645208) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124497688531386436) (lf 1080963973644107830) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030211084363) (lf 1130512369530224682) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5570256915) (lf 954862086109429812) (lf 7969759141945038684196) (lf 5570256915)) (node (lf 12148170915) (lf 1116978477548650524) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1116998268758081600) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 6051198663690790535176) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1035944469373550603) (lf 7969786166841337839658) (lf 102815008792731)) (node (lf 11584834534455804051498) (lf 9150548925446248644652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901719) (lf 1035951066711900256) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 8781442887394336833544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3211615) (lf 7674521155976508391444) (lf 1597579)) (node (lf 6912663591) (lf 1116991671687872536) (lf 6912663591) (lf 6912663591)) (node (lf 1035945575395639430) (lf 9150666023434607001652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15235326117) (lf 1130514567211335702) (lf 15235326117) (lf 15235326117))) (node (node (lf 95118293049477) (lf 102263909990424) (lf 8560145016600784257046) (lf 95118293049477)) (node (lf 3288719399) (lf 8264916049926136627228) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 8855392020763685584954) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 918834388870463542) (lf 8191327236412815376420) (lf 46732801187861)) (node (lf 99517749035156) (lf 7896017206044386557996) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307530437) (lf 8486511192379956658252) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7453160220494521352200) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361549) (lf 9329000538) (lf 7969885249331675054128) (lf 10537361549)) (node (lf 4362575901) (lf 6863008549512073887796) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570708) (lf 138001863581764) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293467) (lf 7969885227341442498568) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 7046832167) (lf 102261695397912) (lf 7046832167) (lf 7046832167)) (node (lf 7047159877) (lf 864791191127326774) (lf 7047159877) (lf 7047159877)) (node (lf 108203214782563847118569510) (lf 1130522264061280282) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1302667) (lf 131950724382744) (lf 8781623039076013375510) (lf 1302667)) (node (lf 12819226791) (lf 6863008536317934354460) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 9150666026733141884986) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946225) (lf 1130522267014070342) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087519248516) (lf 1116992772475125814) (lf 8191147093527231856678) (lf 954862087519248516)) (node (lf 1107989974220161174) (lf 7527109346167288709164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232775721031) (lf 1035944469373599828) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712007896) (lf 7674584199774221926408) (lf 16712007896) (lf 16712007896))) (node (node (lf 1302683) (lf 1080990361923141643) (lf 7969930293024530235454) (lf 1302683)) (node (lf 106115691372703) (lf 8486340042399976734772) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 8560289124092278980616) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3506547) (lf 8781650059574266019860) (lf 1122313)) (node (lf 58827831894059) (lf 1080976068271767576) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 8855392018564662329398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1130496976098770982) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 954857688331354156) (lf 8191246166121964421146) (lf 5436219409)) (node (lf 132504104607917) (lf 864776896402423836) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223377) (lf 963875880487796800) (lf 6510223377) (lf 6510223377)) (node (lf 958563) (lf 1130525566756962392) (lf 958563) (lf 958563))) (node (node (lf 1677910025) (lf 1035933476472012864) (lf 7674737338654227218470) (lf 1677910025)) (node (lf 8120705077) (lf 7822338316140471222316) (lf 8120705077) (lf 8120705077)) (node (lf 118211661586583) (lf 1080981565830021206) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 6494019600652427411464) (lf 3219847) (lf 3219847))) (node (node (lf 105563720745104) (lf 954848888546885656) (lf 8191291226307494019142) (lf 105563720745104)) (node (lf 6644392003) (lf 8265060178308352278580) (lf 6644392003) (lf 6644392003)) (node (lf 123160269275294) (lf 792710508083281932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 8560081960708442816524) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1116987273641295896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 98963160776756) (lf 13758931077) (lf 13758931077)) (node (lf 1013431976714764496) (lf 1130512368053829652) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740152582149) (lf 3441023) (lf 8560036930209727168534) (lf 24740152582149)) (node (lf 90673421238059478307651620) (lf 126450951569432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 8265006138411358617658) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 1130525563669954602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 7453277329477995986980) (lf 14161191059)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 8486457149184428113996) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7305577260705321746440) (lf 991349) (lf 991349))) (node (node (lf 837755303000948874) (lf 117657073041494) (lf 7674737340853250474026) (lf 837755303000948874)) (node (lf 105015911276715) (lf 1080958476085837868) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 1117015860944126048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 7674701293364533772296) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8781343814799604269076) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 954863182198259736) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270597) (lf 837769592289312822) (lf 5973270597) (lf 5973270597)) (node (lf 127558517031076) (lf 1130525562327777302) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 6346382602072256233604) (lf 116557292929048) (lf 7674728322658879438870) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 9150359765465805717532) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1035930175722438714) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 1130517868430622782) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516339626131) (lf 100064618561590) (lf 7010528451209908797478) (lf 99516339626131)) (node (lf 4228309031) (lf 810742498040643628) (lf 4228309031) (lf 4228309031)) (node (lf 117112149942421) (lf 1035940071595622476) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 8781325793804024987656) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312397) (lf 1035951068658057312) (lf 8191327243009885143088) (lf 10537312397)) (node (lf 1564735) (lf 7896026217641687826484) (lf 1564735) (lf 1564735)) (node (lf 136354476007638) (lf 138004682154094) (lf 136354476007638) (lf 136354476007638)) (node (lf 3522845) (lf 7674755336560062316552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 8781532965983954173972) (lf 11074183301)) (node (lf 401445) (lf 963875879145439256) (lf 401445) (lf 401445)) (node (lf 5973352457) (lf 7896125297933001785398) (lf 5973352457) (lf 5973352457)) (node (lf 131407277777063) (lf 1130494776941264932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 810733703893778460) (lf 7453232287984164061210) (lf 1433735)) (node (lf 1450033) (lf 819740901202378780) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 8486421113790339317824) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 1130517869235929162) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 102263910252602) (lf 7453340380972290916390) (lf 84023517438318590189256710)) (node (lf 4362526773) (lf 837764095804915756) (lf 4362526773) (lf 4362526773)) (node (lf 52232641372183) (lf 8486511196778003169364) (lf 52232641372183) (lf 52232641372183)) (node (lf 208914994790460) (lf 8781388844198808289288) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 7969885260326791331908) (lf 10671579287)) (node (lf 864796144299262110) (lf 7527136372163099492404) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204809) (lf 3424633) (lf 8191048005539336503318) (lf 204809)) (node (lf 90068884532267570048622602) (lf 1008922871206674456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 8486466144289054965814) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032807) (lf 1130512369261789222) (lf 8121032807) (lf 8121032807))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 8781623041275036631066) (lf 14026940557)) (node (lf 1080969475564880044) (lf 9150503880653881835548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178595533) (lf 1035933474257322048) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899))) (node (node (lf 48929945329673) (lf 1116998269764829248) (lf 7969903258232626429990) (lf 48929945329673)) (node (lf 532505) (lf 918828889097732140) (lf 532505) (lf 532505)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 7674611221371986198536) (lf 3293443) (lf 3293443))) (node (node (lf 123158188507280) (lf 1035913683047514136) (lf 8781623065464292442182) (lf 123158188507280)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130511268005314572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408201) (lf 7231799293808627335180) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8191264172823892541452) (lf 1335429)) (node (lf 12148056227) (lf 918833285130780696) (lf 12148056227) (lf 12148056227)) (node (lf 6912925767) (lf 1008905279691817012) (lf 6912925767) (lf 6912925767)) (node (lf 7181459491) (lf 1130534358286712852) (lf 7181459491) (lf 7181459491))) (node (node (lf 42334217805837) (lf 136348770959367) (lf 7453250300183650320406) (lf 42334217805837)) (node (lf 95119232770189) (lf 1117024657037197336) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9150449853951027707962) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355929156955920744490) (lf 1130511270421233712) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12013756563) (lf 98965375500340) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 1482805) (lf 1080949679992946716) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 963882476483821644) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 991351) (lf 8191020976244990836744) (lf 991351) (lf 991351))) (node (node (lf 33537051025429) (lf 1035945568885194763) (lf 8560262121186212380714) (lf 33537051025429)) (node (lf 1126002723126591642) (lf 8855446056262632734764) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426865689) (lf 1117024657037197418) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7969732111551181389844) (lf 2483101701)) (node (lf 1035927981531652230) (lf 1035927976698888216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047094343) (lf 8855274924974350483510) (lf 7047094343) (lf 7047094343)) (node (lf 61029942616135) (lf 765696606900404250) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 123154362794008) (lf 7969885235038023893014) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 7527082315773431414812) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8486511182484352008250) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 1130534361105285182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 8560054953404329705510) (lf 117108525670533)) (node (lf 105015642841255) (lf 7084369473998944649260) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 1117004865827848268) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 7674539163777948139528) (lf 2039929) (lf 2039929))) (node (node (lf 990878240020267148) (lf 1080987064931844192) (lf 7305793463174249873470) (lf 990878240020267148)) (node (lf 4228341815) (lf 819754095341912116) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 1130488177992351752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 8781559980984648679432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3441009) (lf 8781541973183208931348) (lf 73735)) (node (lf 860197) (lf 105560230330392) (lf 860197) (lf 860197)) (node (lf 12101532535098593296392) (lf 918834386655871030) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131407143297191) (lf 1130507971080994852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 7010528444612839030810) (lf 1695919)) (node (lf 7583703085) (lf 7896044218846057807900) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 7896161332227578953792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074417) (lf 1130534361910591562) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 102261695397895) (lf 8560145025396877279270) (lf 118209782145171)) (node (lf 532535) (lf 7822284272944942678060) (lf 532535) (lf 532535)) (node (lf 103367511432038939215052822) (lf 1035944469642133588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986864191) (lf 7231871349203642138632) (lf 7986864191) (lf 7986864191))) (node (node (lf 14966841503) (lf 1117024658043895920) (lf 7969930296323065118788) (lf 14966841503)) (node (lf 4362592305) (lf 8265006135112823734324) (lf 4362592305) (lf 4362592305)) (node (lf 6376087639) (lf 1130534357481406472) (lf 6376087639) (lf 6376087639)) (node (lf 3473723) (lf 7010429357724455305228) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9195012228) (lf 3187075) (lf 7010501420816051503126) (lf 9195012228)) (node (lf 102816082649251) (lf 117653784674328) (lf 102816082649251) (lf 102816082649251)) (node (lf 112163810721930) (lf 100062672404534) (lf 112163810721930) (lf 112163810721930)) (node (lf 925801) (lf 1130522264866586662) (lf 925801) (lf 925801))) (node (node (lf 1450129) (lf 1116987274648551468) (lf 7305658340891777351716) (lf 1450129)) (node (lf 1466419) (lf 8855392004271011168284) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 8486511185782886891584) (lf 132506252353681) (lf 132506252353681)) (node (lf 13651122103079349665842) (lf 6272523563778688778248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50029725442067) (lf 1008918476045942860) (lf 7969930279830390702118) (lf 50029725442067)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1080987063388209242) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 7010555456314998652936) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 810742494416699416) (lf 8781623067663315697738) (lf 2886000675)) (node (lf 14161633475) (lf 8486457135990288580660) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818512) (lf 1130517865075179532) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260747) (lf 7010456379322219577356) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 5682272796012252938260) (lf 1335431)) (node (lf 12148056197) (lf 1008905279020367896) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136398098442) (lf 98965375057944) (lf 7305766419586253045782) (lf 81000834017453136398098442)) (node (lf 95119165653132) (lf 7084324429206577840156) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301325) (lf 918836585679126586) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742765) (lf 1130522265537675312) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801122323) (lf 837769590141796359) (lf 7969885242734605287460) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 6862999537914772619308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 1035940071327088716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974935) (lf 6124994647185017716744) (lf 974935) (lf 974935))) (node (node (lf 1279055281468424204) (lf 123154631229530) (lf 7305793455477668479024) (lf 1279055281468424204)) (node (lf 4094124077) (lf 9150620983040286703660) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509781) (lf 137999716098084) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 8191237149027105013768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 7969786154746709934100) (lf 4630618117)) (node (lf 2617548809) (lf 864793387331960856) (lf 2617548809) (lf 2617548809)) (node (lf 7047012361) (lf 7896071254737473241142) (lf 7047012361) (lf 7047012361)) (node (lf 61029808136231) (lf 1130511268944838682) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 9060565016) (lf 7969930271034297679894) (lf 1187975)) (node (lf 16040468655) (lf 8486313007608072929308) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1035930175990972474) (lf 7449731143) (lf 7449731143)) (node (lf 131957436039342) (lf 1130525565414785092) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 954848892909928580) (lf 100064887128118) (lf 7305703377987562766374) (lf 954848892909928580)) (node (lf 135802505322647) (lf 8264961094718503436332) (lf 135802505322647) (lf 135802505322647)) (node (lf 990909030104334484) (lf 963886875604074580) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339416) (lf 6493992579054663139336) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 7969885257028256448574) (lf 6375596059)) (node (lf 106115691405495) (lf 7527109350565335220276) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558295504352788506) (lf 1130496974085505032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 8781587002582412951560) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3359091) (lf 8781587009179482718228) (lf 1122439)) (node (lf 7046832137) (lf 963882476215304216) (lf 7046832137) (lf 7046832137)) (node (lf 50032947060803) (lf 954863182601158710) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 1130517866685792292) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 8781442897289941483546) (lf 3288473613)) (node (lf 106114751783085) (lf 837755299711893532) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583965261) (lf 954868681233039424) (lf 7583965261) (lf 7583965261)) (node (lf 132507124957360) (lf 1044949470611832912) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 963870385950048390) (lf 1116994971229945914) (lf 7674728331454972461094) (lf 963870385950048390)) (node (lf 991287) (lf 8486367059599694495788) (lf 991287) (lf 991287)) (node (lf 122610110881943) (lf 1117009263874359380) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652350) (lf 7969741112153366380552) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12953297041) (lf 819740897712504856) (lf 8781650085962545086532) (lf 12953297041)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 738667312554737676) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277119) (lf 7674512144379207122956) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3416479) (lf 6494001593950499291158) (lf 221195)) (node (lf 837764100167843978) (lf 1080981565829988376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162635) (lf 1008906379203444790) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 1130534359494672422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 837768496066019380) (lf 8191102056431446442020) (lf 1543675923)) (node (lf 3959840803) (lf 9150548916650155622428) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906966672) (lf 1035933474525855808) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 7453115184498247565320) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 1117004866834595916) (lf 8191327237512327004198) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 9150539918246993887276) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106603545) (lf 1117019159478976602) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 918828887084204056) (lf 8560289163674697580624) (lf 11476967587)) (node (lf 5704818755) (lf 963869282344288308) (lf 5704818755) (lf 5704818755)) (node (lf 15101321437) (lf 1130534357749841932) (lf 15101321437) (lf 15101321437)) (node (lf 3391821) (lf 8560027917512914272268) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286739) (lf 3391829) (lf 7453250294686092181516) (lf 286739)) (node (lf 15235080355) (lf 1035922479140667416) (lf 8781695132953935151192) (lf 15235080355)) (node (lf 14295802051) (lf 9150548929844295155764) (lf 14295802051) (lf 14295802051)) (node (lf 15101305049) (lf 1130496974890811412) (lf 15101305049) (lf 15101305049))) (node (node (lf 1400971) (lf 3359103) (lf 7674593214670058078230) (lf 1400971)) (node (lf 26941055131661) (lf 123152416636952) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 1116992771199942710) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 59930564976683) (lf 1130514568553513002) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10134659219) (lf 963869285364187188) (lf 8781415881189735350308) (lf 10134659219)) (node (lf 12148170899) (lf 8486511165991677591580) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 6124985639985762959368) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 1117009264881107028) (lf 7453340383171314171946) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 1008900880974168108) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401625) (lf 8855473106447699329120) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 7231979435594699227144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3293535) (lf 7969669061156398088212) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 837769590141796376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 7084387493895012302902) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15637979301) (lf 936831193717538838) (lf 15637979301) (lf 15637979301))) (node (node (lf 112710479093893) (lf 105562176487448) (lf 8781505945485701529622) (lf 112710479093893)) (node (lf 4228259887) (lf 8486276978811053899804) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 9150539925943575281722) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 1130511271360757822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 954863185889493046) (lf 8560262117887677497380) (lf 83417800140907063963435012)) (node (lf 12148048020) (lf 810742496966901804) (lf 12148048020) (lf 12148048020)) (node (lf 119311307530389) (lf 1008918473831350348) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 7674521149379438624776) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345243) (lf 131950724382810) (lf 7969930285327948841008) (lf 14832345243)) (node (lf 4094074925) (lf 7084369478396991160372) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687700) (lf 138001997799494) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391773) (lf 8191246156226359771144) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 319497) (lf 1116994970222805016) (lf 319497) (lf 319497)) (node (lf 5973254153) (lf 8855301946572114755638) (lf 5973254153) (lf 5973254153)) (node (lf 128108608643239) (lf 1130525562596212762) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433739) (lf 136348502523928) (lf 7453223280784909303834) (lf 1433739)) (node (lf 16040452263) (lf 7084369465202851627036) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7822338327135587500096) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 1130525565549002822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 918836587893719098) (lf 8560081975002093977638) (lf 1237015)) (node (lf 1107986125593821334) (lf 837764094731173932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232775720983) (lf 116555346821204) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 7969732104954111623176) (lf 2056379) (lf 2056379))) (node (node (lf 1302679) (lf 1080990363735162982) (lf 8191327250706466537534) (lf 1302679)) (node (lf 7084410014100092207262) (lf 837768493851426868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 8781695088973470040072) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 6272586621870053474326) (lf 1677860873)) (node (lf 58827831861283) (lf 1117004865827602456) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 9150539923744552026166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 1130500274633703462) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 963864887586111532) (lf 8781541976481743814682) (lf 9731940489)) (node (lf 132503030833297) (lf 8265006121918684200988) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965201) (lf 8855401031261475225664) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 1130531064315183192) (lf 958547) (lf 958547))) (node (node (lf 48929945346057) (lf 1035933474257109003) (lf 8191246172719034187814) (lf 48929945346057)) (node (lf 434201) (lf 918828888023990316) (lf 434201) (lf 434201)) (node (lf 122609976533143) (lf 1117010363385856086) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 7010528434717234380808) (lf 3252619) (lf 3252619))) (node (node (lf 123155906789520) (lf 963856087935844376) (lf 8560226107782356140102) (lf 123155906789520)) (node (lf 13356277955) (lf 8486421107193269551156) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 1130500272888872972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211591) (lf 6051207673089068548108) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 8781442889593360089100) (lf 1106053)) (node (lf 1351717) (lf 819754091852234776) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 1080962874132348980) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 1130514567077117972) (lf 1859683) (lf 1859683))) (node (node (lf 24740957921293) (lf 3473791) (lf 8781397859094644441110) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 1117019159478976536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 8486367067296275890234) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164705535475786) (lf 1130531061228175402) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10403111059) (lf 1035926877187244043) (lf 7674638258362913259556) (lf 10403111059)) (node (lf 12550824099) (lf 1035913683316555804) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 954875278302806092) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 7453151213295266594824) (lf 958549) (lf 958549))) (node (node (lf 837756402512576650) (lf 1008923973335646294) (lf 8781541985277836836906) (lf 837756402512576650)) (node (lf 1126004372998078634) (lf 1116987273641672748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287332377) (lf 9150666047623862812768) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 7969849198544423469064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3440993) (lf 6493992585651732906004) (lf 1089541)) (node (lf 819750800901554310) (lf 963870381587218456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047012421) (lf 8264979114614571089974) (lf 7047012421) (lf 7047012421)) (node (lf 15168209060) (lf 1130534358420930582) (lf 15168209060) (lf 15168209060))) (node (node (lf 7526974222789667537028) (lf 117656804573208) (lf 7969876227838769135638) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 6715425576528734748700) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 102261695660090) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 1130522266477199422) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670547) (lf 100064886997046) (lf 7305676356389798494246) (lf 117108525670547)) (node (lf 4228309015) (lf 8855247897879028072492) (lf 4228309015) (lf 4228309015)) (node (lf 121510599237829) (lf 8855473095452583051340) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 7010456377123196321800) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345237) (lf 1035951066443415563) (lf 8560262124484747264048) (lf 14832345237)) (node (lf 35738356244535) (lf 819754094268170292) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007636) (lf 1130480481410842632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 7969903241739952013320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7674737328758622568468) (lf 13221666949)) (node (lf 3288637449) (lf 105559156588568) (lf 3288637449) (lf 3288637449)) (node (lf 7047094281) (lf 918834385582129206) (lf 7047094281) (lf 7047094281)) (node (lf 135805324288199) (lf 1130496975964553252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 819740903416971292) (lf 7674593216869081333786) (lf 1695879)) (node (lf 3288719405) (lf 8855256896282189807644) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 918839884214009920) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510795824) (lf 1130522267282505802) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 1008908580441292858) (lf 7674701309857208188966) (lf 84023517546404981246148614)) (node (lf 450613) (lf 8855274919476792344620) (lf 450613) (lf 450613)) (node (lf 103367511432038939215151174) (lf 1008922871877861460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 6272640657369000624136) (lf 2056413) (lf 2056413))) (node (node (lf 12819095707) (lf 131950724382826) (lf 8560181070686570725444) (lf 12819095707)) (node (lf 864796144030826654) (lf 7822284277342989189172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 6124985642184786214924) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 6125057705276382412822) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 116555346771992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 8855401025763917086774) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032807) (lf 1130514568285077542) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187977) (lf 1035922481624170540) (lf 6272640672762163413028) (lf 1187977)) (node (lf 1080961229026328720) (lf 954848888949997596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 105560230543424) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 1130534363923857512) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 1116998270033264704) (lf 8191264187117543702566) (lf 5972893717)) (node (lf 991297) (lf 8855355984270085161004) (lf 991297) (lf 991297)) (node (lf 9076770979996205891734) (lf 1035945569153761366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 7969759126551875895304) (lf 3318163) (lf 3318163))) (node (node (lf 123158188490896) (lf 85769020735512) (lf 8560289158177139441734) (lf 123158188490896)) (node (lf 13624729795) (lf 7896161325630509187124) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 891789699885613068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424585) (lf 7453160222693544607756) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8781559983183671934988) (lf 1597573)) (node (lf 99517413499013) (lf 954862082686615576) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 1130488178931875862) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 85770966892568) (lf 7674611229068567592982) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 918836584605384762) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164155175485482) (lf 1130512369932877872) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161240211) (lf 1080962875944468532) (lf 7453340379872779288612) (lf 14161240211)) (node (lf 3557187605) (lf 1116978477548781596) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8559955857719852957704) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 117657073172566) (lf 7674701315354766327856) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 137997837049864) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 7453367386077380771848) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7453232284685629177876) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 100062672109592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436399625) (lf 9150422830154240180278) (lf 5436399625) (lf 5436399625)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 123154631229464) (lf 8191246163922941165590) (lf 385041)) (node (lf 11879702699) (lf 7822230220953321111580) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1008908578226700346) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235982) (lf 1130512371275055172) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136348821) (lf 1035927976698888203) (lf 8781415882289246978086) (lf 117110136348821)) (node (lf 105015642841239) (lf 7527091331768779194412) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217476) (lf 9150666036628746534988) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121032793) (lf 8191047997842755108872) (lf 8121032793) (lf 8121032793))) (node (node (lf 1302559) (lf 1117015860944044039) (lf 7674728344649111994430) (lf 1302559)) (node (lf 4228341807) (lf 8855256909476329340980) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224275530) (lf 1130493675550572552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7969930263337716285448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3457393) (lf 7674755343157132083220) (lf 188423)) (node (lf 7046733833) (lf 1080969471201902616) (lf 7046733833) (lf 7046733833)) (node (lf 12101532535098593280008) (lf 8855355989767643299894) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 135805189808295) (lf 1130511269615927332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581133446) (lf 85771235967004) (lf 7453250302382673575962) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 837755298638151708) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 954868680159297600) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 1130522267685158992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 102263641948218) (lf 8781505954281794551846) (lf 118209782210711)) (node (lf 4362526745) (lf 7896071249239915102252) (lf 4362526745) (lf 4362526745)) (node (lf 119311441748167) (lf 8855473099850629562452) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986733119) (lf 7305658325498614562824) (lf 7986733119) (lf 7986733119))) (node (node (lf 12953313437) (lf 1117024658312331376) (lf 8560226106682844512324) (lf 12953313437)) (node (lf 1441187619047702576) (lf 8486367063997741006900) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087631) (lf 1130484879725854732) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 7231790286609372577804) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9664798854) (lf 3219847) (lf 7453223278585886048278) (lf 9664798854)) (node (lf 6862972516324592599178) (lf 1008923970718318616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113263322349706) (lf 1080963973643976758) (lf 113263322349706) (lf 113263322349706)) (node (lf 991337) (lf 1130525563401519142) (lf 991337) (lf 991337))) (node (node (lf 1712273) (lf 1116987274916986924) (lf 7453232293481722200100) (lf 1712273)) (node (lf 3691421747) (lf 9150539909450900865052) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670284) (lf 1008911876761583680) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056439) (lf 6493884492663606050824) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 1035940071326973963) (lf 8191291208715307974694) (lf 50031738724379)) (node (lf 34638710399019) (lf 8486457131592242069548) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287348821) (lf 1117015860944044122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 7231916385199915925512) (lf 3383707) (lf 3383707))) (node (node (lf 3422904355) (lf 819749693805658136) (lf 8191327260602071187536) (lf 3422904355)) (node (lf 15235375299) (lf 954862084163272756) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 1130522263121756172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293515) (lf 7453178237092054122508) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 6124994653782087483412) (lf 1597575)) (node (lf 810742502000967812) (lf 1035926877187244056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023109831) (lf 9150620987438333214772) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 1130500273559961622) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 100064618266648) (lf 7453340372176197894166) (lf 95118293082253)) (node (lf 96768634421388) (lf 7527046286976412385308) (lf 96768634421388) (lf 96768634421388)) (node (lf 121509793800333) (lf 9150503897146556252218) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1130525564072607792) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 837769595577647158) (lf 7674755351953225105444) (lf 29139004497941)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 112157300310092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974903) (lf 6493929528659879837704) (lf 974903) (lf 974903))) (node (node (lf 10478020865789331144716) (lf 126452897726554) (lf 7674728336952530599984) (lf 10478020865789331144716)) (node (lf 4094124061) (lf 1080958476085968940) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043093) (lf 138000118751274) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 8560172030501967134728) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 8781442893991406600212) (lf 9463472261)) (node (lf 7046750245) (lf 954865381221548056) (lf 7046750245) (lf 7046750245)) (node (lf 5973352517) (lf 864791190053584950) (lf 5973352517) (lf 5973352517)) (node (lf 108203214782563847118798918) (lf 1130512368456482842) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 7113736203) (lf 8191291199919214952470) (lf 1302673)) (node (lf 11745452199) (lf 810733701947621404) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 8855473085556978401338) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 1130534361507938372) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 954862087519248530) (lf 1080963975187660854) (lf 7453277330577507614758) (lf 954862087519248530)) (node (lf 135801968320663) (lf 819749697295401004) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573102740) (lf 8855401042256591503444) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712122600) (lf 7231862342004387381256) (lf 16712122600) (lf 16712122600))) (node (node (lf 4228112407) (lf 126450951569419) (lf 8191246185913173721150) (lf 4228112407)) (node (lf 106115691405487) (lf 7822257255745224917044) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 792708309060026376) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 8191327221019652587528) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3391859) (lf 8191327227616722354196) (lf 1237127)) (node (lf 860169) (lf 1008918473160097816) (lf 860169) (lf 860169)) (node (lf 58829979623499) (lf 8265096208204882935862) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 1130525563267301412) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 837764092583575559) (lf 7674728324857902694426) (lf 5435957261)) (node (lf 132503030849709) (lf 8855274910680699322396) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436448785) (lf 8855392024062220468288) (lf 5436448785) (lf 5436448785)) (node (lf 132507124760752) (lf 1130531063778312272) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 963870386419851398) (lf 1116994971498381370) (lf 7969876236634862157862) (lf 963870386419851398)) (node (lf 8120623129) (lf 864785693569187884) (lf 8120623129) (lf 8120623129)) (node (lf 119311441649815) (lf 9150666041026793046100) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 8191102041038283653128) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15100780689) (lf 837755296490422296) (lf 8781695121958818873412) (lf 15100780689)) (node (lf 5033730115) (lf 7822338320538517733428) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 1130493675819008012) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3441021) (lf 7010510428015306260502) (lf 352267)) (node (lf 837765199679471754) (lf 1117010363385823256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 9150593966940080570422) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081641) (lf 1130500274902138922) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812111379) (lf 864790093561856052) (lf 8560036937906308562980) (lf 1812111379)) (node (lf 3959840787) (lf 1008892084881145884) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069898670224) (lf 8855473088855513284672) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056419) (lf 7674476113383164837896) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251082) (lf 1117004867103031372) (lf 8560262118987189125158) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 963864884297777196) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288983) (lf 131948912394330) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 7969786148149640167432) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 954857684640038936) (lf 8781650092559614853200) (lf 12013838499)) (node (lf 5704884293) (lf 8265105214304626065460) (lf 5704884293) (lf 5704884293)) (node (lf 123710025179345) (lf 1130485979774369812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457357) (lf 7231871351402665394188) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 7969759128750899150860) (lf 548883)) (node (lf 12013887651) (lf 94565113888792) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 1008905279020679220) (lf 14295867589) (lf 14295867589)) (node (lf 15101305041) (lf 1130500273425743892) (lf 15101305041) (lf 15101305041))) (node (node (lf 1663115) (lf 3383707) (lf 7969741119849947774998) (lf 1663115)) (node (lf 24741897609229) (lf 1080987063388209176) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 7896071256936496496698) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030076801099) (lf 1130517867088445482) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403094675) (lf 963869285632622644) (lf 7231916400593078714404) (lf 10403094675)) (node (lf 12550856883) (lf 1008892085552283676) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 954875277229064268) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 6493920521460625080328) (lf 1728691) (lf 1728691))) (node (node (lf 711654513434574986) (lf 1117009265149542484) (lf 8781505956480817807402) (lf 711654513434574986)) (node (lf 11584834534455803985946) (lf 1035922479141044268) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426882073) (lf 9150621011627589025888) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 7305766411889671651336) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8781325800401094754324) (lf 1597587)) (node (lf 100617059360931) (lf 864791188308672536) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466157489704943750) (lf 7527109351664846848054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15571108036) (lf 1130517865746268182) (lf 15571108036) (lf 15571108036))) (node (node (lf 112711552835717) (lf 105562444922904) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 7449485359) (lf 774704904928591900) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 963872580879171642) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584211051) (lf 1130512370872401982) (lf 7584211051) (lf 7584211051))) (node (node (lf 83418980732527781374738436) (lf 963870384875814966) (lf 8781623046772594769956) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 8855446073854818779212) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 7969669054559328321544) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 136348502523994) (lf 8191291214212866113584) (lf 86322065875085)) (node (lf 4094074909) (lf 7527091336166825705524) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570708) (lf 138002668888144) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3440925) (lf 8560181037701221892104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 860199) (lf 918839882200645656) (lf 860199) (lf 860199)) (node (lf 7046995977) (lf 9150449851752004452406) (lf 7046995977) (lf 7046995977)) (node (lf 135805726957799) (lf 1130531060154433562) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 136348770959384) (lf 7969732114849716273178) (lf 1695883)) (node (lf 16040583343) (lf 7822239228152575868956) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 918839883140268096) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 1130531063107223622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 954865384912748602) (lf 8781442903887011250214) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 8264979109117012951084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106488855) (lf 1080980466318393428) (lf 48934106488855) (lf 48934106488855)) (node (lf 958525) (lf 8191093033839028895752) (lf 958525) (lf 958525))) (node (node (lf 1564831) (lf 1117019160485757030) (lf 8560262132181328658494) (lf 1564831)) (node (lf 864796144299327662) (lf 8855274923874838855732) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (node (lf 3522861) (lf 5534689831825006821388) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 7453178242589612261398) (lf 1677860873)) (node (lf 90067113590792198824411146) (lf 963886874261880856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 963870381855916086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584161895) (lf 1130507971215212582) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187981) (lf 94567328858156) (lf 7969903251635556663322) (lf 1187981)) (node (lf 132504104607889) (lf 864776897476165660) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 9150548936441364922432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 1130534362850115672) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 1035933476740448320) (lf 8560181054193896308774) (lf 5972893719)) (node (lf 991285) (lf 8265060173910305767468) (lf 991285) (lf 991285)) (node (lf 9076798002144061571270) (lf 1008923971389489238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 7305676339897124077576) (lf 3260675) (lf 3260675))) (node (node (lf 123158188507292) (lf 85767946993688) (lf 8191327255104513048646) (lf 123158188507292)) (node (lf 13624713411) (lf 918833287144243252) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 855760902866583564) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227975) (lf 6272568601973985820684) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7453340366678639755276) (lf 1138821)) (node (lf 3557138469) (lf 837768490630152216) (lf 3557138469) (lf 3557138469)) (node (lf 954875284410613892) (lf 1116991671688183860) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957888517) (lf 3506559) (lf 6494019608349008805910) (lf 24740957888517)) (node (lf 97318390292645) (lf 131948912394264) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 864793390150582330) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535475754) (lf 1130534359763107882) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 7969786163542802956324) (lf 12013723795)) (node (lf 12550824083) (lf 8855473069064303984668) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 8855392030659290234956) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 7674512142180183867400) (lf 958517) (lf 958517))) (node (node (lf 1286173) (lf 1008923973604081750) (lf 8781587021274110623786) (lf 1286173)) (node (lf 1126004372998078618) (lf 8486511174787770613804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 1117019159479009382) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 8560145008904202862600) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3473761) (lf 7305649324896429572116) (lf 872488965)) (node (lf 1035923583015338118) (lf 100061598367768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4765294601) (lf 8486340043499488362550) (lf 4765294601) (lf 4765294601)) (node (lf 15570862244) (lf 1130493676758532122) (lf 15570862244) (lf 15570862244))) (node (node (lf 7527046280383705464964) (lf 117657073008664) (lf 8191237156723686408214) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 6862999529118679597084) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1080966172667232314) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 1130525565012131902) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 1008906381149601846) (lf 7453250308979743342630) (lf 117110136283283)) (node (lf 3691307031) (lf 9150395803058917769260) (lf 3691307031) (lf 3691307031)) (node (lf 121510599237781) (lf 9150621000632472748108) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 7305604282303086018568) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832345229) (lf 1035951068926492768) (lf 8781650074967428808752) (lf 14832345229)) (node (lf 4362592315) (lf 8264961099116549947444) (lf 4362592315) (lf 4362592315)) (node (lf 52232909905995) (lf 1130484879457419272) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 8191264170624869285896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 7969885233938512265236) (lf 13221798021)) (node (lf 7046832165) (lf 1008911876090232856) (lf 7046832165) (lf 7046832165)) (node (lf 7047159817) (lf 8265060179407863906358) (lf 7047159817) (lf 7047159817)) (node (lf 128108608413863) (lf 792723702222815268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 837755301926486044) (lf 8191102050933888303130) (lf 1433759)) (node (lf 7583703087) (lf 7084387479601361141788) (lf 7583703087) (lf 7583703087)) (node (lf 16040714439) (lf 8855355995265201438784) (lf 16040714439) (lf 16040714439)) (node (lf 13577312604388730732592) (lf 1130525565817438282) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546408279848181766) (lf 1035930175722176523) (lf 7969849215037097885734) (lf 84023517546408279848181766)) (node (lf 3691421721) (lf 9150422824656682041388) (lf 3691421721) (lf 3691421721)) (node (lf 103367511432038939215151126) (lf 8855446078252865290324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2048220) (lf 6494001586253917896712) (lf 2048220) (lf 2048220))) (node (node (lf 12819095703) (lf 136348502524010) (lf 7969903274725300846660) (lf 12819095703)) (node (lf 860289795624386718) (lf 7896071253637961613364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338139) (lf 1044909888193232904) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 6272559594774731063308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 6272631657866327261206) (lf 79174032212100)) (node (lf 102816082665643) (lf 1080980466318344216) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1008906378532306998) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 860263) (lf 936839989810561062) (lf 860263) (lf 860263))) (node (node (lf 11879456905) (lf 94567328989228) (lf 6494001601647080685604) (lf 11879456905)) (node (lf 1080969475564880016) (lf 8265096193911231774748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353741) (lf 1080969471202115648) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 5460866824533992112136) (lf 811059) (lf 811059))) (node (node (lf 5972893705) (lf 954875280517398604) (lf 8560199068592405823526) (lf 5972893705)) (node (lf 8120705049) (lf 9150503889449974857772) (lf 8120705049) (lf 8120705049)) (node (lf 9076798002144061472918) (lf 1080981565830152278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 8560054936911655288840) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 1080949679992307736) (lf 8781650087062056714310) (lf 1335331)) (node (lf 14161600707) (lf 954862083089530932) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 1130512367516958732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 7674521151578461880332) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8781623033578455236620) (lf 1138823)) (node (lf 12148121765) (lf 963869282075574296) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 9150593965840568942644) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 1130493676490096662) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 94567328481304) (lf 7969786155846221561878) (lf 81000833945388945089052676)) (node (lf 96768634470564) (lf 6715389547731715719196) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510062301381) (lf 8265060181606887161914) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194667) (lf 1130514568956166192) (lf 7584194667) (lf 7584194667))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7969849213937586257956) (lf 7748434236364146507923)) (node (lf 4094074901) (lf 9150666010240467468316) (lf 4094074901) (lf 4094074901)) (node (lf 46734814781461) (lf 9150548943038434689100) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8781316786604770230280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279038238836817932) (lf 1080981567373705302) (lf 7969849220534656024624) (lf 1279038238836817932)) (node (lf 4362575931) (lf 1035922479409578028) (lf 4362575931) (lf 4362575931)) (node (lf 6510288921) (lf 137998105485324) (lf 6510288921) (lf 6510288921)) (node (lf 3293463) (lf 7674728314962298044424) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 8781397857995132813332) (lf 1409392645)) (node (lf 3288653861) (lf 1080963973643681816) (lf 3288653861) (lf 3288653861)) (node (lf 7047159879) (lf 7527136373262611120182) (lf 7047159879) (lf 7047159879)) (node (lf 57731273252903) (lf 1130500273828397082) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 126452897726488) (lf 7674755344256643710998) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 810733700873879580) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8855446063959214129210) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235950) (lf 1130517868833275972) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283269) (lf 1035927979182309430) (lf 7010555472807673069606) (lf 117110136283269)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217428) (lf 963886874530332756) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872496543863466164312) (lf 6125057697579801018376) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 7969876249829001691198) (lf 2080595991)) (node (lf 4228341791) (lf 9150404814656219037748) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154224275482) (lf 747672312786239496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8191291192222633558024) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3482023) (lf 7969903248337021779988) (lf 319495)) (node (lf 401417) (lf 1116998268757737496) (lf 401417) (lf 401417)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1130512369127571492) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 8191120065332397817882) (lf 1187857)) (node (lf 7583834161) (lf 8264979100320919928860) (lf 7583834161) (lf 7583834161)) (node (lf 5436465229) (lf 8265096213702441074752) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 999913474338046032) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819742003734659206) (lf 102263910383674) (lf 7305793449980110340134) (lf 819742003734659206)) (node (lf 8120705079) (lf 864785692495446060) (lf 8120705079) (lf 8120705079)) (node (lf 119311441748119) (lf 9150621005030519259220) (lf 119311441748119) (lf 119311441748119)) (node (lf 7449862207) (lf 7453232278088559411208) (lf 7449862207) (lf 7449862207))) (node (node (lf 15100797085) (lf 774704900767711256) (lf 8781587035567761784900) (lf 15100797085)) (node (lf 12953575601) (lf 864790091615698996) (lf 12953575601) (lf 12953575601)) (node (lf 105784551419033653416149022) (lf 1130485979237498892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 7305577262904345001996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3375485) (lf 8560027923010472411158) (lf 1138699)) (node (lf 783720904639398026) (lf 1035945568885194776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1116992771199811638) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1130531060959739942) (lf 16175145191) (lf 16175145191))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 7674593222366639472676) (lf 14027202705)) (node (lf 3959857203) (lf 963856088204754972) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 8855446067257749012544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 7010393326728413020168) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 1035940073810214988) (lf 8560226090190170095654) (lf 50031738740763)) (node (lf 34638710399003) (lf 954857686116761644) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401685) (lf 126450951569498) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 6644129827) (lf 837764092583575576) (lf 8560262142076933308496) (lf 6644129827)) (node (lf 8338874188302428700867) (lf 8855392017465150701620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769360) (lf 1130525561656688652) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342667) (lf 7453223273088327909388) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 7305586274501646270484) (lf 1204363)) (node (lf 1368103) (lf 98963160465432) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 1080962874132480052) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638225093) (lf 1130507970141470742) (lf 15638225093) (lf 15638225093))) (node (node (lf 112710479126669) (lf 100064886702104) (lf 7969849206241004863510) (lf 112710479126669)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 8265096210403906191418) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584194605) (lf 1130531061630828592) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 864791193073483830) (lf 7969903257133114802212) (lf 46731190542357)) (node (lf 12148162724) (lf 7527082324569524437036) (lf 12148162724) (lf 12148162724)) (node (lf 12544308434414017740820) (lf 1080976068271882316) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 7010438362724686807048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279055281468375052) (lf 126450683035659) (lf 7969876242132420296752) (lf 1279055281468375052)) (node (lf 4362575925) (lf 1116987273641803820) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 138000521404464) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 7453340371076686266388) (lf 10000343173)) (node (lf 401447) (lf 102260621656088) (lf 401447) (lf 401447)) (node (lf 7047094341) (lf 8265006136212335362102) (lf 7047094341) (lf 7047094341)) (node (lf 108203214782563847118798886) (lf 1130514567479771162) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 9329000472) (lf 8191327228716233981974) (lf 1433745)) (node (lf 12819226795) (lf 8855247889082935050268) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1080966172667363386) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130514570432561222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087049461892) (lf 1080963975456096310) (lf 7674638259462424887334) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 8855256905078282829868) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 9150548947436481200212) (lf 1761367) (lf 1761367)) (node (lf 16712122584) (lf 7305649318299359805448) (lf 16712122584) (lf 16712122584))) (node (node (lf 6375596055) (lf 126453166194790) (lf 7674755366246876266558) (lf 6375596055)) (node (lf 106115691405471) (lf 837768492777685044) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 8560262102494514708488) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3424627) (lf 8560262109091584475156) (lf 1368199)) (node (lf 1400875) (lf 1035940071326973976) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8486457137089800208438) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 1071946879120293924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 8191237158922709663770) (lf 3288473609)) (node (lf 132504104607919) (lf 9150422815860589019164) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192781) (lf 9150539929242110165056) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 1071971068376105040) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13745439023113) (lf 963875882433953856) (lf 8191237165519779430438) (lf 13745439023113)) (node (lf 532533) (lf 8855301941074556616748) (lf 532533) (lf 532533)) (node (lf 135804250415255) (lf 1035945568885227606) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014103650366) (lf 8560036922513145774088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15101075613) (lf 864776894657298456) (lf 8781560015069509140550) (lf 15101075613)) (node (lf 5033746499) (lf 7896125296833490157620) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 1130494775330652172) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3473789) (lf 7231871356900223533078) (lf 614411)) (node (lf 1417261) (lf 123151745499160) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1035927976967716918) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549880550) (lf 1130507971483648042) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812127763) (lf 864790093830291508) (lf 8781397866791225835556) (lf 1812127763)) (node (lf 12282405043) (lf 85769021243420) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653840) (lf 9150620994035402981440) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957988797898440714) (lf 963886877818667092) (lf 8560289140584953397286) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 8265105209906579554348) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 136347495776346) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8191147077034557440008) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 963864884028997656) (lf 8781695128555888640080) (lf 15235063971)) (node (lf 5704818693) (lf 8486466143189543338036) (lf 5704818693) (lf 5704818693)) (node (lf 15101321433) (lf 1130488178797658132) (lf 15101321433) (lf 15101321433)) (node (lf 3490125) (lf 7453232280287582666764) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p41305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0c74793151d460a146fd80810502398402380ab015e05fc3f98ed30b623bac91c8ee1261e156c77384310aca3b22987c1c70e8a179c2ee80d303be0f2a0bfcea3050a37ec0bf8ed30fe74a04249848f1d923af42148ee08ed321d43c0417f9d460a146fd81ab1c2603f423b807d261e3b8425593170fe61da43d0817f04c22a0298bc07d0e8a119c1308a3ea61f11dc91c84991dd63af497881bb261d4c4e98a807326064c4c7475315838e1d1415c83d707954c4e7518281050a037c7308dfb1ba6011c9235311838e1d14193832f079e0b0c73d530f87ba05ec23187a1109a1fca986d3011ba54c2e3a2930981060622976c7010dea017402f834525d94c1e0e692d2a60b04140ab478d90ea1e32981c74525ef021497b5301807a01ba97fc48f08e14bf691c8ee0a4cf021c93352fb85860d1297cc889108721ec42152f58e8a4bd297bc2bf04f14b7604192f480e701cc97692dca5eb04340c652f3808a02aa978c4b9096a4bbe76492811da54bb63a280c901960f3a975ce7b047e3a8a96ec07325ce4ba496e8dd2a5d34b7c03852e78e8a4b9605e92e1817e0f3a96ec251048a398473d8b9b80be215616183c983f208b2039c3c91ba6016c03943c987921bd439e83c90cf209141288e7b1cc21dc602f82c303f208ba3b7c6cb0d8f1dc442a43c98d8e0f245cf83ab25c2374c97286771736183c38c92dd10761dbc445875aa5bb198c31e92dd0c7d4b9612b8ea325c70ae407982eca5c323cc03943c98cc60f242b983ab242101ce03992df8dfa0104021862ca5bb10d41208ee10dae3a8a908c7130eb61dd690887368d8f1dd436352cf8b9e17b23bac6751dd91b1e37e86290c4e013c77686c7246e09746e946c79dda3b8436c844d1742374c363924b1d450f2637e8ee7079218a43138eed009e11242278ee1246e374a1e4d2cf07921dd45cf525d802a00a410e47758cc64b3c7738775174219dc5cd87190c1e4974445876f107618f421c84310856374c7708ebd25b7010c91b525d87561d6a3bad2cf171a198c1d586ff0dea1a5c92e86c9109e1dd442088850ebe1d6c2e585d30dce2e0c346856b0b62073c0a992d31c9149764798ee709aa10c421e844b09b613847648ebd1ba62dbc5ca92810086497496cc0e500e14b56442888b0eea1dbc427883b0d9608fc31f52cfa59e073c96a8ee725af0dc42c189fea5ab3b9c37f86f502a64b5c764856725aa3b4c04384c908ea0f9c2158ebca5ab3b9c96a8371140e11742c7842b13f627f42038ebca5af4b4c7248ee7250215947698eeb0b624b562cc8a00a5a71d14968c08303194b3e9678ee70dfe1bd419c82c31c5a1cd477692d125a615b476485dd0a8e3bac5bf85cf16f94b4e02f864f25a600a411752d38dfe1bd42108423099a15aa968cee70e6a3bb471681670dfe1bd4968856d1d92151c4ff52d180be1bf4327923b045e07e4316523b87ca1d3491d8421099a182a967c7010dea0d121e4c6f50e7d0f1e1e480cf078d4b363a282c70d7e4b2e06883caa5231654270867125214b262e18534a58f167439f42058406081438447738ee621c2962c7150cd61cda961c17503314b06389875ca57f1c7c209854ca5670bfc19045f38e9617cc9598878a57b1ca439f52bb83fe00aa95cc71d0eb94ade1808320a56b17b440292b390f620aa42fc85f0de51e9e3d3880790da201a958c06b0b0a3c9a957c67b255b1c9439e52ab9006205e4438816a553205c4438866a54f19ec39d52a581e60ba2951c6f3103621b442f52a18a9a4a7e401880f910e203a3e5c86d0f954a7617382df01a94a6e3918581028e153a94cc2bf04e94a5e15e8276a52b170c203849ea5271d643648885110e213a948c737251f17b427fc86b10da20b227ac4f5018213fa946c70d0aee140c28c528b8022009c207528983fa07ec1c95287871e0e4c04281fb057e09da941c5bd25054a162df928383ce07940e383d888db0fb42365281810e131c1f68474a4ff041409c527da4fa3ed42198fa2a4fb49e47dc84371f410e4e3a28392a4f7030406881e4a4f311242188fa6a4ef0184210872b083d49d6076806ea4e721343ca527186020c7a937c1c90bc549b606380cd005507fe0fe81ff0e1115a6395856900c2131c210526b80c2131c20f5269810e3734933c4c908e9499639385dca4c703b4930c1c503c5497e0858512a4bb16fc251525b8dee1c0c2b552598e4a1d0292bc4ab09cd495607681c503c9494e0769246a4a348e4920524f820a04ea0f6c5bf094d079e0f680bd03cd493630084c309f9492e02d924981de01c2923c05b00e1491615d86bc88db021c263846c8adf15bc37c8568a487181c3a752419b8e16c46e6523f839207942fd874ea47b15ac2b4872b247548d604383e7246948ee26085e180c20f9421045dd8bc203442ee52398392180426185e2a46f016c078806ea46b122c25f846ca467130420f52318a1e1444383831f245f086c109802aa45b1bfc915c5c70e9d48a622e86990b6a489e3a58817244b221c43b5223858209e2910c20104e9487e34c845d0d214876350921b851648663a587c510ae21fa90bc6ff242b16fc3a7521388ba16ea908c867241f221c4424115822a061a66eccdd07422de2906c50b0a1a00aa905c69f05aa1b3a904c5cd0a0e16d239bc70b0e6d481e26d84e11a51) (q (ReplayFast.packedGroup 6 0x221c44292c0a63f38d43448e3e96ff0b2c5bf876325da08fc12582571c9637546dc4b7f96fe08fc12582571c964e9c6dc5241847e38c272dd2411b652dfe3a282c7038e0f3c976930307560ce45bf86b70d7e08bc36084a9098a134401281f9260e4cd499c8745079e0ce416583cb07a24c9c98f8055049639346ee8e5b0542037416c4b7f8ca6192c99382cb27664ec499886ff0dea15c439e86a3276a13145bf8b8d0ba62e0a5bfd3b104b21d347638edd2422152c2b985eb0c162dfa9dac0ed0d760354370800f246d4ece91c84d10dc21aea9d8c2591dd14ebe26280d4a71f12e425a938ea75b093472553ab81ca4d9a9d4c107260d4bce05e80c325e54e5605b87690f6d1ed643987b4a6ff4e549bf8de0a74f010492952d9807a4b629d2ce8525023a0a9d1c471091e11dc0178096a74307cc31d8224a73f21943d7539d9c3638146dd939b82be05229ccc0df01b636b29cbc237048236d29cac289050a39329c9cdc7250237129c8c4b709764e3e73692811cd54e3602a80b7267e05429c5c53f0a96179c73a538981c602da3e7c8870f9d4e1e06f80db26664bfc6d6538581a20f3a9c1c32f18fd123e043928108e237bc2478ec0a70315146b0537f850237729bec7450e021bd40e38345079d4dee736863b1d7d4de643a8778a44b4d8492a485b8de61d2c912885aa6ef1d749bac74b244a22129b9cec126d63b629b8cdef26d637da43ec87d0e954dbe02380aa8f5b1eb49b6c8750f6d4dae266931ca6d31dfc4398776a6cf020401e80aaa6cb1d143538cbaa6c71d146bc8cbd02ea2c3a9b0c05d26bf01bc9aec74d007a00fc0d952ff897e4bfa9adc4b709763afa9acc5e30acd4d5e02b80591cd54d5626485e6a6a707bc13e52ff81024bfa9a8c16302914d0e1ef854b08294ca6012827ca63b15942f3530d896e12ec97ace9725023a523e4c68907be16c4234476d81064bd23b2d2811d891d8e986931726060b0c02f80730e8a1d8c73e8de1054e01e406d81c707960f3c19383391c361f249a18765263a4ca23b2c05504ae02dc6dd878301da1d943b6934d8f2605229a1c4b1097a3a1c91c8e8a8f9303e407f93071c691db60b0806d007e38123b1c76300e64c3498b93030586017c3a281c707960f3c19383390f92375c3b682811bba375412b8dac9bab03b4700476d80aa0f44156807d1baa1db46f980f504ae36b41258ddd26830104923476d81c612c43b642d985b202da6eac1b7037e37646fb930b034248e46ea86dd1be605843628a088f931f24993c05f2676092c0768e171c03010403847c9850a0f4403e805f00aa4c9c0db82570496380407a80ed0f9212c46e44e0181b60a141e882ad00fa380406a800f010e23bc344806d1b8d380607f81b700aa12a405b87830eca1e4c0a481611c024d0c26087c89c0301b401f80411c014c9e02f931d04ae4c9c6d98e2f01da01049a0531d8e024b4c98581a1002200940ed832100da0874989931c8ec701cc98693170586017c3a28de5038e0f2c1e7832706721d8c70e8055055a01f491c8e9901ba12c49a68e37265603fc05b87830eca1e4c0a881490a7e059c2ee85ff1d354d36380934c8ec73874156807d0e023a7425e87631c6e4d36969930b0342004401281db064201b410e8dbf04a239423b1c1bf00aa03fc9a687930ec61d940c887831c0e02dc06b80d91b7e4d3e01f806ca69b06fc02a814902c2058c7038dbf269700fc92947638f221e4c3b187650f3a1e0c0bd80b70b62035c06e8e971d32021c25f80d4a61b071c9865273a4e602da9a4c8650f2533f668086ab19f94d1602f8070a67f1e4c4328782a4e71e149398148a663095c12c8dd0a61b0b0c073931f03f2011c040930d00be01cc3a283cb079e03541e88327067212a40d1933104fe4cd4117933f26824d1473e8e1d055a015407f80711b7e058c0a487930eca1e0c03480b6a68f01c46df53458952017c37e86f5268a195c26080712676015412b87c8a68b017c32780712676095c9a1c05509521bfc37a8dc51b761f2425f84c324a2371c2b88dcd0d12152c6b047c9854e4ccc6e4876d816e1b1416cc78705b21db43e453419c6e095c0388db2a67f4cac038933b036e4cf612b8db2a677095c6d85339a66e39140df8e14a66f06dc0dd8e2aa66b01ec03e8e34a667038c06f8dc8a66307e4023870126460c8410e532f8806189a996c6ab16514cae71b81b71c394ca671a81b71c354c8e04081ab25e54c7e991803d263d4c9e1258e36a64b21343d0532380be039c036931fa626394498ec2571b694c4e12582511b7d395672a8db5085e395a986c745040209f2039c0732632017c730931d262609449865319a63201ce98e8073052a3a8c98f82571ba54c860db81488347068c985531fa63a011c02d931300e14c76039931ba62a4c5a98cce7b0472398298bc74505320a7404282bf02fd4c4e0398745017202f405f83cb05c2039c14c9311853a05fe0fd827c80e74c0c7478073262a3a8c1428dfb01ce4c0c74793151d4601cc1428dfb01020a04730804725da02ac0d58e1303463924988818f02fd4c46023816900de374a0bfc07326063a3c98a8ea3050a37ec04082811cc2011c05581ab1c2602bc150807d01fa4c4c0bf8e2d00aa06dc98881490f261d943c180b70fe64bc4769930f9dd612ac97e417f80e6) (ReplayFast.packedGroup 6 0x240c0846104d951fe12b947f290310ec74f547f84ae4e3ca198ea3039251f63ab8e9ca8f7096c763546381a2030c767928108ea3b141f39462a8f34a04767534d90ca4d329add35b1d9212cc76954779d5e074470f5475a5fe3aa2a39c25b1da151c612d8eb0a8df50fc1528e7ea71f07149c7546d9d3e192474a546b9c6e505c7235469896a12e47549467a5023a9aa32d46505620acc73354659cf60abc75947658eca3b3aa31c42f1d7551860fd823b1cb905fe11d817ea8bf16c474b545d9c62090471b545ba80a08ec717545984763772a29c689195a09a4233846906f20e043a89452a8af1a24656545581be038470e86d51c4d4e3e9c782451c31514e35083e107c6216aa0bc0d1019e505aa17d42f016d51463448e7ea71f09149c7544f90f6513642e86f2a89707cc1bf827f04cd512636b82eea88b0724722538f828a070c06880cf01861c0437a87450dfe38c49be81c90692399c73a938f286216c4736928108ea39ac2b880290a9609f4731837f28870ec46145431876250c29c7c1c91cea4e3c067814526fa399c38086f50692070c718807b036a034406180530e8a510c73d86bb0d825114731827d04f200a413f84751cda16c4a2382e31cca037c15282d8a88f1d1461e83b3191151160e18e31019e05149be8e6706fe1c0437a83490e8a0cb40b18a24a887072473a80cf028a4df43ab8e66a78f033c061874503de07cc9e34e4b84a2392aa20ce8f280a3982a1fc2ab05423a42a1ec0d1019e12cc25b8ec51dd6194e32986bea8771a2476741a7805e00c46ef81a71c0550e61598e8ea86f0cb47544e5581a2030c0318e59250211d41f38e54a86b0f44177543381a2033c32586bea5e312f497854318e8a0ebc615542f8f0a50b642687daa8571b5c17654299d220cc470e542781fe06dc03e837f066205e49fe9425a6921e7aa11d3c5191d1da600580b70ed21d823c3c78704ce508641387bca83f1b4c35b417f8e8a394473e808502fd507615d86bea837506c724540583f65012a0dc37f1d1d50560dc807b28291fa63ef87e8a83302043a2829104f1505e36986baa82b0ee40bc87dd104e1e8aa09d369016d5046023829303f60872a07c781016d503615d86d8a81739f41bf8e90a813021499e540781d20ba2a02c745010a0a3c13d5403809650060fc821ca7ff02f417453fd81fe05229fdc5070b9a16da9fcc05f07914fd603e8266a777062445d93f527754fde3a2839f072e2f129fac76d0e021bd40e181a326360d0a9f8c6b10dfa1bd49f853bba776094445d876d03121c0437a8343262a095c72853bb9176020c0c487010e8a4fd49fb93bb04394fde3b687010dea00940fc9307069105ae0b581651bf94fd604187450022070c0c653f18cae130436c53e3856a09f299ec74527c537fe42687ba917b19e439e48bb917a38dc99e88bb269637fa721c2571c6d22f645d8dff117a016c01f9248917b36cc98a81890e021bd41a181890e021bd49f888bb1bfe041402e8e3900a61d147218a43117a22fc1da83b727ea094412e80f3038a38bc723815901aa012c0fc853f095249b420b822f07b638f4318864b082a39243f3875710ca39143c19239016e038472053f5a7e60622721c1890e021bd41a088bb1bfe041402e8e3904a209740b781c51c5e391c721815903f2156c1178e450c961d5c72453f38e021bd41a053f1856e0d029f7c7bd104e1df29f6c0e9052a0ba29f5c64f08494fa638993e78b9e4a429b7c08101d20a549b753e5a62a38da9f1c201057a09f29f0d3e1023a048457853e194da048c4f648bb82324f7c37a93e106ca0d9c18c88bb152238bc39e93a71b66091412b8e311c6e0adc0fc8679045d4f864888a1f02d236cc0768074a7bf1c0419053dd8f7a002c3b5c8270ed54ef671587571c594ee615b822c92731d2c434887b10f1215672084351c79062649c93b910aa06249de93dd1bfe1db40b18dfca7bb21540c493bd02d224e649c885503124ee46d98daf0eda36c40b093bc9273062442a80ed12724ba29dcc74527ba020c9dc4939876624e29eec18910aa255470a93bd02c64d2c6d953bd876628d29d4c0bd01924d3a4aac05d27b906263a289552752062470a93bd27bb04149ebc1c502ad4f5636a86ba83131d144ab93d5038606229eac1a1277b1d1438093bd06422f129dec745069a30c29d4c74518620cb442a47738ee6202a1e4c2b70791490627f85f090ab4ef49ea89390e024f5c5d9831f0642012c9d48855248238c471b8245249636ca9ebd3d527ad4ef69ea8e39277a4f5e1b28a34a7ab4f5c380874527ba38e404181c327aa06340838320a7bb1d1498a81c7079e0b0c9ec93dba48238da9ecc1c7262a1c049d4930703460c840128011262e08729ebc701063e4f561ac834d143d4f4e444881990f620629e8d3490f7121ae436886aa79f38e43b68e1ea79b2054419888e900b21ec40253c784fa39fa9e2c3d10e8a4f1c9e253c98e8a4f229e5c6c5197d4f2664793c787660ebc62153c5876230c29e1c71b0ba21d729e0cea9096e3aca9dfc0830e8a09ec13c8025019e4b4a9dec76d01061c0437a874506862ecc9ddc3212773070c083818ca76f00f407292468edb072c3b641a781061d1408381a703154ed617c83b307094c8e073932290ef21dc3a55327858e131436886ba910b))) (q (ReplayFast.packedGroup 6 0x33c068938f0f92037c07087db286607240e39409297550ce35d86531d2a1b547604d618f92036407080d10fb6123c0e481c701be4e3c06792f31ac25244a5287db0392033c068938f0f92037c06c80e11ac25244a048e55038e4bcc1bf81c528fe1d142d8868928663b8c0b28a42a8671f2407081c91db203646fb80df1d3a034405e860909ee13f424c86d71d76111c7744d618d76194ca198ec08fb707240e381c50f92038406c938f28121bd43a286ff082215c4a2a87db297635841bf8cad194e52f434494b7291552f6775854b1c59358637f86f5082215c47578e1f1d663aac6f4854b25fe37ac6b047dba8aa07240e387c901c2036406f9475296e522c2d887db1d3952dea5987571bee4bfc76c54b39bf64bfc770548ba94a3b4a3edd38f28121f2406c80e10392517c0e3947506fe0714a3f80ff28aa02d40e19335019e0f7c2d88eeb1bee1a243ed8e5d26de07549f654759d5e3aac6f485b128e951fea4b8dd725fe389aa2fce8b1bc23a1c2d892ff1d09515637f81c90dea07142088571038e1f2407080df271e502406880cf0e8a1aeca2a93bd28be522c36a940b28fe3a72a45c7451d563b641bf947f8a96329aa2fc7c901be034406786bb03920364a4594338daa379474e92ff28bd4f7621d8edca77b39f436a8e868fb7014c01981f127ba09b23e4d38f0386034406787c90fb638f4940865329391f6e3e4947f03864e3ca049335036a03440678053286607140e381c9287a4ef405b878110ea1e743db87f1296e194ca5e817b29661f6aa5ed4b7250252eca5a94af01fe06041ce837f070236847578ea90d1211a4233800907c20f8c3a8949f04d152d671694b51d6552eea588e7ea9731d5c74754b79c423a0c75394b581fe0dfc0c054b382f605f407f837f1c3d52be70f8e23295b520c234543b8eae50ea3c4c789016d50ce3e4947f03864e3ca049335036a03440678053038a071c0e492f3287a39549de837f016e1e0443a879d0f6e1fc4a19948d25025244a4b94ad01fe05e2a56d4a1294b1d5c76754a186fe1a242d885b3290609ac13684651b521d4c1d494a0a92f38ac2d88e22a9233bac2d892eea91b3b243ab8ec4a8674e3c06780d10f9251fc35d94330ca61b54763844d1d8151de71684b71c45518ea048e830ca650d2a1ed43d05560ab475386531d6550f6a048e7f1d06194ca1c5435a74a12dc7474e17a872385a9dec0d1019e4ef49788ec5287a51e29dec6bb0ca61b5476284af1d814bce7538eaf250216c47544e55a74a16c474547c98f9252b26f5c6891d511f6e07f8e1a8f931f243ed948d08224e3ca0486f50dfe071c0e494871cfe3acc6f58e1f0ae2152c75486890b62358270bce7f055a3aca3e4c7db292252340e1938f28124cd40da8053028a073ca3b8e7f1d660ab405b878110ea1fc46f587c91d5137ae3ed80d1018611d421783e71d491f6ea48948d28fe070c9c79409266a06d40648053075650e405b878110ea1e743db94ad038a07246f587db1caa05e4a58800501fa03fc1338dfd04fe52bc9918e17050e375a72ad38f2812070ca0d837f292d37ae99a8deb030203fc9de4deba8360dfca4a47db831e070c9c79409266a52440da8053291a50e405b94ad039207143ed878110ea1edc3ce947f02ea52c46f592f328c650d4a51827f1ca9528e06880bd01861d3405580b1002a012423a849ea8c74dbca1ad4a30eae37ea979c0890322528c3ab8e129bd703240da938f0386502499a947f29225234a1c8053016e52b40e281c9296210bc3ed878110ea1edc1d580d101861d34a5794b328c6529472a827f25e637aca1a84a29cab070c9c79409266a099c13581f11cc21a2472a54b38192033c9c7947f075650240e294af017a022414d94b303b20ba2a59c411038a072421786ff0dea15c43ed8439086a3b5475b85310b4952c6a4a8e8ea95f1c0437a8343079152b6a4681c301a2030ca4e8475295710bc1f38e3aa95311dc23854a782be052aa52c0d1017a030c23880ad1be216c46fb5463809a01142178deaa86b0f9c23a47dba71e5024a4687db292e3a3a3edd48d28c652740e1938f28124cd4a4881b500a650e405b878110ea1edc1bf87db04ce09fca5247dba91a518ca4e837f03864e3ca049335292206d40299439016e1e1442687db082251fc05e80cf019207bca0494390dfa1bd4117822d0cae0c9c36b943507715296a469463293a0dfc0e1938f28124cd4a4881b500a650e405b8785109a1f6c208947f017a033c06486fd0dea0bb4a5286d70cad529611982e9064e0f441dc54a39c5638446fb80ff032205e2a50c1f703ea527e350885aa93b4e3ca0481c329374eeca4cd31f1c9111a63448468a92f0724a4ac7571d1550e61559438a8c70344061845708e2122ca315493885e3a02a31d48d28c610bc3ab8ebca8c70724a315491a91a12ec25c81c91dd5523e1f38626a91b51fc06880cf0d761b54a45d38f2866097421a8edca91311d474254878392071c757547f84ae51fc0e38e90a8ff4e3c12b80d1019e51fc9868ea30ca63a5425c81c91d3951fe9c7940904ae39f415581c31c6e0dfc6cf9335036a034406780530e8a02dc3c088750f3a1edc3f8947f1d2a4a0474b94830ca63a8c3448cad04da09ac23287530b6600140fb81f50d4205e4a42c3a910b5520e155837f000e) (q (ReplayFast.packedGroup 6 0x2dc3c1886529d251cc3d7843529ce48d4a6654e98f924bc403d81bb09ce532475982ad00a602dc3c188650f5e4e3c940806726c653a4a75d281086a5392a74d4e71d814d8e0439362a9cf0ab403380530e8a39c475581f30c760f3c1938224a9cb4c5475354c98f924e3c3ab94c8a99712fca6554df87ce03a425354c9a9ba517e9408ec9010e019c21a8ee126c712fc07b87f3a99211d2273c7c90fe6139ca0494d71cfd139e3f9949309ce0afc15a8e619cce392e1208e9089cf524c3e487f31d664e3c043874528be09f40fd84e70562392a273c0870e8a09f4014847308ee11d425f81fb04f209fc37a92810dfa198497881bb00f6014c05b877f10e61ddc40094591cc2506405486dd0b9e52e49b184e71ce218ec76054b98d4e1aa49b2817516193ace0398eb2a927091473147f3a71e021c3f980d308ea0f9ca5c940929263952a5cc7f329720ad4a6f54e381be0384a70d4cf25fe3a62a6fc7c90eae537673d94db84823a8aa5cc7c929711fce9c787c928be1fcca0494b8a8bf021c033874501ae037c06c80e128be09f400d80d5097e3a64a0c8df28fe71f241d59465271e4bc40dd807b00a602dc3bf88730eee1d5c3f95459805e0262730d4591bbd1fce043807b0e8a3a3c13c827d04fe00a40fd84731cc211dc3f98033013237eaa6cc0f501a94e3e2d887c9271e535475494d7a62a1d8aa6ac7571da5534e1958e6ca96b021c2658475003a5276a5a86ba8f931f24a69949d098a1f2435d86d50da23a7412d8ee8a93b1f24a4e94d385760b14a6a549d8f923b64a4e94d2a9ab3a741208e74a9a71afc3e484351d8a194c3248e7504923ba2a4ec7c91db2133c21a8ec48f9352743e482c50576034c06285b129824a04238848b29a35334a3954cf81be03646f254cd885e39a41208e92a98f39f4a62c2411cc5530616282bb0fb50a0e141885aa93b1f2416282bb0b621f6c940949d297f39c4a5bc2411d31527621a94739cd637ae1208e948fb7522474b47c98b62019ca3980670e9a1f6c35d86bf0f92021c2388deb08e91f263ed86bf0d761f242d88ea9262a1b8474b864b2913090473647db8f921f6c2d881bb00f6019c3a284a9099e132c75f8ea9296e3b2c1e7949701c20c9c07f854b271a0a8498a8e968fb716c43ed86bb291251fc74384352749522603387451d523a141e58085267a09e473682e304823a5a3edc745018e132c3ed8e848f9316c403387c928e7131435d94cb28d3131435d86d50da251caa30c745010a09f400d949c8f93019c3a687c9010e132c23884750d761afc6f5c01d07ce522406a47c99bd60aac3e485b1037601ec02994971d96038425780b70f0621943d794610d7e18c421a8ebf0ca639b419881f304491f262d887c900ce1d1402e9469098a1aec36a949d296a3a1474b80f501aa02046f88299050a237aa5ac087296a11c2a4ec745010a09e413e80d503f65272a34c05d00ce1d34a5f9468a913531425354698b623b2ca3486bf086a3afc3298649298151a62d894619d96133c21a8ebe9bd716c4a30947f1bd64e92a30c7451d0a02143edd33d0fb51f263e494611d5e4c5412b8e9c8f9305d40bb807b00a61f24a4484d5298e0a7c15d82c7058251d473f94691d220364017828528260252a63d489098a019c35d94c72997021c238847509e2532600e80d4a98f522426286bb0da21b542d89473a8e63a5aa44c7c90e9a522404384cb08e211d41f384a70112531c1639475086a4bcaa63d489010e132c238874d08ea0f9c253801d00ce1aec35f80d5298b03a433b86e0a9870a045bf54898f9216c4754931504ae3a5a3e4c5b10e8a0dfc3e4801b002e007406580cd04fa5222a30c74506fe3a2c042933d058209f4a308e74a9833b441248e6ca97f021c265847108ea03541f380e7094d52ee26286fd0dea1d141639327079e1afc19c865ca96f019c3a28ea9058e0f3c19c938ea96b13c406a54a581ce03529c7c2451cd91f262d8874506fe4e3c72a8085267a0b0413e81fb28fe1f22a4ec0eb053951fe3a29455810a0b0413e8029099611d23e4c7c91cd94e3e1bf85b102ea05dc03d806700a6104425c938f09aa03d426293811d0a517c043847101b200bc06a8477012e0a7ca09538f8b62019c3a68d61010e132c238847507ce129c073843501aa0b047435381898a1bf437a8085267a0b0435d86bf0da219726f5c5b10e9a1d146b08087099611c423a802907ce129c044843528be0b0413e4d618e8a3a14042933d05821f6e13e8e6d03f61f2611d8e5880cf033c06881c30f92037c06c80e100ce38dc6ec8e4125fe4f54a4e40678f92038406c80df271e03440678745038e07243ed848f1ac250cca2a80671d5e3b3c775837f28ad019ea2a8d610f92036407080d10fb6123c0e38745270232b403387571bd5019e6b087452702033c068938f0f92037c07087db286607147168ee100ce329c2a285d11dce18246544067836a070c9c79409266a35840e281c728aa033c06887c901be03843ed9433296a1e7c43287931c5a03fc029853f00ce052a9c0d455019e03449c787c901be03843ed94331ac2036424781c9038e071437a86ff06fe387c7598ea90d1251fc2b593811d5951fe0e380d1271e1f2406f80e128aa0dfc06c8de91d565024a0580bd0c1213dc27e84990dae3a942238eb0a8ab) (ReplayFast.packedGroup 6 0x53c435a86c124ae53cc2fe86d109de1cec64c8c9d0cd6090474f54f3a6e6389aa78c24129df0924a3654e9857653a2a76cec926d638b23e4c1b900f61f22a74cee500a602dc3bf887310020eac03387010dea1d14a7494eb1d9201849b58ea5069238b4198891ca9d71aec36a86d304923b72a74c0671dca178c2f485e724ae1b0422586bb1dce15647644ee5899a134476442c988b60aac03d81b900a602dc3c088750fe21edc3ce84e700ce0b240fb8ee50bc6537621c84351d9a17f47654ee588b60aac03d81b900a602dc3c088750f3a1edc3f882c903ee139c26194ea83ef0dfc15581b900f61d142d994830d121194136895704d611dc350800503e207dc0fa827f0ea605e40c783a90126216c6cb8d9b008e02ca164c4e729ba0b247728ed309a20b1435d946928bf1afc32586e09dcb139c03394e901a60b142f18439086a517a164d4dd0fb6116c155807b0372014c05b878310ca1f9c3c088750f6e1e7412f83ab09ce019ca4184351cd252dc2f385e3059214fc20a843b087218c435a94bf0bfa1b4477254dda9ba0adca748ed328d253ae21a8ecaa9d3116c155807b0372014c05b878310ca1f9c3c088750f6e1e742739483086a52daa6ec41109ce1bf437a94dd1da61344a73c2bb0d761afca71c6d30cb9537622d82ab00f606e402980b70f0621943f3878110ea1edc3ce84e700ce520c21a8e69296e178c15d8ee129af17f421c8ee6a96f019c0298e690bce178c29f8415087218c435f945f9dc217f47734e6989861344770445b8372139c03d874508b6021c94084c908ea00a47349435267a51fc13e82b528e612eca6e543588ae4e9425692391d0d39a603384c90bce14fc043847507ce0f6c01492810756014c3a29435267a51fc13e9465056a02dc3c188650fce5374a398053082a10bc31d8e68a86b132422b945f2749116e27380671ac2535c22d84bb26b612dca1a8061010a4cf49c882411d2e0ad4752445ba9ae0acc0dc84e700f6019c02980b70f0621943c9845b28123774741936b099a386c2f380ff0a7e15640a581651d113776a048ddd28bf019c2f18439086a517a6eed409098610d4743445ba9ae0acc0dc84e729a2116c6ee84e703720acc03d8053016e1e0c4328793296e39ce03380531cd64dac2668e190bce03fc29f85590296059473954b78566014c05b878310ca1e4c1d58067296e034c2f3853f1bd64dac2ac824129c3014ca148e9b1c3a05940a754b7810a019c3a2827904fa006c0fd829d1bd61334a524ddd856606e43ed807b00ce377473294b701a6178c21c843529b739cc2fe8e70a96f02143a2827d03f64eb26eec3df00a602dc3c188650fce019c31d8435082a14fc2f384c3296d116e042807b00a602dc27380670e8a0ad4a02938f04f209f413f801b03de3774752845b1d7d3a962668e5781e6035222dc78110ea1d843bf88730eee01ec0298e571bde00cc22d4ddd80f6014c05b878110ea1d843bf88730eee3774019823b1cda377c1ef8ea49bbb1e0443a87610efe21cc3bb807b00a639646ee83df005e3a967528094a9a30acc03d81b900a602dc3c188650fce019c7428e6329b63a0c9b584cd29a2386aa6dc06700a60f7c31d8415086a14fc74384c30bcd535e2738d611d1e021499e8e7b1d1a536aa68c5e701fe0cc429f938ca883130c2fe85e29d1b3a3c042933d1cf608eca204d6189a23584a0482c50ca61afc741864b08763a326b0c06709a24ef4a508d61299a5184a6354cda9523afc74184ab27023b02a54c411096612b474293811d95528615282af1cc9358603393bd037201ec02980b70f0621943f38d6128e651d626885e70a7e06e403d936b28c2398c3e48e1aa8c30b0435d86bf0c9251843704d6180ce13442f3853f0bc6014c6b083df082a18c421c84350d7e0b04a2fce870bfa3a229dec4d10bce14fc0dc807b0dfa1bd416582bb0d761afc369865d00c24dac07980d5010a3a1473193bd1c360abc25587c981fe0cc49c644e789ce1f2475dd2811d8a10bc21a8ebb246a3b623e4c0690f91506631d8cbaa71f0ad4a0c47c98f92139c767938f1d5e0914a6b8e74a71f1f242738eeb096e01ec02981b9056602dc3c088750f3a1edc3f8938f28123a2c344837f294209b40028178a71f1f242738eeb096e01ec0dc8053056602dc3c088750f6e39d49c78e8b0d120dfc0f9826ca71f139c73a87c91dd612dc03d81b900a60acc05b938f04823a729c7c0850f0221d43b0877f10e61ddc273807b00a61d1415a941904f209f46fb827f03de00bc22dd459012a116c752c1730015139e3e4938f09ce3a94a2f94a901b20384a6b9474a953139c3e4938f1d4a517c75982ad010e4bc40dd807b00a602dc3bf88730eee53343b18e9125e610d475594a928e953363e484e7271e3a94a2f82b700ce4d8ca7594b3a62a3aaaa2fc1bb00f6517c15b94e328be0adca59545fa9c2517ca59c75725e20aac02980b70efe21cc3bb92811d923a8c21a808729663b84a54c285097e52a4a2c545f8eae517aa64c0c105dd3a963e4938f2992533404380d308ea0f9c9408ea505725342752d2f3085e3a92a66c08701a611d41f392812999538606c80e10eae52caa66c7571d9210bc75e54c9a71e5324a6680df01b20384a3a931529c1533627387c929923acc156938f25024bc40dd807b00a6)))) (q (q (ReplayFast.packedGroup 6 0x290e21a8ea68007001c01a8067000612a425684b10956398497740038372001c01a807b00ce014c00185e70a7e3984a3280b70f021e0c43a88650f3a1edc3f88793086a290c64c8e7300c24a049b587c9295e534407994f7810a0ad406a4a4380ce179c29f84351cd61f24710855b14854ef604384709cc31d140fb82bb00c24a0475293bd1bdf0dfc4a54003800e13342689465000610d4735400380f606e402980b70f0221d43f887b70efe21cc3bb84c9099a034c06380350e8a10d47728ebf1cc2119c2318689000637ba003c007048a399aa4fc4af09561d92003c007293e53daa7dc2b526c9527e15d86bb0da609142268e76a6cb1d14042827905ca0352004c0f303c9001e21a803500f6014c06380d309524d947578da11d4e06ec94084cf1d52519475980b70efe1e0443988750eee1e743db87f129f2000c003800907c20f8c0c0817b073a53ec73f83810d1209a42338751293d53ee3a2938f04f237a413f847d013153e623484631cfe11f49c78de8a6cb10d4029803526ca53de122945ea8971e0443a87b70f3a06e403d92ef1d1a520ca25545f9cea1d5c73d544b8f0221d43f8879d037212a406080c7006a01ec9778e8d08c60dfc23b847908fa05f475e8dfb031e01240565365837212a406980c700f61d1426584cf1d7e39ac15780b70efe1e0443988750eee1e743db87f11cc2118c00194831bdf3a0c9c782791bde09fc04c4e61855e0304063807b08ee11e423e8eb51bde4e3c0248e83289602ba6f5cde9271e39fa273c7010dea0a9e1a0815c806b139c01a82a701be0384a7693151bd50a9e273945f054e4d9473082c30ec61afc32593b2854f0a9c273848f26cb0a9c273803529653986273803529da0a9e9b2945f006a39844008eb3096253e43b18e91054e53daa7cce61056e4c5401a945f26ca39844008eb3096250f4a7b4e61a6ca139c033945f0bce14fc01a8e611d6612c4a7c9315056251cc9b594fb29fa06dc1208e18a9fb12c403d8053016e1e0c4328793048239caa7dc07b02e239949958e1d01fe0cbc9c654f9a8ca53de9b284e700ce517c2f3853f006a01ec02994f59d4e4dac2ac8e1f1d5a03fc0db816529d302dc99f814a9cc300d4a2f947109aa4d9473094e7858e1aec35f94bb8dc251b6331864929c651b2730c0351cc151c615d86bb0da64c542268eb0a6cb139ca2f803529ce10d49b294710ec653b2a38c41109ce019c2f185e7006a1bd437f82c50d761afc32586e10bfa15b4a5d94711d214d9621a94e728be00d4273807b00a653a475984bb29b60ac43f388650f0602dc0bb92390dea104437e86611ce21b7431d9364a9d310d4a73841128be00d42738deb29d20b1ca76d2391d5553a637e86f50d761afc32e86d128f5539e01a84e7086a52ce91c94b2a9b7019c2f194db07b60f7ca6e94e5810e11d2976d2ed01a9536e25d80670bce14fc2f18053082a10e431d94daa9831b043549364a8bf00d427384cd09a2517c75394c11d2a1d8ca71c2411cd5530601a84e7099a5394a2fc03509ce134426184351d56517c74c876328f70904738545f806a139c261843529654e8e9b286a9197d4d963a2936519790ac615382b11cc93b56198868918613b3626184cd1d813b1e02f82b701a937ae91c8e98859337cc9c78e8683ef1bf437a94e6806b01a401a41738f3a1edc3f881f6806b139c03382c908ae4a0426485e3006a05cc6f58eb724ae3b0e26a84b125de3ae61628eb89bd7021c27384c908ea4a04033801d1cd63b0c7638dea9d874a0422b92ef0962495a0b9c03509ce019c16484c90bc612ec25681730e760b1475b94b51d73517c35d473b810e132423a801d00ce3b1c247d239297d116e21c842f1d7105ce97e84e6806b139c03382c90992178c043847507ce11c423b928108b60aac0dc807b00a602dc3bf878310e621943bb87930e763ad401a81731ce63adc74a8441091e0a1404c4eb7810e11d41f3801d08e20adc9b180d501d207b20b9c2c9010e139c264847507ce4a0403385e307b6179c29f845b055601ec0dc8053016e1dfc439873b1d6a00d43c088750ec21ddc0f987c9001638840b9855b2746290e2258ec28e7710d421c842f1d7217f475b42c988b60dfc0dc84e700f6019c02982c90952179c29f873b14863afc030936b0ab2388c76680ff02ca052c3ca884d0f763b543298ed3096248e47654653858a194a76ace2309520aac1d580670e021bd43a28e6d069207cc198826d123a1ab41208ed31d8e3a5a521c4e708b60b2439d837f0956117c03384a90bce172c033874524ae156491c8a4329e6059476a5257a4723b02763c6fd0dea0aec35d86bf1d4a538a39dc411096612b49ad8ecb298251a2164c45b055606e4273807b00ce014c05b87810f0621d4432879d0f6e1fc43c982c90e7607dc75f936b099a388c2f380ff0a7e15640a581651d991cee164845b055601ec0dc8053016e1e0c432879309ce019c77285e70a7e32644008e730e761f2475f936b1c45200616286530d7e200474a864b28f532660338ee50bce14fc0298ec929da156407f814b02ca3b9a400c2b7059650cc32986bb0da61134763473b89ce019c77285e30bd2179c29f845b055601ec0dc8053016e1e0c43287930f0221d43db877f10e620041bf85cb0dea1d1473981f304da11743e494ed29d2) (q (ReplayFast.packedGroup 6 0x1d5c75142b1a8ca0ac498c43e1848239ea1bcc2451cc9000e01a80670596000c02f9409056e0de425483e11932518ca1992f11b4e3acc25b83e301ee035435689a29b4f4bc401a80670e8a11ec1bf925712963a9264cc3e109520adc20884b309720f8c9b18e6126b50f8e76c8ecb1d6e178a1f0c4a9095a12c4255949f25de178c3298eb71d7d0de61bc83e103724c54a59863887c34c541f0837900060adca04805f059600d403d806700a60f8ca19943d016e1e0c43287931bba32646d58da69bbb3aac75980f726c63aec06a4dab8e8a3af26d3ce8f0eae39fa1f1cecd07c6369c6d5875708f536ae75584c11d4d369e1f18ee109823b221f1c4c5099e3b021f0d31506f2000c15b9409006a01ec033805307c236ac70b80b70f021e0c43a88650fe21f9c6d38e8d133a178c75b8ddd29ba0f7c1f194b69d1b000c15b837907c236ac02f803500ce1d147468ebd86fe252c3ab80d501ee3b826d5c6bb1cc21b4c9ee43e186f2000ca04807b00a60f844008e17016e1e0443a87f106f220040019409006a01ec9ea899d0986132473483e31d95200626884c51db10f861bc8003056e502401a807b00ce014c1f08e17016e1e0443a87f11002369e73f8eab1d664d8c1f18ea8900301ec02980b70f0221d43db879d06f200d43a28e8d06fe32b4217818102fa1d5c3aa8ebd000a040c0808dab1dc248d413394d507521a6c345885a8f5f1a1c341885a87c301ec3a284cb098a3b2c7558da70f5e3a1a1bcc06707c20de40dc81b7262a18e470f85e70aca290a1bcd31507c2000c15b805f006a01ec0338053086a50f405b878310ca1e4c1bc880119323acc7578ea725023a9475dd2fd1d51326615b940900be00d4033874508f6179c2f18c991d6e36841bf8cad12961a247528ebe9b4314fc0298e830aca156470d8e8901fe05940a5447b8e8a3b147458eeb25020dfca2b8ece86f301ec02983e100060adc21a943d016e1e0443a87f1281200d43a28ebb08f6368473f8eb31d4e4a041bc8ea89d770f8400182b72812017c01a80670e8a194c7538e8306fe252c72b499d806a01ec7758e8b1d760f8c767447b87c2000c15b940900be00d40b880670e8a03cc06a894b0eae506a234c47d12e10f8698a83e087c70f7c23443e1886a0f840dc8639099a3a9a1f0c435000650244ce8e17006a01ec0298745016e1e0443a87f12896368473f8ea71d664a042668ea91d5e0de634494f9195a119c1f083e307020de43a8847b10b5512e0019409133a385c03d8053016e10d426a80350e8a512c3ab945106fe32b434486a70d5632bc65586d90c9e3b142648ebea8a33a2c2668e82a7ab50246ee8e8a9d1b1d5c746499d8006502401a807b00a61d1426884cb099e18e421a8ea71b4a3a0c7628ebf0f5f0dfc1558cad016e1a1434587550f0221d43ce87b702fa06040028103020252141334639837206ec7574003a62a00d403380030c723aac07b87af095239849e0899d28cd1ebe00186390f5e53b475747af800618e475580f71b42399c01a807b00ce014c3a281bb0f5e3984a328eb3016e1e0443a87b70fe22674753806125023aa497e80d5056a39fc0f99452a5fb0214a2889a2933b3acc73386fd0dea1d14208863b0cc226744d08d771956035435382b51af239fc16e8261170d398615d93d48f5f000c31c8eab1cce00d437e86f50982131475386611d6618ec6bb86a71af21b5c21d8eb08c73000c01a80670e021bd431c84a90f5e3984a38925725024dac1a4947725fa4e4419886ad18e551c625480670bc6104425d935b1dc248d42fe845a8f5f1ebc9788eeb097612dca3c948c8f5f12a40fb82bb0d764a0436a8ed9096a3b2a31cc1b9000600d403d806700a618e43d78e6128ca02dc3c188650fce1e4ca3894db1ce618e400187af037201ec0298067006a3984a3280b70f0621943f3879328e2536c2f3853f0b961f2491c94f2a8e3019c2f18ee129ae32623d7c0350dfa1bd43a280c701a6130c26684d1099239a47668e711d96198431d8d7719561a241d786a729a233ac6bc82e304f118e600187af28e2517c0dc807b00a6000c3d7947128ca02dc01a87450c72104494094eb29f60dfca1d8caca9f7018403387571db23a2c07b94f6a9d706e403d8053016e1e0443a87f10f6e1e7401a87451dc23a3497780f706fe07cca418463129605f413384770126063c13f80b11bf518e6a32803500ce1bf437a87450cc2523431c863b133a35dc655837f0eae1a9c74594fb1af118e63c088750f6e1e740dc803500f61d147758dab1d1a0dfc0f98cad02fa06041338cab0eaa040c08083a90d3618e442d547185761aec36a94eb1ce11ebe001947128ca1ebca4684c126a73b643ab8ee08f5f1bf437a84110cc2517c0dc807b00a602dc3c188650f5e034c06380350e8a53f431d8cab06fe0ecc3ab8e8b26a60892a7ec1b900f6014c05b878110ea1edc3ce80350e8a3bac6d58ee11d1a12fca6a837f29eb07cc656817d0302099ca57c6850d161d540818101290951c606980cd0372000c03d806700a61c0437a84cb098a133c7658ed91ce23b041ef82af016e1e0c43287e7000e4d0c20a8e27054f14fc15340078c6218dc35b86d31db9000e0018007095212b425884ab28e24bba003c003000e01ec0338053295e179ca38853f28ca10d4a7a54af899a) (ReplayFast.packedGroup 6 0x3e4083800b0062382a164c5650576000c03382c928123a1c71a8083133a35860798ec6933b000c71a8083099e10d43564565898a3982233c00300ce1d1471c8e7f0106119a164c2bb00ce0b240fb86bb00c24d94a4942c985920aec00180c70996134426785650d5a12e422c82af000d0b2606c80e10591001e03f84a90576000c02980b70f0621943f384351c822004003876d2686389a356c00300ce1d1471e84671d05159600180670e8a38c42338e628973000c03387451c7e3a14233d329031911660de81c11c561db472242b19d0a501472c417f858e131497640699cce3acc37e86f50cc23a9c31d8d76800701a400140359d561c0437a87451ce20d041958c2a8007000c158803502fe01cc3b1846704824e420bfc0350562000c0338063058e05fc99394b524724cc41f1ce97096a3a720bfc00302fe0ac42548e991d7251ea01ac2b1006a1d141f1845925e2159425c837f195a1ab44ce44b985621164978817f27823acc75792810976495a22cc3e3056212a403384b91ac2017c32982c5296a116475384b31d51116625486bb00ce52d401a874506fe51a4656894b08b203542788c949ac335846cd803500061cee9f983d91b4112e61f182b1095205fc001803500ce1c0437a87451d563ae41bf8e7109723b049408ecb096a53cc9b98331069230aa25cc003056212a475c817f096612e4765873b1db1358615884a902fe000c0338e991ac20b14a1994b509663a5a6b0c00302fe3a641588d6125ea12d491c8e9c9b4350c4a234d61856205fc00184b309723a5c39d8e9c87c70ac41f192f10aca267425d84b724721d924ced2391dd5159615892f102fe3b8476c84bb096e495c9408eca88cf4c3475143e38562000c03383e31cfe119c9d28457096a35847454467897252a4a1a8e8a87c712a4a3f946129990f8612d8e768563095c158437980be4faa159c1b929da18e2158c00305620acc3b1837885670ac40bf80031d324c9c12e8e9e856305fc0018e99006a01ec0298e9103720ac475182b3016e1e043c1887510ca1e743db87f10f260f8474a92f507c65024a568e7c87c713047488ea303723af473243e180063a440dc807b00a60ac475182b3016e1e0c43287e70f0221d43f8817f1d32019c1f0940907c610e44ce94411d350f867518e991d6e130ca6d42b1800605fc74c84c505620b14a1986bb0da25202158c17f00063a642628e910372367c01a807b00ce014c3a294a11cca02dc3c0878310ea21943ce87b70f260ac474a92f528c2159473e940b29ea3a72158c0031d2206e40bf8e99006a01ec2089381281606040be8439085e03e407e818f1d363a4c703804d0a6204ea0bfc003006a019c38086f50e8a13540bf84a9095a12c4255949f25de3b0ca7383e125024dac7548e6d056235821f0c4ad095612a475f808708ea0f9c2208eb485630d24711828386fe0cc4615417f84ae10d4001828307c21d8c98c94730562135436e807b02e2019c0298e6502fe02dc0dd932b26d63a720bfc78110ea1fc42338e7d057e05fa233d2811d2e00d403d868908ce136c6be43e189aa000c14186dd086a00d403d806700a61d146d28ebb07c2502470b8e8d037202dc3c188650f26368c3628757195e11ec1bf8da10bcd368e14183e12812385c03d8053006a10d426a80030dba369474681b9016e1e0443a87b70f3a05c46ee43e19d76369426a800305061b7421a803500ce36ac1f081b9036e368c31c43e19b4a366c141946500f6014c05b878310ca1e4c6d2843507c21d5c1208e731ce90f8614183e11b493aee6d284d500060a0c36e8435006a3aeca048e171d1a06e47624e8d9d663a9c73f86c525023a32762c07b00a602dc3c088750f6e1e74a0484d500060a0c36e8435006a05c476284cd08f61d5c6eece8f28363772762c7451d923a0c362837f195d3aee6d28d9b006a10d414184d500061b746d584cd0482517a6d5c6fd0dea3b243308eba9b4b135400182830dba10d401a807b00a63a4474a8ea31b5606e41598085267a02dc732878310ca1e4c6d28ebda8fa159603385e70aca14fc2ac94e09b4b000c042933d1cca097c069817e850710d426a80030506095c42ece95099e194ca734283886a1354001803500f6014c3a28ecd10ba502475c946f09a2132c26786391b4a3afc7628ea71d0602dc1bf8781195a21d4342868b0eaa1e743db8181000a040c080828304cd217626a84351d9a019c97e885d037206dc31c8ea71b474c7470f485d886a1354766885d1b370904733485d89aa10d476686a3000600d403d80530e8a0a9405b878110ea1e743db8ebd0dc2198c9ea837f195a0604220800502060404133828128da32ac30787190c7a20e443d885d0de6366c3128da2a7ab000c26a84351d9a4bf4a62806728c251ca75ec07b00a6135421a8ecd054a02dc3c088750f6e1e7475e843509aa3b3497e86bb0582531297ec4cf29c53b363518003006a01ec03380530e8a3a4474a8d9f03724a0426794611d2e194c73e940b1cca528465694f1016e1a2c35a8cab0f021b8438c88750cc618f43ce8839030221ec081810128993af61bf8ddc9d771b1464c4eb79d2251f47514e8d9d521a246be4ddd806a01ec3a28181195e001416982669b571d14a058ea3195a1a9c6574da79d3a152c70e4c999afa1aac6bc43e39d22))) (q (ReplayFast.packedGroup 6 0xf8e003803305920384041876d00ce36943a2818d003203e401394a10482001c74b8e95285238741f1807f271a53c429f84268fb7019c35f86bb01aa03d4a5d47b18b5e216a164c033000e019c3a282c90106063400c87b11d720b14a6c47b180661044164876d1c16001c6d287b1058220043ed4e0b8006019c37a86ff08b236ae2f38a430bc5369603381a3299d20061ef84b300fe52843a2808300ce063408380f90eda014c05b87810f0621d443287610f26531c40088559c32380c9c594a690031d140418067031a041c07c805303e6002c01882411c0d1ec620886fd0dea1afc35d86770cb90b260198007000638dc16482c50d7e192c12d8e468593001c070c00328b900ce003800300ce014c3a280c7019a034c25484c509a2133c164845900661db40c6802501f2041c13e847101c23a5475f8e211c1601fc0af80b70f0621943c98241029239ac0a6c32704590386003874501a6031c0338033031a00943b684c5019a0384707864b029911c6a1f946f1cf9053621a8edd04b63a62070c007098a10d4a5f4033800613142678854800f000c9dd80670e8a001c0198e391d66020c0c6802701c21a24754928108ea3a9c25f84351d5503860198467056a39fa019c00700ce1d3401980e128120adc6d58e690d5a1354043847108ea537c76340e18066000c033874510020384043928108ea38f4013818c81c3200400394650066000c9dd806700a61d1407080830eda06346d58019004e03e408382b51b4a179c29f8e771d1a1a247368ebf1c4638340f9833102be1ec40a64e8d8eda3a1470d81bd1cc139de0298e2d1d1e39ec76481bd066207cc73b87b18f2a21343d882250c6210826d2c2b5000611646d287651cc31d140418067031a041c07c876d00064eec029807f096e1a247318e051c36057c19881490f2a21343c280b701b238ee0d18de09b4b000c22c87450106019c0c6810701f21db40298e8f1dd639dc03e92f10f2a21343c28da5016d2006019800300ce20040438475004e0f9c969842f1c75200601980671002179c2f18411000e1bd437f80e10eda290e2ff856c9003001c019800300ce290c0438475004e4b4c4004a43800e1044a32803300064eec033935b148636ac15a94b100fa50ec3a2808300ce063407c876d0006116471694bd1cf60cc49c68da581b236926d5c7451b551ab6001949a806700cc35680d3019a001ca048e690eda1d140638067031a009438086f51cc139a600193bb00ce39047249363263d1ab601986ad1be3034c06380032776019c3a284c31cd213247208ecb031a1a24012827d1d0d1ab6003803301a6019c356936326a51ab60018459000e519406980c72776019c3a280e10eda063401280f9020e09f473980d92962369434481a31be1038600193bb1c9238c4a2d931e806712a406980cd018e001c001806700a61d1407084350d5a11647469409287200cc3b6818d004a03e40838e0f1d26115c94093a51c42382c03e815f016e4ee43c1832726993a4ea04800309aa4eec269864f29623a4c34487658eae1d92749c44d1dd93a3600184350d5a116400394651d191ab606980cd018e000c9dd80671dca3a9426486ad0d123afa746c0e10952034c063806700a61d14019876d031a009407c810704fa39cc22b9281274a39ac7108e0b00fa0cc40af92729ce712a400193bb00a639cc03e80b70f0621943c98e770d1239b47118ddd1c1939de0298e2d1c26377473d4e738952034c063805300c612e47318e1b00fe0cc405b933f273900ce07084a901a6031c00193bb00a61d1471e8e4925024c7c71f9405271e09e403f8e2f1bb209fc05b803308fa4da404c4e71831a0094730c343277139660de8e2d1c46395e3448e1a9bbb0cc49cd4da5834637ea6b0ce8f0c76398a1dac4c90769290e00188019c920ed63ab8e44800f000c03387450576159452185650576000c0338745076a37741da80070aca000c4ce880105760ed435d86d3000e000c03387010dea07dc030929d1b420d243b68da4933b1d340418081010e376425184691c7d20060338d60876b001c2b282c90006019c37a87450dfe031c25484cb09a2133c22c899d086a39044008ecb0eda063403f8e270ae203e42a58ca7076a395a4cec00309a2116426784a9019a031c2b282c90576019c02987450d5a38f403e82ab0eda063405b8e2101f2041c3c18e0b10ca057c3c98149133a0cc47354e5787664e32715c54b294d383e38086f5068608d26d1c2af1cc5001e2b282bb0006019c3a28007148738e47558083031a006472b84cf1485001e2b282c90576000c0338745000e368c6eece411b57020c0c680191cad368e2b282c9000e000c03384351b46194c71e80831ac1368e15d85650592001c35d86d30006368c0418da59c6209247234da38aca0b2400381f700c20aec0338e568593000c03380d901c237cc0d18e40800f000c2688459099e12a406680c705920aac03e856500ce014c3a280b70f0621943c98007133a10d472088010eda063471380f9020e366e2a594a71c1d2676001806700a61d1471e876d031a388401280f9020e382c0af8149064e4ee2003c2c900fa0aac00184d108b212a402980b70f0221d43b084cf0996031c2b2899d086a39c40038eca933b01f400193bb00ce014c3a28e3d1cd63afc0c681f308c2) (q (ReplayFast.packedGroup 6 0x1c0437a8dc909c60a9c2eb40078b62133c26884a90aca01743f8816b000e3aac75383df08c611f496c8de8800f12a4268816b0fe21edc3ce85b101e615943a2837f290600d40038cad030205f4231827f0d361d5434581030202063c1d4847d26ce365c42d416b8f6e1e742d880031b7237046ca81f306fe09b40038181295e05f20a4c0031b7603bc02e807480cf17a4912403380660aac1548e668067368c73f400784ce00140f981811cda16c473a4003800e4c540018033000e019c0a44003800e00cc033940902fe05ac0d1931700062dfc9ec937e800700cc003816b0ec6019c0bf80830586017c985874507960f3c0ed80d509a20ce40018e1d037e3a720bfc0070066019c3a282c3079e0ce4a04800326721ab498a82c881c3134475c4033800e019c3a28033010e03843b6818d004e11d4069937c81bf13440fb4003800e019c00180df02d605260d3876281bf000c04380670e8a03840c6802708ea034c0a44003800e000c06f93151b49000e003803300ce1d1416183cb28120ed40018083261605ac3b181a303b64c5c0bf83e1059a2dfa1f0c00710ba10d474c4003800e000c71a82a127c90ed6003803300ce1d1416183cb00be014c1da80832616063407c816b03b6035425483e1016e01f403f84b887c3001c033874505860f3c19380530f0621943c99351000e019c3a282c3079e0ce4031933b1c390ed60018e4302d74c5400340df81be001c00193e48067000c9dd8033000e03840a482bf058e123c03994c70d1252220a4c76d26fa001a070c0e10067001c00180670e021bd43a282b9079e0d143b682451c61001e001806700a61d1400380331c724f3c041876d031a3694012802701f2041c0a48ea9250211d475380d30952132c25f84c908ce09f470b8eaf00fa06fc1f080b68293000c01993cf1c721d140418067031a041c704815f01f2006401280071b4a4eec03f816b1cce502473f84710d123acc162814d029206fc75782c989a248e475c414980a6052405b414d895212cc3298ea68293014c3c188650f2605340a4416b800e392c019c0070006019c019928102d6502423881a70592116426485e729ca382c1f3876d0ab6116c71e42c9a502021c22b800300ce1d1416492ef1c7a0634013847509921d92164c08700ce014c3a283b5059206346d2802701f2041c23a84a9097e13241f080b700fa01e471d43e180a61e0c4328793086a389c6cd8ed88593000c16443b580061db4164c2c929565392164c003076a39220d3c05f09960b14a4e8eb882d7001c019928108ae05aca7192f482d7001c019816b010e019c3a280e1031a009c23a8435097e13249a9416b8006019c26594e5004e4b4ca2e403380064eec019816b28121ab43b68e59006605aca0486ad0e8a020c033818d020e03e40138025000e36943b6943907c2014c0d38ebf1c463834742815f00fa0b2405b84a91d864bc476592391d9d0b2602f80530f0621943c9814b029214fc19382c8834f00cc0b594090d5a1d140418067031a041c07c8027004a001c6d2876d00064eec247943907c2014c03f81a70efe02da0d3c00327765024400805f00a6018c3c188650f26069c3448e831c0a4e740af8327029614fc164c22d01a6107a0d3c78310ca1e4c02f80531c263b240af814b04b614fc776864f084505ae1f08033000e000c033874d0e8a0384041876d031a041c0d381bd08b238747168e211c4613342f392390346156436e8e270946375c71486c508fa05ac53141a7800e0f840d3948925e9069e0199465000e0f8407080830eda36943a28067031a009407c810705920f8c0d3877f896a12dc98741a7a77e09fc03f87450106019c0c6810701f24c2c0c78da50eda014c05b877f0f0621cc43287770f261f6c12081a7012a377c14993ac8fb7014c70e8e071bba39921f1c7450106019c0c6810701f2009c00c876d1cc239da1f0c033000e000c9dd83e128121ab43b68da51cb21ab4a1c87db00ce1db420886f50dfe0f8c6d547db8d5a1d140418067031a041c07c876d08224d6c00193bb00a61f6c03f80b70f0621943c9880110aa1a24a5e94a71c2521560298e051c563a2a400ce571c591f6e0298e851c463834767807d02be152ca74448f9d2e39f43448ea287c31044003800301c21db41f084591c160f8e21a8df087c3001c019946501c21d140418067031a041c07c80250dea1db46d284110dfe0b246d5803328ca001c07080830eda36943a28067031a009407c8107059210449ad805307c602dc3c188650f262154019800728ca03843b687450106019c0c680f91b4a10449ad824107c10f8e37f86f5082215c437e866100fe3b4c7118ecf26f6152c4c943e19d2e50a470e8da700fe4e32164c74501a609f47394033800e000c033803305920f8402f8eb9058a194c71e808329b10f861648033000e000c03380e10eda0f840de81c108b2382c2f38559247238a422594f287c3001c01982c901c2020c3b680671b4a1d140c68019020e1f6c16080f92942014c1f085e70a7e0f8c7318e191c0639b403e815f02961e544268785091e02da1f1c03300ce001c16480e101061d140c68019004e0f8c12084211d290f8e164824107c5123e00384ab091d0f8e00394ee87c3001c01982c901c2020c0338745031a006401383e31cca39ac210864907c1) (ReplayFast.packedGroup 6 0x30ac11285d302fa1eca06fc00701a2033c35d80c30e021bd43a281030692037ca02827905c636840e485b1282e397473a823d1dd1037e00381c901bd06fe05e80c900064c046dd40df8e021bd408183490aca00b420880070006037c0bf8da1276e396a0bfc0d1019e1aec2b281d505c6528a06fc74d01be128c0bf837f065a00d20bfce871cc6378472a847d06623132081c1c5000d00d63a28c3118561174613402d80f6001c068935703ee4d6c0168ea91cce3acc75393c707be18ec0e28e1f01fe00d43448e7f1bd65014729803900161d8443a87e52686521a01ac1c51c3e1c0437a83491cce03440fb8eb31d4e18ec37e8661270500b600381c9000e03440fb80bd01924ba404c400780061d140038085056a09f4009801b005a49246d9402d8e8a001c04282b504fa006c0098003005a49246e0402d80f600b43a28007010a0ad413e801b04f209fc9c794050372040c0bf8035029303bc0a44035800600d46e3417f81ee130406a40358006374c25b8db900ae00d2081c745000e021415a827d003650149c7827904fe00b403d81b902fe03bc08141a786fa0ddc3a9885a82ff4d6c9ab80031b8e00d404c817781ee130c06a40998006374c034c7571b9900b63a28007010a0ad413e938f0e9a1c0437a86ff0aca128c04c84d1099e00b47228e3d1c7238fc7188e411bb201a423e83491c2a15c4198854b189500b60038099099e13443a6938f0aca128c3a28085056a09f412f86f50dfe00b47548eab1bd63abc753806908fa16c470f85710a96344a04cc745010a0ad413e801b26ca1aea016c07b005a15940038085056a1d1413c827f271e501412f9357299a02640fb80c10e8a021415a827d0293006c081c01300e1037e3a684a30e8a525c7138dd708fa32541d98c4c8133000c01a8dc680d3009400d87010dea0d040ab4035800636e46e48db51b5a0abc01c847d01ba00cea098098800f1bf437a8745000e00b408081b9036e18e47548e671cfe3acc70f936b0d12198475380690c7605dc65d402d806638e40de8459005a3852019c1b9036e18e470f802da6d6037a003d33500061c0437a8007069200d40808149020600b46e08ea91cce3acc70f80ef0d120cbc0018dc100c21d146188c7302ea4d7c565402d8e021bd41a480330e8a0dfc0168e6d1c463b4c02b81f301fe0cc461887570d563b3c11284cd0bce1ecc29f817d904e1e5c0a8402d8e021bd41a4803308220dfc0be80ef005a022e19581be80df022c23d875700dd022e2d89497066239d2016c37f0e8a246c48e8c2b1862117c2d888010d12118407f8e7b1dd63b940f985e70a7e1f240a887950f26213443287670f761e7c005826702f200b4045827f031e02ac6fd4103829200d438086f5000e0d2437e866102063aa47338ea71d66387c31d86892705040e37a80350dfa19840a481010e02001c1a4874506fe040c7368e231da64dec1988c2e8207052401a81010e021bd400383490206069c261817e834f1bd437f8daa82ff0dfc0be8745034e05fc61541a78dea1bf433081a7037f0cb470c41a78e8a0cc47108e2d100250620bfc0c1019a1d343a28c3108ba309c98084a282fb000c3a28db91b623b546e9410382d6016c0814149806a040438086f5000e0d240198e7f1d0a398c70d8e8f066212dc0a49495099a179c29f87c92472000c6dd80ef00b63a1c06e93011bc105267478d9d0dfa1bd43a28e830cc235846178c7118fe0df41bb85b30ea61eba01ac7010dea001c1a480030e9a0aec2b28035117638e471f8db31c6238d470a8e4100b603bc198817d099e03540408149133905f67188e15066222ec34586851b321bd43a286ff01be38f42b88e450a9630a4633875506ea0dec3d840358aca0aec38086f5000e0d243a6803502fa018420884cf0d7e19240bf8ea50bce02042ac84a3034e53b475884491d59069e3a2837f123a252c4ab894508ba534a0bfc56505761c0437a83490e9a05ac07780d50102128c0bf8ea925e63aac2348de882ff1d141bf891d1296255c4a2949708ba0cc4736417d8e021bd41a486ff01be15c40b5817d1d52399c7538eaf1c3e152c2d8832f18cd05f637f86f501be15c42b2874506fe05fca4b817d1cda3afc76783310a9630a20bfc7451856329c51f8147065638620bec74d0e8a525c2d88e75066230c422e8c27276e128a0b5c7010dea0d2400187451b7236c46e08e5b050500d62b282bb0e021bd41a480030e9a36ec73f8e851cc6386c02d80ef066200d426780d5010224ec49681498946117449140359c361bd437f80df1d0615c4745854b0b62319a003c149000e040401a805d020703bc9744101a93222ea07cd35d24e901be1958e7a806b000c37e86f50e8a36e46e08dc71ba60dfc3448cad1cb64dac33094191b89001e0a4805d00060aec079800703ee03549b5800f00de00d46d9406f81e60174037403580061d1472d8def1b81001e02e80030e021bd400381011b65001e26880f30292017401980030e021bd43a28103000e3abc73a8dcd06fe00d41e8834102ae0cac07c8105144a50547088321023a2e8a081c05d00061c0437a8dc702030d04033c157002249d201ad36124c5001e2679357095203cc0a48033266a16c400388750f02208c05b8035020214fc03385d68203017427340358b6212a42b2805d0006))))) (q (q (q (ReplayFast.packedGroup 6 0x64079876d0e021bd41a4800300e201b46e040718e8a020c0e1818d0022006498581a101e6068c0b881890eda01c40804035806a3682080c0030e9a36e46e38db11b5e36ec198868902c2374c517856508ba128c514403588ba00d461b40f98082492a070c05500ae3862016c02d2812038408082c5020638dc0018db300be1c0437a83d901f20d0c11681f9049638ba081c0e1005a502408080031b6611a4723846704a638ba070c0e1005a040c74881490006119c6e041498496394a081c00307923702070c17f06fe05cc016940900be1c0437a874501c2052407c834307c2069c1f1810306fa388a1f1c7451c5a0f4c1968c2481f303e493143e1858a017c38086f50e8a0d0c6d082330c964ecca4b83e11d2e0df6a1b837c87c316c49d88e9c829305cc1ec40e182fe0dfc0b9802d2812000c3a28dbf02920f6407083d3191103860018e5b24a203820a4c0031b7e371c6e9806924721b740a4417f800600b4a048dbb01da017c980802d281205cc73e83d307b23a143a68de102fe3a3c3ab8e8b24721b7474384a30d8a11f4667417f82e600b402f940907b2000c6dd87010dea0b140bf801326ba08b4931834282ff000ca048dbb01da4d120b9c02d02fe502470b83e302e60f26079805f00e905ce1bf82b70372502499a805f00061d146e38dd3096e01a434481c9247232b44ab81731d4a21d46e287810fb20f7c1f080031b92374c34484b701e60adc1e482e904fe09ac3de88270fea137423243c98e8a017c38083d107720c9c1a683c9063e2f121f1c0f3005a502402f80031b764c0401694091bc2000c6dd8e850e9a1c042338e4d063e0f8c01f935d0086381474084a503220c6423f8ab282ff03cc016805f000605fc6e3930108f505fe016845b02fe11ec01e83e288f711a407982b72812017c38086f508ce0a6c17683e30026003c9dc822f06864fc423ac1c501a9119e02f8dd482ff0dfc233846906fe0adc37e817f27da18a20bfc08108d2000c07986f50e8a05fc39e8ec709a2396c6588371147d11a615b864b283d119e00185651b9203cc3a687451b5a128c23e8945192a396c0e484d11d8d116e0169409000636ec96f8003281236ec1f1c0f326890f863a2935b016e01644a986891d910b369ca826c8507133c32941bf810a488a016c00727b600b4733800702fb08fc74840e385821afa016c0070006038c0e4802d1b8e0f64076805b26be078a016c02d000e038c91c86dd0e021bd41ec92eb02fa0d041e981bf0e8a32441d98c44837f1a9c9e4417d87b248e436e87010dea1d147328d9f06820cac0be93c5075e06fa01ac3af0069040e3a2837f020505ae2d9885a8293000c3a28dbb1b920dfc34493ca81c700b4a458283005a001c38086f502d6038c0a48e751b520d041e9832b02f901a600180688507001c1ec41bf8d4e30ca0becda10b661d140be93c8834f1d14247940b284505f63438683034e30920b5c1491dd5037e0428745262209e2016c007005a0214160874504f209f40fd829d01ce006c06f930100dd037e00d801300064d1a037c003272e36e2016c1b90e021bd401680cf01a21afc318806f1cda3a140e281c90692388c0be8ece80df00b405e80c9038a072403781bf260205aa037c00701be0a0c166806e805b001c38086f50e8a00b474b8e8506fe0d041ec94d306fb0f4c61242c98cce4a4a016c007005a48e416482cd05060df41dac03d246d0df691c80070006396c39d428386fe001ca5081b900f61d1414c8283050a036c5a288dd169616c422f8e75016e07cc3c342cda472038a164d23901bd0ac601e924684cf1e1405b40e382923a72016c0070e021bd43a2802d1cc639941bf80e309a2178c2ff834107b21cfc1e98c2506b6324a071c1491ce900b6003802d04ce4edc07142a789564e22071c4d10bce14fc2f185ff0b9652843a687450532128c153837f01c63a646f9828516962d1422e8b4281c712ac1588de51bea038c3e48dd708624dc2158c37f01da016c3a2847d16860a141438e011ca10a9ea508e7d1bc23a1c74480db095651d42188e8284cf015ca5081b900de037c1bf81f302923b6425580ed00f63a7407180b70f0221d43ce87b704ce09fc9b39323031e384407e817881bf0524745406f8e9a1d1414c84a300de0dfc14180df1d323b6414285b116890a0e6fb81498b621cea06fc74508fa2d0c64a82850b623a72037c7010dea1d146f08e8b1d0e16c423e8c9507660d04626402da94206e403d80031b7237246dd8dbf00ae038c255837f03e602dc3c088750f3a1edc133827f050a0a046d68db50102011c99180e71b5e02ac07e818f02f1001e003802d1c7201bc7248757288901be165946b048e38c2016c007019e030c001874500de370401681491cfd00b603780df1d66001c7338ea9005a104438086f50d1207141a481c91c3e4bcc1978c7281bf01bc00394171d62091c733406f800e037c03782828293052413e42839da61d5c141406f800e072403741f7807a492a081c6892845026602b942680df1c0437a81030692037c0168411000e033c061874500de09f40a4809880df52c41bf806f0e8a30c461586892921037e00381b501a2033c38086f5282e1afc31880df1cda3b440e283491c4607dc0be828383923b3a0fbc23d056105f619880ff055e015c3a2837f03e6) (q (ReplayFast.packedGroup 6 0x6e40bc478f87961dee1e6830707250cee0c4888121963ffc077912f269640d407e81910676452c15c83d705de1dec9d390f48ef7094c3bd916f01ba1b5c8b4433b832200dc07e82ab06fe06e441e817903de07c43cf87a321ea1e3ca108041024a0cec135488183ee062243fc3bf01a921ee09d814302120c7a3bdc037050e1dea43ac1af0e9d06260c4913d10ea05f243cc04f081d21d60c4913d01da08e49a0910a8793064401c438390ca0e0a19dc31307910cd619d83350e111dee18c8095024a1e3c3bd4787865e1e1a0c4c23f031100e6143803890e7120404b486d8b8614da0c4d0cb031244ba432c7cf10ed218e1f2840e90c30b1c35e484783d6211c0f1485f899e178242ec7e10e95215e0e3885583d6211e2e081b2893303ac24c80ae908311344204039807207c404a93ef04d1062615088471ffe0a1406d818901da4d2c81a8191006e02543bb87b504d207c49a090f4909b03d40f243eb87d60fa43844847a76e0622420c62522dd20f60c8834690771e6c41bc7df0bd920ce07a84f690631ef43cd48278a0a0ff428c482384da4db43ec481f82b21cbc1a0434781fa068219fc33f0df60d1a3e4c7bb285a0ee2153c1c1054d00061558000806701e4019403f807e491a2b4c5690ad5068615581a0855f0abc3e4481580b24e82409c4b52685202e030923a9003198c93e47ff8b8e4a123fec5c525051fee3a292868fef01e4a2c47f58006396a232c44b24f105e603d817884d301f4134417b80f605ea0c0c07b0301025603c8094882b01fc232422580b210520a8c0570449015602a8150829701540a5414f80aa053a231c07f08c5025e03c8096813701e404d431b8e1e0c6a28ec70d0a39148638685208a3f1c3428f451b8e1a146a136c07d04d91466386851884d701f413547f180ba4d3a3f7c86d10bd1fb6436883a8fcf21b440947e590da1fb23cbc87b0f2d1f8e43d87fa8f4b21ec3d2478f90ca1e3a3f0c7e30fc11f5e3f187d68f9b1f8c3e647c78fc61f1a3d5c7e30f551f7e41988308fbb20cc40f47db906620523e2c83310151ef641987fe8f5320cc3d447b790ae211a3d9c85710791ec642b87fc8f5f215c3f747a1910e21023cec887106d1d2e441874a8f3722043a5479790f21d2a3cac87f0e951bce43186f28ecf2184379400b8ece002a3c9c37f03720aac1dc478781fe0154990437989820de23c2c05f27711e0e39392c68f03021494b477f810a4a623bcc06124651db607a924c8167020405940af810202ba116c05f045911be043846e88e7021c239423580be08d2118c05f046108be02f822e8467017c119427d810a09f213ac08504e909de042827684f3021413c476b810a488213dc08504f50e3e3a2838e88430184210415780ba055a0aec05d02b901d602d8074815b020405640ab810202aa058c0810161056e02e815a82b301740ac43958e8a0e521c8c74507210e363a2838c822b020c08a41878106061a0c5c0830315108e0308422884b0184212441f80c2107a3b2c457016d01c60428070895b12b4a4f4459837211623b0c00327251d5639292a68ea70fb4935473b8086494a356c0031ba51a2e0018dcc8d0b000c6e5468380063722329c0031b8d18e60018dc48bab000c6e145b3800636fa2b2c0031b75139e0018db889c7000c6da44dd800636c225cc0031b5d12ae0018dac891f000c6d9447b80063702238c0031ba111a60018d9488cf039c02e930088b73c340c88efa884f017498243e390ae1f121f0c05d27ad000603e837f04da1ef4413877d0342000404a41a180fa06e41bf81a102f1019e02e81c500cd0f2613f821c876f06e402b833127f90df600c80270841068e03d81a2854f174c2ea938c850707242ff81e4834f018421341a3830206861368dff0f41063607a84f88313095c7ab417f904e1f720bec23f048a3de20b9c14d072230ac1d78c3c829b0cac19690828117022c45d4149800636c41978db8820317445be40b7a62a00b2045c08b016e05d4a5c8b12816f1d149d1408b99321aa46bb406d8fbe1fda01ac8730f3500b600187010dea1d1401681710eda01b41ec8343031200d46e38ea91d2e388ca1b805b07a6309405b94091d0a098404592d9053102de03680351d2e08fc7364035805a05c438086f50eda0d0c0c4806d0106000c3a2807f0386068c985818d031e06840128019006a4f3c6e08e911bd2382402a80ed01b600dc05b94091cfe1a241428eb3012a0b14141814d0ef6035411a8ea710ca134431887e726863aba05bc0351cce00d4036817c81171d1459983af166100d6016876d00da0f640e181a3261606840b887010dea0d0c0c48da108be1174045940908e2040405b8745010606340088149065a00d2080d409053201fc3a28e1d1bfa375c70d83d3006e036c142810116820edc019408b805a05c438086f50eda0d0c0c4806d07b202dc0e181a30e9a022c01a84a325b612920a4c74d246e128a081c00b0ed61eca05bc07f03864c2c0d0818f03461db40018dbf1b624e646d68daf054a01540de8037020602543bc88750f020a9c05b8dc9096a48e46e64103800609fc14293bf1b750406a04805912d23884141880080db01b402f802d0eda020c38086f50e8a070c738406d805a020c3a281c3031a009403680718e8a4f8a036c745005a020c0e1818d0022) (ReplayFast.packedGroup 6 0x40c480d9024e025c4418127050603e49db877700ae0492093c609024e0f5c0e381ea824f01d414140d98312036444180070312000400283ef01ba0a0c07c812704723fda093c001000a4edc14140d981b202d6002800103120abc05a40d9800e0014000818907de0374157828301f2049c9db81611fb102d69a58282812f025c82b81612171025e0b681672041001e0028245000d00fe2e2874e8073171c0574007800a0aa40f98001031203cc00380392696194c79880d9007e490c0f5403f855207cc03e81b5038e07140e48f891e463ebc1bf80ff06620a9c0d1403981e607cc01c8f311e1a00fc0c7817307ae071c0f5860902da3eb201fc0f3012e0a0a01cc2a901f200fc81490c5016a063c01c83b51fe902d60b0816d20ce439c3049254807f03e407981f7007e0f5c0e381eb0c0e0ac40d9405782da470201fd3b70791001e0c48005055207cc02b8001000e4d2c7988fab007e036405a8283855207cc7c4837f03720cac1b5833a81b30f5c7c4837f1046221a003c18901e600140f9805700020fbc0038f311e1a00fc0b68fad01b2063c0b983d709ae215206cc03f01e60a0c0f18faf07ae06ec25780d91f11001e0c4800501f2001c0c480f9000a03cc0fb888107920f5c42b41f781f203cc0fb809707930aa40928777201e0f2488a477783e608e43bb403f836a071c0e48f89007e3eba1f7cfab01f208e488e42cd87e20fbc3844005831203cc0028f571cda00040b4903502de058c8b59083020a07140ac855d22c210d48b4860903ca07c60d6874e807f12bc06c4005831203bc01f800481b301f4155837f059901062df849e800b062407c90f5206a432c0f880ef03ee3ffc41e914b07ae071c42340018312001400080410efa3da406c90051d0a08ec3d191008efb010400287b50311119e1f5840e80831df402043b789821082020c005031205440c482af00810d1e284853484db0f5c0f7c1c7079502d615c878e8083010400281f3000202d49a58f8912360dfc1958105038a255413681590e5e0d043dd82ff060e50b4507835f0f25010600281f30312000406b80b5008205cc07c812501fa068411c911482e73e241a38f0c824b08e48184041831e07cc0b9812503de3bec8079253047201043bb41efa6de119c0f7412583e6246c1db81f326de4eac13f82690f724d2409243b7a01e0edc7f6491b83e63e2479183b786fe0edc9e8826c91bb0ae41744883839e0ae41eb878e80031df400048418dee1cf23fbc4cf08411f6617f831e800306240008f69000a1ed611c80f922011e2e07b94488f0f01740e780d48c0318040f5400180021df612280048eef3fdc41e90308d5f07440ab400183120abc00044d78ca61e8c0f744bd801e491a157c2b907ae071c3c74001831203cc00281890002054679880f9000f08e48624001800a062400382a903e601f402b8173055e3e241bf81b9107a000404c826d1e1a09fc79187b90f764db44aa939f285a503c1938151110e1abc7d9847585760ba2157c2a900720abc9a0911488b70aec36982ec855f07cc41e80f9269640c20b9c089055207cc0c7819102e63e2422d837f04da1ee43dd9349285a0edc44392611e4505ce0b9934b207d05ce15481f306fe06e413687b90f764d24a1683b7055e498c1e88172855f4d2c8104007800e001415481f3055e3e2477d837f0342026413680fd1e461eec78681c5285a06ac46e42af800e00140f982b1201e068404c80fd1fda1fc47ec417386560ee2003c007000a0aa40f9807d00ae05cc7c48efb06fe06e4040826d0f724db49a4940f076e12a4791826b80ba11d20b9c005055207cc03e805700b64edc807837f037209b43dc936d2692503c1db84a91fda071406a83911145049609283b7024f08e483a41258f0e4272003c18f000a062415d80cf055207cc03e805704d607a40928601000e3e247d98faf06fe06e425e82cc800f062415d80cf03d218040039263067e0ac4807901520263fb40b984bd0ba60aba092c189057601f426b812705623e240928fb289af46fc7d5837f24c60cfc0a68391186109ae15481f307a20b6c135900f06fe06e4195833b8f9209b2135d36f275607be11c8f40824f01f48079015024b0dfc0dc84b1059900160c4833b000a3d5c0e383d701e607ac73692430e9e45a4302844b22d5025e1eb81c703c50256174805381a613da002c33b1eae44bc8a582ab0f6a3ffc06c826b007243d401790cb000a1ddc04b809504fe049481a812722d211dc0dc805300f639b40c480f303de034c25482e904ce50b444341ef81e6246a093c44110824562092c0050f1603f441e8125024e07bc18983fd043a013c8ac426ba196452c0dc912f06fe0aac19d8f570f6a3ffc06c805300f639b40c4818f032240d4079825121ea220c3ec82e904fe09ac9b69421281e1df425487f708ee135c8b4891ba48613da3ecd0cb1ffe064481a818901e644bc8a5837f0556221c1c887d904ba4db48b7826b04fe024c17686250dae128464d488381e6452c02980cf1106237644381e29107452c0dc82ab00f650b44418266910f0f443c9832712aa0532441c2bb22e212c425e9169247245b243ac6d709f91ed6736887506763d5c0c4936f04a243d23cfc1b10e9d00d62e1874e800b0dfc15580350f6a1e7c002826c8f4721d49b7479f86fe))) (q (ReplayFast.packedGroup 6 0x386e281857b0a35386639181470af6047c2a7929f0a35385e130845d230a424c198912e9c2b1f344064e1184c22742707c7950d8e1b22432c08501060e2471988648edf1dbc3ca4e0d876624b2705c4d70d1d38269ba875a9c0f020404282e3053138161cd83829c07380c4e6869f11dd380e34b869b11e138061ad88da9bff0d6c6fec36711f137ee34d893a9bef13f42514df58b9e16da6f9c9250b1624c26f8c94312da37be1a589189bd70d3448c47738ee6146a6f4c0c7017213f23d1c7a310f9379668985189bc3030c00f81569bbf0d6c4ae4ddd857a08041174dd981e6375c0fc87850e5a0adc17482ed043a19dc30a862707ae0bfc3a7870906420d0c29381ad249d375e15b8dca9bab01240574dd38dce1bb42a64dd18d361aac3cb88891b910e0e34d82610705373610382090e11372e0fc822e9b931c643ad4dc781e637160e380d49b8703cc6e0c1c901a936fe26784249b770ad413b4db9856a0a3c6dac1fb04e936ce0138c99241a04ea6d8cdb11f0209148a24db184b208fc12b8f5e910b22144334daf88fa11e47ea4dad8d9636a6363886e82cb03fc6cf8da902ca40ea6d5c44b088242b26d4c0fd1b5136860af8da09b53057c6cf4da7809604fa20ac689082936963ef879a9b47021415f80d49b4303ec0c88d9f836e05e4a12814a9933186c644c72d0e11272606080bf0d75028617080a10531270e2ac84cd084912162638484937b1a3c1d5825f071926b63ee888f103a1edc353868d0dce1d62178c0e9015d0bae17880bf05d5267e13086a7230d264e1dd83070719260e444860f289d25d615c83ce929f483c3ac490d8dea24e2469c4e1252522e626f929290970cb484348358a0615d428d47f98ba24f0c3d4c5f10f1f1f7c44747678b7a1d3a1f7c5bd0a69050e39483c8827b050c008813c832f01e403d87f911a60fbc42587ab0ece0e9c1ce890d129e0c041908119032d1dde353875a8ecf0fbc3b3884887df1ddc1f787678f5201e43fc88d300f6066a1f7c78f13061c341f787770f350fbe3c7898307de1d243fc88d30ece272403d80790ae620d44d6859f1172264c08f8503033a1e9c28d48358e921fe4469807b00f220d40cd483d87564f0a41ac7ab106a15cc3b389c90be217dc2e8883c8f1f1fe44698767139201ec03c878f0e920fbc2b985a10b3a26b44c985d10be2066c3d2882a8f1f1ddc3cd807f00fa1b8c3c747778ff21dda49ac107030d1fe63fc83ee91d7189c1fc851890471c0c31347f9933e01ec03f85730ff2208c4d6483d93261c9c27083c913851fe64cf88eb0ae61d9c4e4807b00fe1fe44d6859f0b4222e44c989830e36140c2e981ff10361f743f3888f0a9e1d740a2814707560ebc49a894f0e520c1c1a147f98ae620f2242c3ed08410fbe644811900f601fc03c89bd135a1fe41f789830b8617144ba88d3133e13643dd881d10421ec43d584850e920672618c6ff0e9d26f661887f98ff21d3c4de86ff0a6a260a648c6f50e9d30c62de83ef130530be37c873e8ff31fe44de8407130526f64cf807b00fe32640ff47f987f201e403f8975191230bc61884870ff21e842998767139201fc03e874f0dea26f43a08691192130c63b389c90d3a329c4e14c2f92ea0fe403f8079130630bc6188486985f01ec03f87f9102e30ba6cec7950d8e1b3a6cdc0eb015d366602484931b2f0f9c2074d958e821bdc3144ca78cfa1d0a644cc89130601ec03f8ca7185d3586382862c9a271f143cd4ca79912260c64cc7671392329c1fc8c99103a1edc03f807d0d2226f2653c81b100e1d9c68989c887df1d9c4e48ca7135a0fbc2df881b12ea201c1fe8d12994f01ec03f8ca7185d344e9468993199f1c9c39f4ca7933e2064415881b100e16243b389c90a0a173c28c85ed07f2138464cc9c30cfa189c37b8740991301ec03f8079133e32242e185bd12ea26b426c87bb103a1ec461884849913322429b4c918cfa270a644c6f90ece1cfc4e44c4d86020e4a348c6970d2130ce10b832298631a644de4c2f83fe267a615c4070a7530a63978570984f1cbc1a14b458a1214e2559c6290dfa1d3a51fc7950f6e1a4a4cec7030c52189c02783e9081d25a628485368f831e843e04965880e18b24a9c745127317043a7491b8e8a1d3a348c6a70d2123ae0ef8964910f0eac1c748838f521e6a440c6170c4d215e40285d110ab20ac2f648478c3200aa41ec07b00fe208e2e785b9029b20640a647bb8b9e16e23dcc5050f6b206c3d1c8070a351e3e34989bc8efb0afc1e5477791a60e741d483a7129e23ac486821724e11d9e1b888b880cb186403244d78f4221da257c07f00fa1a5c34841d783ba075c06a43ef80f601fc2de899f03fe260a1e4c67d0e790ed649c873686770c041c642b185c61b72157c2f70711053641585f081af035c0a6832f22950a9e39b85190cc60a0e1fc862683ff14142dd41f7810252920d1c0110439062631f81738f661d9a0a8c0490159049e9de94e507ce07b2092c125234611148cd4125885e10e48cf403d807a02b206cc2bb0daa131435c40d7829a427205ac0ef0087010c92340978e1207fc032c6170055001e19790b6800306240008007225d015e17680d309f1001e00282451ed100160778074800300040038065000a015c9a58f3080af02d4002c0050312054400380d7000a) (q (ReplayFast.packedGroup 6 0x1ae40d3829b06221cf431087090a02225c352860f1cf2062244bc34d1225069e0008e07018e031435c84610b1a1f1c4088021045a378406180230e4e069c1e788970e720ecc83e91552292453c35285471329225e0428083226643441bf91529023381c49f819d069a24523e3c8110f8d2246352893a9023224400046698cd2272a2c6c58d0002381c339866f1389163600088110e4a22442c6481180022044448c19d1bfd2046331873d0f8f00042c6c943033a37aa230c91d05fa0d3447d42fd800206760408085042e0a6a000c001123a377c000891d08c2067417e858d0e7a19f433c895111be031c06280b9010e02144ac82ed05a6088c89e912912ae1ae42f7c689228d177e19690f08b1b24746f080c501861c9c9328949079e1f1c196889e85fb1184000891d1bc2031c06280c305fa1cfc3928951079e255c35f86ab01190bf6000819d129a118448e8de1018e02e4011800f0b1a252439387830e7a251c71982fd128a103c27b88f08b1b15cc000819d129a24746f080c7018602e40408023001e020c29f87230b1a20442f789470b8a177c20f9247036642d47948531085e42ba408c5cd129517be28180810106153c40887e7100a2064416851b0a3217bc4a5811907f2135490481b311b6171c4a2458d800238cc0cec91d1bc2021c00f800f0106077c15288cf129206742d089470276228c281811f028e386480d90210b62252a0cec2a51292118448e8de1018e0314061873f0e4a254435f83cf12ae1aac046814711450236852832b211900066f0819d0002077c04682a508c2163447288970e7e224447748979192021c00f800f0106168409d88e3112e140c08f81471c32406c81085b111cd22466f080c7018a030c39288ed0d7e0f3c35583b3214a0cbc8aa458d88c2077c6f080c50186021444888d504c20f3c1d9858c912311841528de1018e03140618083119a05d41e785e71122238413085d313292386042808321920cac86948cd9c1a233413089a2919b11846f080c5018602141e7858c90cb047c70d458da2560cbc848408d8002077c0ce808d018e0314061808511ea23642c6808f13aa0f3c35d8e3b13a116364be80931c22378406280c3010202147f3832d079e400a000c08d0002388c0ce858d006a26a447a80810106219446c85c5036604d46f5486592fa378406280c30102020c04981751fc60cb41e78ff28f831c84307885a8b1b0234000819d130e23d44e884fb8e1a0be41d98e04800f189c317860d041a1a3c3e0828a800306746f080c701720204011800f08c223340008e3309f616343938ccf0e7a15cc17e84f7081e21944c0899b12e614141fe8519000e200c40b85b508fa236c197915a90cb16346f0819d08c2233471984fb0046003c393873d05fa103c06380b909ee21941cd88e311e22382432c58d1bc2067423088cd000238cc27d8023001e333c393873d05fa103c06380b909ee15cc71188e911e22384710886491e313641fe915b065e42aa474c8e312de23a426c85ed10561e5c712832f1cdd16360ce88cd000238cc27d8e2311ca263c4bf839b11d221942c688ae91d348ac6fe48658e1a0d7227dc081010617143c181b3026a22bc1a78906800f3fac1978ffc800338cc230819d1bc2031c05c8085124a171c49184fb1c06000400388e7133626944b8826109be42541979130800f031c05c84fb010e219447488f111c2137c22e800722d1219617c8087010a09844329093065e44ba432c261073616c44324001818e02e427d8087010a020c4d889a3000227344bc85b109be41a419790cc9247233449183c892531c841118188924b388c3a749238e4e262c2e7898e919b1f1c46648db91b63fbc23c8fea91b711f423f90aa919b23340ce42fd8b8e0bf2466c53f08c2378406380c501860f3c2f283b3113f42841979150912341ac19790ce8f8f17442e9899a88c3031422fc02104590bf606380b9010e020433e8df6833b02346f08943033a24b449888db1bf60e6c040808305f6233417e85c50f0606cc49481350b9a227c47c85810e1e0d766d285f085fb0bec46688db124a24c406380b90046003c44f924705fa171c49184f7081e13641fe90ab02c63e5a17ec70d1bf60e6c0408083036604646898e1e85f7030c05c818f03c906760468943125a0a940ef88cd033a236a152c59f199d06760ba80c70186021404189290bce174c72190d6811b37847008df306ba0d6c04688cc811f16fc713408d925a05d46fd889107361c2c043808100ee0214041874b0f561f1c3eb8e4511f2067449d82611fe20e2486a9065070e0a2c046808f05fa0bec22f8461054a06f43b4419d82ea0e6c106831f064a0bcc08c8865050e0672722cdfb07360bdc4328e4384c224ea720d20f0eb538ee1d9899e86bb077c1ae89309c6f1bcc3e2851886bb0d7445a4df39c0238dc6f94e398b8e128a6f9cde106b637ca6fec6a11c4137ce2f4839b0e1637ec4668dfd1be624943cd87c50fbe227c04380810bee38e42e38923125a141470f8519090211e40b08fec9c73020404181b30232387c4964dfd8102020c2e281b3026a37f271bc18f0bd238ce06180b903c938be3cb88691c5b1c4c39b4e2b8e0a0c7a714c5bd0b3625a2713c087010213bc2514e23818a030c04383cf0059388634d89789c3f163470ec5050a35) (ReplayFast.packedGroup 6 0x3a6637685ba832f18ec33081969d2f137c2f64e9589ae1a42749c30706813a460908e1a9d1f198c39e4e8d90a21b2a745c2b704653a260fc82309d0f0cfc4a04e858e0a1972741c70706893a06180838e9cff03ac0584e7d89a2074c2f14e7b96ee1a7c6ac4e79874e0ea45974e778b7a14da73ac16d1e01388621a8e5890031cb430a865681cb03944004dfb87260a3c3fd446581ca3ee42328fbe81cb38846fd403d81ca00f2258c0dd096200ca739c61d00551dd638987750eb139c61f287789cdf0e4c1e74e578c921fda3c0c2010f0126964d282411cad39b607680749cd713242f146b781e6078c49c81ea867b021c02e833d066e081438483f500551ad635a80d30d6d060637b86fd0e06081415b822e80ab03fc2e885cf00aa50940c04e69809202aa733cf1102c64092732c57b0b02161c6a84e63873e0bd442d40398176003401c80aa9cc3170c29d4e5d8a0a14626d2cda50bed396e10e862c8a27144c38448b780ba018445b856e9c9b16ac2e28e4c9cb33964220844723c939668e4844d2399395e11d91089cab17144b44e11803a00342de8e109ca7189c728c7030a753936284853a9be710cc6f94e4b8c2a189a723c6a90c793916030805d0e061bdc2b8498f803a00344c7840e9c871c1c71dc6fb0ae110de21b84431f25389e71391cb089e4732713c445088e47a2712c42f087610e48ec4e21887210d421d91f69c2316fc2074e0d9f4e10ac7ce4e0388563dda4c7c531131d3806a6185649bff1d943294dfd9f5611fc77e4dfb9bf6112c22691e89bf7478422791e4834307cc0d04df3885a3e5a6f5c6150c51377e38186f70ad925c64b88f5e931f0064006922b0275197e33f86150c59196e32f86f70cb5262e28485c3185525fe3898758924302a425348c18192006491581868beb17d4460873d131637aa460c9210bea19f4460492192fe0334064806100be01746ef873912420d14383898f139b178c2b849ad80c226b421a8441208526b6030805b132f3c2c2148f08931f263c2d2897e931f25fc2fa80cd019216742f289cd00ba016c21a84291e523e6c0b085311e2524864bf85f500c201744d68921086a11040b48163203e14c4853492192fe26b42fa806100be017402d89211eaa3c6c0b08f050a6210a47a9492192fe26b42ce8ddf0bea018402d8df309b213844c78997127a248433d85c31266104c31c874e932f051c6fd498f932e19ec4c74dfb92fe167406680c900ba016c2f28f289be70d6449749ad9bbe17d44d685f500be017402d801d003200342738df3088205a40b1901d20fe04ec915840e9be7017c02d84e700ba00640068f1b02c23c140f8813a9bd7018402d8d9723da11347d24ddf8bea016c39e898b139a365e21a84331f852736030805d00b63e940b190b493471c9c39e48c191661384460497f934617d4030805b12fe3ef421a91e69383140c28c49b18e52252a4d1c5f512fe268c030805b048a10c47d249ad8cf219f44c084e1127a088c4e049a5a1e6093489d49918e4e26424d1c06100be016c218844b1ea9266e48f82d71279265611b823b1ef925e606680bb12f12646030805d0a1215b24c7c927044626424c5c0cd01921c9c2f24981925e088c4d5487580c2017402d8fbd1e52151c7d245f58bea018402f805d00b625fc2b788751f7a3ca47ae8fa5065e151c95e892690eb17d44bf8743019a02ec02f824504ae45d443a914292ff03340648ccf0bc917d62fa88b7819a03242f145f592fe016c34585f5019a02ec45b803509ed22de02e805b116d25fe02d868b0bea01742d287270e7a22dc05d80cd09fa13dc36b87ff0e9d22de85e81631f6d17d645b85f50ae622cc38c85ed1052483c3ac86a90cfa230245bc5f50cf222da4bcc67d09f922c64a78828914320dc3ae45f58ae6033406488b312e6227439e86fb0e4e22b42f285f5075625e22fac8b300be017444f83b311420e3c0b885f5105622c440c93fa92f34ae441bc837111d25ce394873c92e308dc7c048cb851e0ba244ac8cb112925be10b89599ac20c7a4a6c94d06b20d3444c494d913a0d9447b494b80be017417f834491fb252c1b5836511f9252e44c835f114925262099166928f018402f89458c2a197249fc2451f0524c613e8307071d24b609f81390b8a14d2492c015003a008c014920d0a71248e9368420923b193c6e5490f818202fc35f490787ce11ba481c205045923ee28788f187ea1c220dec10900260c0c09c4055837a0152477c40d009618b2468c7d50fba16da455c7b71039225644a88ab02462262465c8ef1196048446848ef823e047448148ed80ba056400f80d491d3017c117802101a9239e4fa809313b50c4604983a906211c5638a873691cb1a8424148e38a122386397870891bf071c6d148cd8d2e173c46686ed0dd21a3446ad2f90eb1233e03982c70d6d23362e78697135a1f1a464c3a9112d228e3148627009e365a44bc6a101261e543d8848891231cbc2b34811860a04bc19147c78b9e16d23b7c6a50c1e1a322c6c0a905310c460cf87a70a3d069e000858d1022069c188472187b2118616586ca8623000449b889108c20204042819d12760a6447c869705961c3c1cc876e834f00040d3819d069a243a0d3c46105f200042c687c710220314010822d1c0e388c0638081003e02143908223033a)))) (q (q (ReplayFast.packedGroup 6 0x3c5c6088c151572301c30786950d2e135c28288451092210c40387ed0fba214471e85bb0d9210c40c984290a393c5e8148f170d2e1a4480bc84310a2403627086c89e2f30345738c1a99ef403467b8d591a9a351480e8d5299ef33dc6c18b071b121aa40918f169c77174c71d4f17827a01d4542806b1e2d33de80b85cf2026141440d87dd100e223c67b8ead161a048c6014cf799ee300a80bcd7d15fe35dc09184e10d5204f482d500d9826307c5fa8c0b1832173c80993d31d593bb633c92ac9d5b1c6435487589adb2fbc680cbf7119a2fc2601c5890a352b9e80988ab0d292b966b68d5895c703dc17748fb87462f4202acfeb0e8a1d3c2df8495091a01520c8c7250cad059668086a919f50156a7283e707ea189c33c816529ca009c00a814107ce0fd41f98ea504de4a0412f84570c5a0a3c02a80bd030e23ec57381910e1e300c1838ae315ca135c7b44ae38e1e3da446684d7074e2b8a601c7450e120e3c39483cc83233bb481481911806233416b8bd09807303460d8c030b9e38ee20991ee95cf2b9c80f4d6d8d52354a67bcb130246356202ad4e5004e00540a0825f08ae35b471d870f00aa2b9426b835f19ed0156387808704de539400e80d5036a3774752827106e6097c22b8ead11be07144988f690d4e135c18b80549ed30d7c1a68c4495c70e7c5714e3b84be115c71d8eed97a6305455c8bf107461c3426b4e3ba9ca00549238ddd004e050475290291d5a064412b823f1ec135b6a728027002a0504752901f29ca021c00e83f31d4a4a047568e3b15cf3bb41af8ae682cb53941f383f51f36059202ad063206e4104813902b065601520b2c29d02ca27a639e87430e4e1692443caed119a2bca0b2d4e5004e3da400a81412502097c22b86791ada221c387816513d236866a7901715dd27a61f38027003a3a941b9900d017a03b447d89e90b4a056481890211b4140c635386ab1b094086825842b20a540361378087204134de0a392b082cb53940138f6907ce00747529281010e059481a9031017a23ec69b900ca06b1a9c3558d549a6f173c2e88d36a01b476c8f7842923f905961378dcb29ca009c00e8ea506e64a040439031017a03b447d85a502b216246d081650d4e1aac80685cf1af1405e1d384d6a01b3ef4120917a82cb46ac8d18f7d21b240ec84b81230a960592443d4e50cf2009c7b4825f08ae403460a8bf1180e3044348870d0a0a183c38c88450f6e1fbc44682f3110e3b32806d4e5002a19e40138f6902823a949408457205240345f788cd17ed4036013801d06e6021c81880bd01da23ec2c485a502b2368680b9061218647ac87592031f82152c6d048fb87e6009c3a287270ae223ec1838156832346bc86d900d207a173c0c88ab6a06309bc810d02101a940a635386ab183535b633c94e5004e00540a083e71d4a4a0480f8d6d1a9a2c1c6c18d8902461aa482d90530852412a6b6d4e507ea0fcc00e826f010e35b4810c3bf07b135b633c8ea501aa03b49f08d6d14da35646a9806b09c21aa47dd4d6d8cf2408439387391ad940863a2870907160f626b6c5891ada174482e501f983e30646058c13203b1aa480dc5cf09c247f27f5cf311fd60304068891b0b7e07a280ac35f19ea340c66d900319d9404e28287c6a01f2f445e68bd317b6400e28287c70b164aa47164fff8a32153421485ec9ffb00ac18784658a221c22072c0e508c93fde2828ff39fe607fa7fac7c71fe74aac28c4ff1820a0d127f7c36d182d3faea7283f507ce3e6c7f54fb39f66362a7f5c7450e9e12347574e3b84de035446f81c51c760e3a7f1c34b18c13ece2e78d7e9f5f1bec1c74f9b851e18b27c0d2a925893de640b88289e631d141718f3129ca0fcc1fa891b091a1b743708eb507161c2432380e29ed3070c0c34f3189d63c3626586dc984b0d6c6124f0986e2286a42ec85d07a93bb61af8cda9dd7033c0f54ed19da21a526b7c4130c791a5630786ab0d291a06340875899c707ec3164ae795ce34046718cfb02461aa420990529adb2be46b78d671ada048c35484e120b53ba635392109dcb0d2c63d4ee1911a1d6a76ec40b1dab08643164ed397ae0db46104ed18fde2112767c70b0e1a2fe2766c6a91b912b961d3839f15c92b5e1cc83a715ad27a6090812313d13b2e31b87749d8b15cc3a04ec387320e9c56d4ec1957e0e745e344d78d221a5c26b4ebf874e0e7c5734ebd8c1e287275dc35b15993a5674a8bb9073a2ac275ccabd07462f5a75bc2c10db53ad617183d89d63080415e827c9d5f1b7437082c10cee1afa756c1c303d132ce3558cb29d570e641d38ad09d532f149da8bb29d4f0e641d3839f159d3a9616086ba9d471a4455f4e9587460e5c5574e4986b62eca723cbc5073a2af271fcc231d2a308271ec7191c8d230674e88c09c4313547104e27873a4b0a6f9c43b1be538967128e26919b1a9c466487381ba21ca6e3c2b91b8d38662818e189b3f03fc6cf4e3581ee50aa40ac2ad1029204e02c88129243171c4904e31838a05623b7c6970edd065e1d892b88007000c934407b80f601fc71f92811c7a01f471a94091c6251fc72486fd0dea065a74fc7450316009c98480d129ca07340164e9d8196017400e80cd29ca017c9be802c830319140c049918b3a26423b5c2bd0ed5388e3a28e229d37462c8c4842f1ed5) (q (ReplayFast.packedGroup 6 0x16d480985d315ae2b4c90b87d715be1c4c3f7831705ea15cc4488ac280670a9ca2a825f08ae0abc0198ec10712198c2588ab5155e3a8c35388cd10922ae43ee921503fe0ddc75944b18e92097c22b839d177a1a4435388cd108636845e088510ae616fc30584d50d910abe5df839d156d0a9e7618e4684130154a2a8eb12502097c22b82090e1e00cc25886e307120a9c26b870f15e62b7428282f705662c3c30a8aed0cc22c5c3968eba854f1c3c26b86630de20a9c0ba82af0fa21f4c3ea886b0f6e1f740ff85bb1aba14042838e2d0d2a34f42b98d55110f1cac2b342a79986328c09187b5196e0a9c30a866110431bd490a42a78cc60a9a378c66315da0a9c0ba82af0fa61f543db87dd03fe1a546aa42a7994632f42828123054d1b8ea2a928104be115c1c486e30de21c3c26b46f186ce3602371c6630e1e2bb426b870f195e351c6bc86f105ee0acc6b985010a061f5c6b144b180aa082401994551d624a0422b84b10dc62c4c1c48821162a221c90a86f50dfa198433f48878e2641a2410caf115da2c343548e3b15f204f49f089ed0f961644583859f20c11b8e019870f28aa3ac4940825f08ae0e2433186e302ea0abc3e887d510d61f740ff85bb0b72356428086e90a0e173c69d8d4d0fae24c439b83510ae63c5a3ebc59f0e4e159a371ccbf1942048c3718cc10f6a32d490a86f50dfa1984a60813d1c251b8e5768cbb0d521f2c65a86e306be323a371d21503c21bf43568edd248d12c6104836515010ace30787191da10a9e30787190d56300c34a420980aa097c22b803304122ef45f78ab517ea2fdc0ba8697054e1b8c3728693115616ea153c877147e205c74c420980aa00cc758928104be115c38682a71c7e418c15987d720ae208410485bf0c2a18b40fd827d0582324433042b38e1a418c71f8bc5181640ac0ba85bf0e9e3a7c45d42098a0a1c341fc8209157e12c456042098a0a1c3410482b309631a5c43e88070b1e1462159c505178e05d42c78ff284131c345e48c2302ea1a5c91381fe80673ac4940847704fe082405f80cf01a60a7c15f82b505824c24a728027002a0fd41f38141248e18b41498eaf09aa12343a7848f09721a2c9ab85b309564e1c97882b3006e00ca104ceb1250211dc13f827d00260094014820903f60504a72862d0182034427584cb0922124c92386dd05c61d3c1e584b90d061ab49ab946508f612ac22c803709610e261c3827d01a653941fa948e854f1c34758928104be115c153838920c61f5c41087250cf22512410c70d09ae306c5e3869502ea21243ee81fe8faf135c60643898cfa0e1c13e82b51d6d0e1e10481fb0c510a9e5e28c0b157a0a9c0ba88210fae3aa41c383890e520eac1798340854f2f146058abd02ea07fa137c27d0052539202ac25f08ae1d147f5805504de0a9c90a88d5074e221c57848d597de34045fa42a78e8a23545808367054d3b86282858b20260c5c40d42a78e8a2c048209215054d2c2655d83a317a923ee47d8ab6854f1d1c3488713108a21ac4038b090c2a3b84282858f054d3b86603858b19ef19c47164b098d2221144358b09119a2c146084b09980e30242c5906696032c041d38b15202e48545854b01984233dc90a8c1691ab1d1446a8ee1074e2c04282858f062e206c809921516113b8690a904a91ab308c1d38b1684df09bc7f5805504e21d1412f845720861c3c77088d51262135c6a293e9242a3532498c4d71ab52356577928108ae357446a92151a9d23563898d471ab2097c46a85cf0b2a41ac43488671032483c3dd875d02e20eac498835118c541ae716866306a220046314ee1a0863fac02a83671dc141a69f38b06a0cf199438a4ee18e1e1d1412f84571dc2135c6bf8b150a0a048c834851b1006205c8099066a0d31624833d2151b153b863a284571b022c5c09187cb242a3632582c7190d561a5458287b707563b82582c5050c1e1c6434a884510921fbc3ee82f3160a07fa821cfeb00aa097c22b8ecf20862fd426b8bf6a0c72afc26b8abca087115c12f8feb00aa3b3c71f87452086485482b505b8ce21cda82bc4d720973054606858b0b9e0534809504388ae097c7678e3f0e8a410690a902aa07f21ac3318e2ca07b0d0c81bc1cb021a061a815c7131816307c9f38c129c7f308c61086971c7d409e30792a2a04303d427e4da18a0a211442488070fba368280fc3a7073e2ba280ecac107462f6a577c4cb0d75221e4438aee862f201c18b851aa02f23345814f17912231823dad0130a0a162c3da4da183fe064c28d4cf7919a303a582c171071d2bb633c861503212b9e33c8e4a8a3b15cc66740558e8a1d3c24885bf00aa132c25f80c11fd6097c22b8eed19ee14743878ae71b421c3c46a88cd09ae0e9c57648d5a06a35546a387190d2a173c46a4ae79dda097c57386631e2d2b9e3878ae72062405c34884d7108a21243db83a70fba22345828afd03fe372430787190a0a05c41d587ef05e60e3a80bd0311ae6361458485050c1e1c6434a81231807211440387ed0a3e146c215863c95cf1bc434b86910d4e405a378c6f1161e2b9c58046f182461bc43e5d0130a0a206c4038c028de3048c1d38d790b12183c38c86ab0d2a21143e588070fda146c31f86f104720c6a6b6c60f147d147612f8f170cc614746b64f179082189a28ec70d2052) (ReplayFast.packedGroup 6 0xc5458887cb9986539423984eb15f91a56282870d0c1e1aac38c8e130d2a211444487ef0f961d6a588c3150067246c0198b0ba77a12fc57ec4cb1cb500ce2e3803295e3205c3d08c10862b0c54551c8fb19862bc423948fb9146246c2e085bf11f64ef2451c4bf1b410c56248870d08ae228c66194e508e613ac265891b0db2171c3318bbf062a2aac58583a50b122c4218ac70d15fa0c5455183a50b1e2c4257ec70d15fa2a842c583a516212efe55b8ac120062ae234ac60f0a0a1c3440c8843289e07fc5df869499e7223c77048a391460b8c65087b52779228e386928108ae3b0c4518cf319f20e7c3da93bd1a5212fc26586991c8e21dc7f98d8699e71c3494084570f6a4ef423984bf09960f9c7238cf30a0a404c2e787dd111e3b8467f8d2f073e48a2770c6ab0e321d62679cd7b1a421aac1fe84d923ad228e770928108ae1ed49de8473097e132c1fa8e471146198c7c086990b1e38b41b1886920ae33ca7c0c36319913b8694084570b160c543da93bd08e612fc26583f51c8e228c3318e2d10d2210c770869906c6384c6754ee186c6331a761d28108ae1ed49de8473097e132c1fa83e71c8e228c331900f1dc2303c60b8beb1d86173c1fe91da9dc33fbc2c590031c5a2f8460488690d32415a71dc5051bc91ed602a80328de70d4459d468186a22ce218ac5050e261c3480985cf0f6a38ec3ee8315111e1a043794e3b8e1a404c7709226960b0d7c67847cb87560bcc1c64491a502115c2488b051986539423984eb0996391c72d8af11c76048c1b387ca9c77302c6108c13183216247c090128f9735fc3e58d8a9b4313bc9de4b05831e00cc5824bbf84be3682248c491074e048c0c7870d2502115c5df803315e20d9c661891b29ca12342658e471cb638ec34d88770f42384c6bd87cb1b0d38ee5ca87cb171932be07380aa977f11cc661818f160b4ef425f88fb89961dee1588473004e0344069877b07ce0fd47cd8ca089231d1447d8b05031e00cc5df874f1cf21234248867d1cb62b9c0f4ce9903d12efe3a288fb160a063c0198caf0e1a4a0422b88770f42330c48d94e5091a132c72d8bbe995f1a6c5978cc30cfa1d3ca72848d09961b625dfce471c263072582d3bd08e612fc2658e3b031e4ef42398027099612fc06880d30e1a4a0422b8b05277a132c25f8bbf1cb640725dfd3bd08e6330c26584bf2502115c43b8bbf0f42420a5dfc473004e00a49de84cb097e034406984570ef6097c5df8e5b195e3072768c5bf1da136860b882f3072523ee0c788fb212200cc22b903f0752368281fc8fb2122063c019903f0e1a21f44358cc31236539424684cb210e1b6281fc4570d363686661891b29ca16fc24684cb1b422c9c36c881b0b1640fa848d3bd08e612fc2658e3b8562330a6d0cb2520262c9a3bdc1870ef523ee0c788fb00662c22608ce131812404c6084b09998638eca7248fb88ae4a040c793bd01a6034425f84cb08e6009c582909111f6391c5848e130b1e3682848c47307ce0fd4386887d10d6189c843c6630b1e38b2841ce131c8e2f92582c1870e1a1a645f08e4717ca2c1412f877b8ef60e4269ec8071a7a148283fc30713260eec3948781068141f62e88758a0eb1ca41a0506b81262b02834c60f0d5635ba423c62f0c52102c423506386a2317282bc8431c253a66a0686e096231a6c3ca8e990cc619dc7178b109fff507437047db8fbe1f6c3e2871b0a0617447ff504b8e0a1fea821c72d068941063938740a05719f44d15017819e078a6f2c70d1bc93a463868e910f353fce3d08e129fd7264c1dd8eba9e2f02240cf4f0d86ca27e2748c7c51d213b46277860a9d871aac60e4ebf89de1b6275dc7811d253ae63558c109d472d8c5ba86991d453ade02380b29d670d446244b3786a22cda757c5730ea93aae37d873c9d53140c28d48f187e623c2751c7951d331edc7094e5b8cfa1b62723c6771946196c36f880127f138fe1a88b34998700a400a8cc29c77034c06082e91941384e30786ab0d19360634d8699163d35b61d483a3163935761cf83a516a534f62b987429a270c1c1dd838e9a031eac0cf4cc387ea0f9c72d4cbf881e18b265ec047015932ee3558bd4996f0d2c62b4caf8c2a19dc314862704320f9c936846e9947185433b8628994312fc7864c9987760f62647c3ab07b1300e33d8190977f1a646b64b0d9a26148224ac72b0cad0b963a28307193107a626586be806700cc58680331602246c2df849505320b940f44b1386a62eda3bdc1870ef52c3e1d88c5a961b070c0e3839096031d141718299092a1d3a57cc2c70db92bc62df891a95ab12fc27e426f817e03041374ad38b86246a51fc71b0ba64dda4f6d4e5097e129a498c0d1079913fe2f884ff0e6d22ae75f8eb89093009ca7247d7820e04e2258c0d102ad00ce01985c7015212c43e887d325a206cc6d3813f053a004c3eac2b504f91f4e012802704fa034ca7247d1819e0344137474786be340a378c81910a91b8e2e7868a8d23369c96881b2855f138433986c8803b007415745bb8a1e00aa258c05500650e2638e83b10eb50abe06694e484130dbc50f40558b8e246a019d28104be115c02a8eb128aa082415380331d560e9c1cc8ad5055e18343078ad915da198456f86f51dc2485456b42af8a0a0e641d387490e8e1a4c42288490fba))) (q (ReplayFast.packedGroup 6 0x16242f648319a52482c6ba92131b151ed69348ad324d6434438783071fc61ed44188d7b04e73684009802904e6103c57e52758366039c0574d7b8f361f740b88df51a42136486a8a8290634344387879b0fba0c1c3a28393071a05c41d58df51a4235ec1fe8589191214046f247b5a1a21c3c43b87a10f361f745698d29241635d46c5845d07fa484c3da883124e705c433b9254a4d743443878d491aa2356c5bd8d11074a461a934c9930f02344c0c2818307763a4c19f872f02b149962829212a4c7004c014840e8ac31584384526187fa331a92bc5011911495690f87fb0c51322630a8c88a193432434c869b16c937d62828df4a4a3494434c869b16cd494669286a11721452e30c8617229549361fe8d1ca497487c313862908064a248a54e7b8b2247ba5bcce7b0d2e1a6c5bc524986b60db45d2523da502159a052c5c7002a029420589eca4771a9c157523389c20e9486c52278b1231f26bdc70f1afe2e346bd9225874a37426a9cd531ab1488e1a8858b23f939160c281830106186430b926d1c8a452a910c9552479487e38286191b41485e2ca8cd6a2d30e3c1c89169061a45b2905cd750a0a3542904c51f1aa1480e9018c170b122fe2901c5950b1e2fc28fec58f18b9442e1a6910aa3df2a242c48a70a3d70b546ce4df78102021c05c80c71bed476e2818de4a347468c60651698106005c8b44e65a3b616242ca8a711cca34fa8edd1eb0b1e476a8b6d16d229547ae69c85831aa147a620f865aa3cf020c0108da0a3b715dc6b5401d817600728ebc159067d0076066801d09fa127a8e6c5cf181547061d09186a37f2c7c1d08bcaa35f2c941d08bd0a3472c946058bd118120b5427086a5235116e62f68f790b71462e2cb857d142d2fee2e885cf17f52c4e5898bda9c8b178c722518996560e845eb518788ba1a4a8b6c0cb04ed19c63388c1ea2d71a845f35169871e0e44042830ea2b3020c0428390a2a302e406181eaa2970c3c01581851b41450e2cc858314e920c64188d74861f0c34187802aa25f020c04081b2a23b0d941a68a2689634a049de84b10ae14456270920aa2170d7c62349ed93da12923bdc39f0ef544066378c4f10ee205c9094907880e241a878c6a712fd23963a2830d0c321c22418c70f1b1a34a45ca845d074a136c41888e4a1cf117446650db8cc64ab286cc2d31b39425684a86990d361a5c5b650d7906e1d62208c41115d943562cb8da49b93183c35589bd1b91434e8698d7d0d362e2a869c6970d3e2e22852d0a50d361a5c5d050d1a1a21a6434d8b6ea1a32e7c3508d32a19f19e492c50cb8d524a4a864cb890d423472666cb5d0d423332862cc6f069e29fa861c34b18dd1b3626d86cca17b0eec74950b98c32185449150af8d4e117490f90af0d1a097c1d586ed072205c490950b599920e24627504b8c4e412c3174c11898a13f2583c5090b3a14d2332c6a90cca1b223ddc65d0cb21ede267841e8f2b173c4668b6d18222e62349c877102e1e543db85cf0f761f1c0b886ed0dd21a4c9bb825f160d3fce1838ff2a15f1a9c34686e70eb53aee1dd89930e5e3aea80dcced02ca406a856c2d50d9942966c9869f173d354e6a290931aa542763fd862ca12b425469886a11739425e1f38472929f1c6435485d1129d425634e869f16d5424e2e78eaca10f05c46894aa3954633b2841c3a51c5d415e2b98538a07f01140555015873e0e945ae483da41e20f2769cc7b069e2a12671c3a5154d2d663a28ce28ef70e945ac403380661dec569c5c512351dee56993bd099612fc3bd8ed2a01f0e9455550038b9e3b827f9cebb07193fbe2e781969fc70e7c1d28b609f371cb430e87089f03011407480aa9e63174c2e78d6a9da72b4c661847296171c0c37c8b0a9d872c9c1d08bd29b430e4c1c782bf04ed35b626c85ec99c70c1c4714b0b845219821dac70b07692c1e1d5839095a72b4c0194b018c2a19dc31347cb8e561c223dace131b0d123625f84cb0dbd00ce019848d0f6a2c043e58d5a96031234019836717e91ed63da8473198600cc246847307ea0fcc9de84cb097e2fd41588cdb06c6356c47d8fe2891b12343e587b51616123247dc745060e1ca4384448d8066115c47d891b2122123458085bf19c633fc1b38d4916f635445838d5695fb2bf413b4cff97de2c845f88bf3160f1a6c5834b019e622c02584cc5f18b63174583c5cf15fd23ee0198457161223ec66a8cd70b9e2c1c24687b519c62d4c66c869b15fd2c1e9408457277a331425f84cb0d32391c57f8cd891f72c240198b0711f633fc246c48d123533fe0198b0711f6115c67183631a9235446ab85cf0f6a2bfc34d8b7a99c74a0430a86771c8e189c265840329c923ee9408457277a11cc25f84cb1986391c47d83631a9235446888d570b9e304634c8afe977f4a3c7164b11860e0e52583cb07161323ec5844b0780662fbc5f8928108ae173c58887b519862c84a72869b09d6132c5834b11a502115c9de8bdd097e132c34c8b079c8e2fcc57fce1325f23b82551c34b18e521162818d64892335b454a83a115610c561cf83a7074a2a6a019c31500661f2a18acaa3062908261048bd6862b0c542488457108a330ca72847309d6132c02a86d9160e2bfc58a866320052bf630c8ce2908b0c5422b87b5277a12fc26586d90562198c80a8ed2862b) (q (ReplayFast.packedGroup 6 0x26223e3cb7921a61a5c34d8df50b9e2e643ee8cf28f3b37d491d8b8a8ef71a94157475f90ee1e843cd87dd0f2e21440b58df51af21a5435389bc8d0f21dc3d0879710a205ac81a8d55137a336226bc00b0cfa015427a90950cf2198c0ff870f15a61e5c4448d5309ae05c436688890d0e1ad40b285b10b96173c1d8901b1af91b36569830704e50596366871d032e05943ac46cd99063ab463f468791121a1c5c48b5d1fde2cf2343c88910a216c438e92b90eb6173c0b291151af916c66398c83212631fa26bc7970f3621443ee8df51afa35dc186c6a9055d07fe00581ff0d9a215402a925120fe2b4c3bd879d09ae0e945b38b7316760bd45c2870f08ba0c349568b8e89af002c0ff86cd00aa21543bd879d24a241fc38787970f3621dc44487dd0f421d7c35384d7215e1c3c3cb888918de1c743ad873d07563eba26bcad3001607fc366805510aa1dec3ce875f0d4e1c3c9288797111241fc6848c4f0e3a1f1c3ad83ab0722346412f86870b62135a3afc70f0016015492888770f4207fc42a877b0f3a4ab43af479da4a21c3c5c88d89074a1e5c444873d0df61c941c78d8307563b323bdc00b03fe1b3442a805524a241fc33186790ef60e945b38b9117262e3c59d90310446136c38c860f0d9218fc3ce884e8ef7002c33c866303fe215402a92510e1e1e5c43b88510f421d44818875f0d961b2426d82d316cd1d7e92889b48ea349445c88d251b120b4c3a846cd80aa49443bd81ff0e1e002c366885513721e5c43e879b10ee222440387dd0f42494442a8ad3166e20c43538c03216a42bc3af4c03a43e0c1c5cfc7fb1b42498c3154831a4a221546b98d27136a1c944184b379a12353c8578d409373494400586630cf21e5c3cd887710a222243ee87a1137126f616886ca937340c44da86cb05a62d9c8578b84936b35cc6938d8508ba384a43cc4f505d62dcc6848d4f05a6136c8d448558cfa3aac92a46cd80aa49443bd81ff0e1e2e446928cf510fa201c3668d8905aa1d445c88cf51b120b54692877b243e1c3c42a825f243a0834314485599ea0e4c1838ee48ea3198c26d8d9c8d9b2b4c6a68d25001619f46b8904b10aa0fe49468d668d1b032406583cd22d115562e3904b081637dc92541ff8e1e002c569817103fe41fc02a92511da6155434683a516ce2e1459d845d05ea0c347768b8e8d1b05c486286878e1e1e6c3ee887d100e141490991010b6e0bd42e987c11a2a348c39386791d8a21e22aac70f16e60e943cb879b10ee22243ee87a10d1907fe0b8870f00162b4c3bd805524a21e5c3cd887710a222243ee87a10aaa1a340ff81430d0e2e146748d731a320b5435386cc8d0f1ca4183870f0a0a484c5b3816b117a348a0ffc77b03fe430c67441ff8e1e1e6c3ee8797111214140ff92130b6e440466490b50ea21a1a43cc5052426146c0908a5c8d1b3504684921308ba42bc37685071c26353c3468d391a961a8c30a8c031602328c20d88788aab1dec38792510f361f746a68d7119ea14142db8ee519ea2e44387877b24a221f44038d711a4a174c6b388551b120b543cb88510e8a0c1c3668d891ae2174c6b386a30d52360c33c8c8915da155492c48558e4e19f4418c7410ae6209a3afcce9071231ba343c6871cc51b9e428884f1086483c3ac875f0dce26f23e3c6a70e3a1d62139c27307251ef61fe928c8f6b19946d490668f6321bc3d9863e8de72f7459091c117991a565ab816b19d518465b2816b1a3516e630a862a861b141434a825f056505ae6e886ab0c1e26f2005c0550016360456992030f6a18441868beb17f2303c610850502d50c36005805515a61ed43089203061a16e41ad8bac8b7336042dc86f18a0a0ff426c80371cba117440291cd10a916e61ad8ba6861b002c02a8ad324062b4c5f78bdd17ea117446a85b919fe328c1868b010d03013c10e46138b9e1bc43e34611975e0d6c60b400b8f6a015400544838b1200de1fe84d9006d05ae1fe84d908ba00de28c84830f622022005cad3166e002c01b83a502d62e345cf8b6f062f141422e858907fa3fd20b5c3a50d0205ac282858b0b9e0c5c4168d6c82d70e9471f4037806e43440b5834d18ed05ae3878877241e1e6c3ee8df502d616241b9c3fd1c7505ae3878d3318ae1a4c38e85cf05ea05ac0bcc6870eb100de01b83510237046c35086991679046e629869b166900de2c5870f0cea38ba005cad3166e063c928800b074a1bcc5ca400b8e1e0dcc3cd87bd0f8a1f747598c7d1a5226e44da920b1aea362c41882f507fa1c74914885b08ba121c90481bb0c26184401b811b02f24c940054eb3a4461c3c3cd87c506a2313c4138c6e966f3f8c59b8c5b06a2352259bd0631d660e9459b8b7a9d671c3c7598d5b230e3442759c70f1d660d448c38c60a0c7418c350869916ed418e686869b16c53f8e8318d508f6b2b4c3da9203060e01542dc8fe31d9e421c84e9269235d42767679087213a206c6fa81711a2646248df845d202542767679087100e397493483fd237d421e6c083070e8a1e6c3cb87dd10d242748438c0ea13b36046fa8e3b02e20fe490f909ca10f2f841fe92c51bca495c6044d819b0245ac5954fe397c6301c609925108ba0ff471d8ff7210e3b0a2dccad317ba2fbc5fa8bf108ba173c26c88d519fe49cc2dc47b580aa0d9c3da4d7b89b2) (ReplayFast.packedGroup 6 0x341c1878d471a8a136435391a883ff425417586b503fe34345bb8cdb14da13646ac83a121aa0b540358dbc83ff173c81a86e7055e117426c88cd1dbe33742aa418595a61b340b88301023619f433c86630e1a061484a86871379061608d86630cf219f43668171061a061466383a116c9061608d86630cf219f418086cd02e20c340c181850906479c1fe84d9069607fc26b8610861b42540bc8df5103a1f74363888f06191b9608c92b28d9b0c043fd92708c2349c41098611245d1a5640b85b68d2711dc928850507fa1a347fb8de508ba33d41d08b908d1b15dc2c88a748c2326c430846138afa165c53344d78a1e135a308c30123ce00ac8b680cb079a0cea26bc7450e4e391438444838262086c191434b8b12215c94641ff99c20e845be419788ee36040cb8bf508ba1bcc26c88d519fe1b947578612832f11dc6c080a482372b4c4f440a58b121bc200ec0a515a60c4c0ff811b074a00745c48b7702f3173c01bc3fd09b2162495a8e5c803b046c0528ad30626002c00e81ff074a1d2401b8b710b9e117457f92ad16e900de3a4803708ba14142414037874a1d244b9870f16721c7417a803713462df201bc58907fa140c3ed85d11c6e00dc4478178823702945698313001600740ff811b00aa065c387834b20c6351443b87970b9e136440b882b27f617b469d857320810d2e1a58df507fa162440d88071cb90d2e38790c9249a21f469e81211501046e56983130016015400e811b15a60c4c00580a50d3200744b981ff02e24ab41a584d708ba0d3458444d7869a316a1a5c70f0d321e5c4158877102e49946bd870f0d3221dc3d0920f0ba21cf437d87271b92357a052cad30626002c00e81ff00aa25cc0528d0d18a634745b5871d074a135c84a885502e20d2a26bc5cf0e1e4ddc43b83ab102e37d40b88faf0d190e262e88eac814b4ab402a80a5032f05c408dceab032d02964b9870f023602941d28b63166a0e245b2411b8e1e4324831811b0d360e266fa85050e3a0bd48138b68814b1c3c43b87a1014a3aac30840a58e1e02921a5c70f1a3a34346298df50a0a162417a871d10361fbc403860d11d50076005801d03fe19f402a86790cc641fc569834b074a135c1c445b18fbe216226bd0950cc6135c2d890e7069a2ce22d8cb8b08ba1e5226bc4d917122e7459e8b970b9e1c7486543898e1e2d8c5b58b3516da2d945b4850505ea183c352892886972b4c02a867d0cf2198c84a907f0e1e1e5c4288889061a0d2c26b84df0711135e38785550b12135a2aad1871a8d135e26c870f0f2e20ac2f684d707fa38ec1a68c7489af173c6a3434b8e1e1e5c4448d5309b216246d2430d861a1d7c1a543898d4e1b221a5cd1f200634b2157d035055e343a186cd2b061a34c2187cd4705aa2dc20b5d275009206ca0b2c79710a2059426f82d71b39059688a877b16d100760ff800b15a600743a483a5073e357480a8b570b9e01545a8845d2026233457f881b16be2d6c4038755160215cc1fc8e5c803b135c2d886cd02ca135c0ff801d02d5065e90f8b9e82d71c3c0b590950f2e22244288197069613d4187434b9af231c467586a707110c3e35a86ab061e33bc66384df0cce47fa187c389167226d463a41978d26173c22e8ee11996065c628416b95a60c1c6018171212a21dc3d0879710a21ad427a830f0c221a5426c816b1af22e1c35390ac82d71aac0b591ff0cce2e2a187d095014b1e6c3ee879711121a4c2e78df508ba3b84685401d8d9a059426b81ff10622b4c052855502e21f1c041801d1306100c3878aa30f3a0c3c495834b12c11e7638788770f421e6c3ee879710a21a543ce834b02d631c24c1c70f0f2e1e6c44487dd0b9e37d4770903518be0e2466c48318d9a059426b81ff00162b4c183925502e21f1c418401d814a171c00e914b0c4d20c6183925502e2479c052870f15a6260c43b87a1161e2cdc8a58e4510612cde394862711f60fe42808ec51bc92c3e5b8816b1a85260e18391e70b9e1e6c2fa87dd229616dc28088fa8d9b135c00592ad0e8a002c3a785c702ca135c0ff8ad302861b3438790c920c6046c34c869b0b9e141417a871d16a22da44c181968d9b1c3c3cb879b10ee215444487dd0f4205c438786cd0e1e2c3c1a58eab0d292c3e59c8c711d5605aa551cb711a8633545878dd08d9b1a4c6fa85cf08ba33140cb8c4882cb135c0ff800b0b620592346c70f0b9e1d042b9835c8b634ab400541658d9a1c3c551868d212a1e5c44485b102ca0d2c67641658b9e0592346cad3014a15540b889bd16f2434c2e78df527a605922aad04b0aaa100c3464aa38d9a2b4c3878aa3212a300c0b889bc95470c1c92a8171014a479c3948ad3137a2de486985cf1bea17d440d914b100e189c1fc8ec51cb926f63cb879b10a222243ee8d531bea35f46bb8ced171226d633391148d9b2b4c3a2874f0b8e050c3668ccd0696046a366c85502e21c3c3cd87dd0f2e22243668df515451b366a28cdb1fde318226bc1ff0016198c33e867909ae1d241d2839f202a2d7c5ad86a709c21c6494985cf16ad135e005867d00aa135c33181ff0d9a1c3c84a879710a23da43afc6a720191b36569805509ae002c33c867d0cc607fc38783070d0e05c43664687a12a1e6c3ee879710a21a1c3af879c8d0f1a1c7518b6308ba2dc2418c5f50ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c495841e988f014c33b8ca30152311a686c0530cee34342038d2309323452691cd0d080e014c33b8ca3188f027410882951a46311a693c72d198e1c22623c6770dbe13dc06984c10cb620041164b7996f2311a686c0530c2a19dc65185a30e56343414a80e905d21acc15b86589a1b014c33b8d0d00a6168c39586150cee0124054809d081e0f9432b8d238d6213dc3704d1b8dc23a64a034d19880e34566ea80e90dc1343624c86e09a170f946744d0985ee3812683c595228514667168869100a33e428c850319ff0db41b38bce99f30d9c1b68bcc994b337c1d78ca499eb0d14679c1110e1133c605f80bd079533be095832099b747b46cb91fa80a74edc029804919b603a405784931bfe48aa676c72f08c933ae715862899b7014c66d83e70926375406094e499d30c0c182802a996f101465b4cdb80a6336c2e38cdd09321b72663c309198d2c2602f80cb16113376071874e99b7014c24c8dd519b3243c36e44998092126266acb950b122dea669c0d10841332e2af8c358aae1c22578c37f1b3d241e5788c72891b2e542e78b8c80a7014c3128295186a36642468906986b014c14a86250422027405493b7186a332c36f84f701a608bc5af4ccda40a471c3ab9200999731bc5af4cc9898a13da663c30b0055130e26184f698df0b141174c3592721b6c071d2cd0059014e0549097009202a407193b70102014c2028c6f12723a743568cb710f20d9c1b68c34996f04d46324c6f80a631bc65b4cbb8d0a1d3a637c5c518dd32de02980490152038c04e8eeb0b8a027405486dd0e9e13dc965802c988f324c1d98c46836313642fb4053809202a407193b7081e00a40d88cb7052e014c13e8939057e00b265bcdff0e9d014e02480a9081e00a404e8052996717446b241b1815217040d88325161f21e41b3836d161d31ce73d91ef0b2e3542029c2970dba014c13e4c6f816e1d3a632c81106460c0c0154c5b89ee1b72624cc430d56310261accbb17ad1df66598cb488ab136422a40e381c60a5c36986290dfa185c61a40e38582038c13e80d1099600a43be802d186b00fc2074c038e5e1444185870897c3141c2e992be97bb1714906802b025a14da53acbeb182e2fe46078a75006d2c4e5898cf8973f480c1af8b6a96fb2df466f4b9d815238e25ccc8910e5e2e5e383834097270ebca214b8fa44e31925b5cb6b19be162467c4b6b8b1e485a589cb6b162529d660785d31809295e50c85d3142d1a4e3498a7f0ba629d2309c5890c2521e643c835f06ca295a5c5cb8b06a60dac51c4b8b988e0d6452b4b7d86be2fe25bcc3b1075e30d25bac15518512db66528cb1193a00dc65c4b6b99e2173c67c4b6998ee315c632803718f92d7e6d8825d04b2091c7a74b578e522d5a084c10902161c225aec6790e4a19725abc30b06812d462e384a4967b034406081ea96730d6c48f4b3781e60bba589ccd119e200dc66f4aff89b22bfa587cbd317a22f2c0bc8bcc9613017406483cb067d176e2ed81550ae122e645c898295ff0ff42c491d29307442c58948b986ce492243fc69d11710ef61de887e92531a9c94948f1930624a2475c8f10b2223aa578c58f0b3227f2551c58f0b3229b24dec58f0b32299a4dcc58319a526d63318742930716442bb8a7892571cac32c49299a76161453648f19a7e161453848eb8aee29f246ad0ab1e4210d485346af8ada1abc2b348d386de2f5a466c45d23e522c63a28939001521e65ed836b1445216605f80bd07991d1e3a38c2090af1bec39f4855a206447c3449126909f0f94211483189961d7240ec2b90799206e3968658902f1a9c6d68e2c8ff71a946b746958d2a21da3acc71b0a9e1d623f9c0c10bcd1fbe28285071a7d1f762e285368fb703f4a0a44b182ca12c23e3c72b0e12186c73947a1880214ea2a7d3cd0a9d1e760a2833e8f2b334465b8bea8ef73904427475f8b3a1d023aec0870fe51d462ce89688de71ea43ae46f1916217c2373c5cf0ba2358a080c5cf02011b3638d871d17551a4e2e785d114e51a1e1af911c8d03165c2f6461186b228422aac4cb11e2539226bc56b0ada13342f1430f87fa474c8e7847d20210c361628902855f1a04313427381a213da0ffc50f245d06a61ad8a26830b16c42f6416589924ef208dc2d30d95007628787088017015400e800b06022b4c3a2874f04e606a4190401d803a2b4c08d86630cf219f40b2907f00aa425427a8171032e06145f18c13180e305422e8eb909b62bc442786c8832f2f745f78bf508ba23520c2c185239a2f9c01b8c0a830b425435a818517c22c946068c09175a136481482d3044646a47459178830b40a42e780a517ca2fa438c88d282e31d14180831f06421fec0d4874e82cb01540b8811b0cfa19e4331801d15a605946098bf11d861c344dc416589ea425417586b52346065c5f48bcb17ba46fc5f3870d02c905c602a811b0cfa19e435a8ad3030a05c46a6903510f105c60c2811b0cfa4254331870d02e22e146748d191ae60e8426d91ea82e3046c0c2870d02e219f467a8b9107421d420b8c11b0cfa0c040c2848324a60bac33c86b5206205c45b38cc91a4e297416a806b1f0505c60c28ad30d9a05c41808483023619f433c86b50d2611741fe84d708e6103c8e84185823619f427a8ad30602120c92982eb0cf21ad40c281ff19aa) (q (ReplayFast.packedGroup 6 0x7542e3874d031e36e41eb80d9014a086c19092b31bb21c1c37d830502ae0c5c26b85dd0d26471485f917b21d202648c840a581b2424405240d9920e31cc2c788270ef9029668685ad01b2434415780a506ca305a052c36501490c5e0ab8afe855f0c5c54440d98ad20abc06c8382855f068c4ce81fd103e32246eb41fd8e0a07f415740d98cc619dc36986d706ee03622b4c1a302ae0d9c57f8a15141a287c4f984fb141d0c660d281ad03b6171c01c8d13256e002c171829903ae0f6412f86630cee0eac375856906320c5c5b8c35916db0d945db431795222a0c538831714c92bfe733816902c23c9a466c0d3058e316a413c39b0e1608341658aa320c6098490d477d8b2a327a39ac5e311210e0e33186770c4a1b4c36b8e2d2422219c90792c107064944413877c87071c2c2e790c907061cd41cd8e2e8fef072c0868156834700940d143199a1a305c6c58c7d05ea0c6239acb7115fe2d9201bc039035e00dc48d874f03b616b403a86850956138c4838289050e16cc2b282df04f106861f3802a806f06b4192803681b3494441388cc806f06940d681db0b8e00e40c78b6d0dd606bc03a85ad194600dc0d0862903ae185c06c87f701c9068633186d3013f323c04f4037a12216b465180370c521b6c36c861905be0f5c91c8275045e333412981a0806f3434331809f07560f6416f86d704f21cd41bb90d1006e029410783a5224e1d5c1ae43779c5a21c43ef85f10b9e1d5c864838321d60ddc7174735a4a22334413873496db00e40d7800a904f1c2c7168e2f10d220141cd8b7316ce209c5c248cd992e32a43be88cd196921566588d7f1a9213ec63b4383992a32b465584d90d5647e2159c4730c2e0f9c316409f9a1a027c90182b306ce2db2159c367070616246a4409f9a1a027c92888551b1632e45ca82b3182d21569088e2f0efa2d1c696409f9a1a027c868803707062154052409f9c5a4844433920f2582173c04f90c921062e1a5b6ccd51b1632e4159d20b1a52361c6ba826105ee0aca5a3c3a507322d1a052cbf917d6029460749c3802600a465f4855996234246bf414b81f6052a0d7c2e3053900e601c81ab035e4f7c3a74319a41634a46c38d7505671174159403980720c642e2874f0dfa21544b29091005a4edc27183d72625215601c81df00720c642e2874f0dfe215407383d7035614ec312840703ad21562e2874f0dfe00b40d58c2b21210c660d783188dd7480c1b38c728707434401b85cf16da0e6c9bb86eb0e320e0c6c747359b16348c42a4569a42238b4433920f25820d9c04f8f08863315a401c93b70e9e138c0ef93b70b5a1a149018319035612e22b4c1af0072077c01c874f008e4edc2b49091005a039c05782e31a32075c2d986771b9608fc273456980721d3c02393b701520874012802903f216b43428e650ad20f5c0ea8c7313861cd433b847093873a7437a86ff138634c40fb8d3d89d61b722b4c7010dea1bfc1a0802d03aa055c93385689a770afc13e4d319cfa1fdc2b34d2d87362c9a01bcb6f171a2dec24680369a472e541078c168343440c87c88552066431c0d091169a374bdc70042698d1209a268cc0d3058e332627b82b094eb00a401292d1260e0344029d4e5005900e602980390b8a21e409a88b18a761e7e383832083bb0d141a081cf02b100e601c874503ba0c043cf832085272e541d0829286e716548fe41ff83fe2382149cd291aa235d4350837283ff33b40ff41dd80721d1449c8a75116100e602993b7052600e443c89390e02120c66486830baa17040ee80af093e115c68ac4290ec11fce05e87f2970f2e243558b869a1b1c3c76747db85561f6a664c4ef1b3500e6664829300a6020443c8959008e1e1c74e80390e9d33be161822e90f321e466cc36d06ce0dc45084c498b5a1a123edc37f0fb51336266842098873efc8d6824122f93096612835b188630dc61f8b331892098426c918e91c30bfc4704cc98526014c5808cc916d60db46394cc9802a33bc6644c47988e3362677d3b70b5a3376342922a99b31dd41ad8c489993366c05780e919b1311e1ad87f4903f207c19f47f5987a173c61f47ad9ef6467421791a0834303f40d0429380a62c049db827f01521fd462385c112721bf4316847305260a5466e8653005a159436e85b30d5a0f1c3b182a1076e1a2419384e70c7207cc40a87ad04d1311e029896f14e9270e06780d308424d62422c42d1f451b7e1db87f70dbd1fbe3f788451a911fd6054805316024edc01386170c5a085c1498295188e170449c86ff0baa159428c83f719ba194c01686ad0d124c1c3a38cf915461a144e187f506da4982623c61700a618b410b8a7581522c3a28ccca12779027e8e685cf0d563022029c0530e8a00fc02987451272002c029874512720124054809d081e185c04f8629052a075e3708cc90db5027e029862524e2198c02480a9081e1d1449c83f911720c1c1f5872f1cca146453a835f1625014e0408053194619dc04f85c1188e0a543a786db1d3a4fc435981d6988f126468d409f80a619dc62384991a323434623849900a619dc6518049276e020404f80e500c20f943c3d22f19d233ba04fcc470932014c33b8ca30092020410e802903fa07e4207809f1a2a0ba436f86b111721cb41a087870689345665181f90052185433b80d30d66) (ReplayFast.packedGroup 6 0x17448b8cb10be220a490793c3075626cc74349179972025243accb30be9153e4c485f50a9e24144cc83691159153e4c485f5019a03242f2809500ba21d42a788c50b02058c85f454f86ce21d42fa809500ba245c2bf854f217d252e04a896b0bea1c9c2e8895e8a9315241b38caa8a9302544a58905019a03242f285d1136e02544a589050ba2033406485e5195615fc02f805d00b615247ae843b110a32fe1d589b3067e23da2a7c16311311526388805d00b632fc485872d11ee153c2a48f29087623dc4d98884997f18ec765454f93664b04197854e9957252c04a8cab122e241465cc5d10be932de1969148996b10bc8ea498993120252659c5d1115932ae4a58caa996317444cc49b780c2017c02d89b69957025406680c90bca32ac656c0950bea26262e885cf131132ae030805f00b626642e8834d12821cb44e38413136f3e9412291649367017c02e898d865a0cac84449818b2a4904962494b8e5e1c9c4a58917069a25024a5c72f06ce24be1ad88f69167017c02e87050dee0d1204ac095125e0d644594095931a26dc0a180948ee71dcc39b490985c61b6a04ac095121226cc1b38b5d136d191e396894a812b26cc4c08b5d136e0254323835b129624ba04ac9b316ba26dc30a806100be02541ad892e96bb1854030805f16b926ce4c080cd01961af24d5c2cb07b126064d98981136e26361b888b293030184576805f00ba016c4d586a913023d848468163116526062fa85cb00c2017c02e805b1302091439483451e563ea4383854b18522632654ce510c5931f680f901c96a31c9c63e449181522d4218ac3150921327e0828e3094eb1d1453a40739d9201cc940802c992f00a46d940078d36001a4c7c531131d325617082db01a9323e026928b027531f62cf874098ef01342074c5b860a0c823d3c505023e146c3d38e26988f0aec6e14c2b9ffe1b62612c58f0b2a3532442c8851c592ede14e829b05b609f25cfc37106ce28525c7c0cf01a21aea5c3c081010e1292422ce251f3221147df4b85890a0edc24f4b7f82a615b4266856a96e7054c1a24b6b998e33b224ac41d0d6212525b4c8c712da0d8448c4b1386de0d8c44d4b0f8c2e28962028626906320c466f49c38c5e18a430b840e916b16542cc88b493731c1437b834292a7141428f4827875e28921b9c1d307950256396865c80730dcc5c74037807200dc413821724e20c7c1818094928f143496849078c3208443144387870e09f246ec1c325a12336026813e91470c2c96848739e6232cc6ba47878c32270a348c0bb019a13da2b4c50f07ed0076397801c85bb44947df823b22f9027e5f88e5d180d025614d829d05ba09f201bc037012a027c2b48b01194619dc202840d10f204d489783210f0e1bec4a34569813e025401b8827026a0c9419092b30ad21c1c744805b055e14ec3128b5e89071a8426c85d1107506a69298684813f025401b8039104e027c0d48c730b5a2e2c43992b28633086c3c341a9807200dc413809f06320db401c8037104e06a404fc95312721c0474e848306420c7c929812b042612ac04f802d11461a440d081ec8353209c04a81a9256616b4439d34b197506a601b837103512156380874e906315dc6734827806e21e23e9c36d19c1027e06c809f0b650a2e130828a8fa30e5c58d477d8b1e26e23aec5b3013e12aa348d3bd00f214622b4c095026a44bc34885670ad11a4629d87030d211bae21089cc8d23159c29d862d0a1a48ba2b4c40d0f0e32da2b3c4050a1614ea232c72b08c912360e38cf103d511d604180850725068604381a088b311648c19009050e443a22cc45905020a2480344599ff20a1488143838b6600b468d84e286ef02e406282e8862f185c99742af8176032c1744293856a09e213ac92b23d1075e661846e80f3034c03c4099856a09d204ac0370b8a17040d6809516d62e7c959836d06a62e3a04ac1ad006e17042e385c5012a002c5878b1325660a4c1a98b68812b06b42e385c10b8a00dc04a8b0f2566075c2e085c7055e198c18b4095834a06b401b85c10b8e171404a92a5056a0ae474c83910cee2c3c959809883af19dc0eb80f50dc10c661b68b6a862f0db46234273817a09ca157c1d7121e1b6a0d7c1cb02b1026604a8099035d0a7e06793fe85270a4c24685cf10a906be1b68c2481b333c446e409581ee025204cc90f08e901e606082e8806f077c1e880390d8200dc2e2891b0e9e01e413f82e3035e4c5c14c8219042200b4a04827d28fe1f4c929845725021f446509357053e1ab496885b308f61d842f184bb00f64e6422c82d880f317143a786ff1236063c0ed81d500ea12ac04c80790b66027c01685191942101ca72853b026a330a04fd30316fe0a142b2407980f20b7c6dc9315005a11ec22b88310eba532ca1c87610952132434186d900b2116406e8625281e17549bc803b10e5026637e84e312ca0acc01683d71a3616ca01bc039006e026448d874f013e085c1719317053200b43e887d30d21027e0ea85ad013e4e9c34285b30956241c1428565014b07ec13d409f8dea1bfc07c82e705be4c54016868525021d7473284c90acd026601b80390b8e076c18c809905c6084414c827d01a60b046644099863206b40ea81db0b8e02640eb86630cee027c1ec92b3119a0f3a04cc3190b5a00dc9d381a5035a))) (q (ReplayFast.packedGroup 6 0x25cc16580170122036c003896d0172031417481b7833a3572003c0911396274401080c5045e005c06380850106198c6898e0712ba23d41cd8261036e30ac35592db000d036e331897301b5024600b8663012225cc0bdc67313a9024600b86631002024416584bd018a02e400780850042020c5808ca307f208340bd82e9043a25cc68982ff13a223d44ae83210d36098414581190aca1f0c3a78c89100e14a4280851f130d05ee00b819d1c0e2da4331872d0e79024625e8081010a02446518299001e0214010821d028631344e8895d11ea098412c8f628123031c06286ba80ef0d7c4b640178cc601dc0bd8017004245643c28090802f031c06280c3002e02e411a80011c0e117c35d865a846b031c06280c3002e02e41bb819d08be25143928df0836f3d9c31b8f4c82f706dc0bd89af097a031c06286bf12760cc4576417b82f6198c25e80850106099411a8eab07290996062826502f7198c0db84bd010a020c0bd8000836f12f404280830cc606dc0d3817b82f60e4a0dbc19d097a031c06289831d1e245c35f893b15d9036e33489d480ef031406180850106198c03b83ab01b606dc62682631cde1bec39e89d1123223d44e5870f2449099606183cc84c702040428298836f031406181a7078905ee49d86fb12a1036e03b80c50042198c1168091818a030c0428083134239ba03fcd5500fe3bc41408ef480ff0a141438f3a80ef021c0408077010a020c6b284bd126e224c4a189d112da259c6f0895d1aa60eb47968f651dee3e247b98f1f04c6098413280db09660f7c0db80ff00fe099c3b4845d264a02440bd49679aca25b44df8942846b25b44a180c50042272c11a896712ba26fe6268dee92cf354c1d686371ea124de25e8d650cc624dc956893b12cd24de25e80c7018a198c95686bf12761b6c49b493b818a031c35f8021046a24ec6a84937818a031c35f89c5126e26fc35383b11f210cc6198893b137d354e04280831ece354c797493b8c6e24ea6b2c081010a45646b1c299000126be06280c300020f124d0c6fb1d0925de4e289af137e268487389769abf11d41e54d5d86be246225ec0b9097911d6183847492a31cf44e5493b818a031c35f80c5004208d40438f57010a35647b08633137d245e37d80c5004208d40618085010639bc1ca8331127626fc4ab863707663d42198cde1018a008411a80c7010a1afc19889171ab218dc49b83b312a135667a686891ec1245e7b286891f210cc60628021046a021c7c48f231eae245c1988936989b02140418c4c9aab3bcc79c82891ec5354e1bf8f869aa33ea431a8f549a9b031c06286bb0eaa1afa576c0851ece021c7cf8fa90d12274457689be9a97170c2038e5112c9351e05482e324564c5c1ec4d45881a3b526a1c29b1a8303a40564d318c3208444b24d2d941a28ac09189da9a530e9c57a4d2395ea048456047fb8ff61b6268cc41d0add0d2639683489a131c741d9839d1c110d5e1ab8e8b0db50cce3308ced06661c2267dc2c31736080e1168203063d33b6161890299c30d041a281cf19ea238c0ac428b87360a2a66acf4308724462664c303063d3236220919e988f170c203853496d72dac01547fb89a2311a333c6670ff52d6e5ad8cfb04c232324b8ccc912e23d22664ccc9048208ec8894cc9a1fa09348a24cc3852e0e0a65fcb291786098460c41878b82061a0fac5c503e932e602983e7005932de71485bd0b3632ce02685349963270428192a099571c343878a14972f171429d404189de01024dbc6f9172d26ce161822c85830b0413e49ab898210924c4c98904b2094c12390ee9313262411c824b22892626889823f21f924be07a860a922f245c8b0863322e1245e31b863523bd242e00a924688bf117c06a4905858e1aea421c025027120962868158870b3a7c24742f985f20e123f6c4b90e9d1f260e8815c8f63013c202802a8f230cac8364789a2561a248aa476f865e32da390c0f100e90af650d85d1142d080610082bd04591a3e08293a902ad199615b82ee835f04340d745eb85fe012c19045d78302375c31645af820a056a1abc2c504650d461a88c3706c62e9a1a8c35706a22f2a2a0c229043913963318972896b186c20d865c895f04d495943b98e0e1bec2b5437b8756214439043758df60c7a167c1890eed0aae1e083d88443170c253417382e618f20fad20d0a6907063d9888c83130eac4d5417f8d8218c435a860f0d4e1c4c399870b06b60db496a87890eee43c40e0817f0d96214442988430fda12bc3b7868f0c7a18fc25a82ab00b20914110818904c20ee4a1682670856139433f91ff23ba4b6c7e24189855607043cb83750f2105fe38986a70c1e4b543bb90f103821e241b6835b0e160b4c167823f0c7e20e43f6884310a61dbc3478665096a17ac0fa81890a8216bc2eb882502fe0ee41ba879683eb0dec0fa87918f924fd23c4c60f0d4e1c4c40b8737047e1ec2231d2672479026e02781a080ff0f7c259805900fe06dc3c4940f00da4db49bc846327ea05d404d478d840a08c22a7c1f9045904a63c8878d0251152648289170a9e033406485e50a9202541b385d1131215cc48588b3125d262602f805d197d242e2e8806100be4f0c442888b0cc621ac32e92c51215241648b83671209245e48b8cad1331245e2a78573019a03242f2809500be) (q (ReplayFast.packedGroup 6 0x1a363fd86e08c27184c3468a6b0b0a34e2140c9cb05023f9a576d2210c152b3e2b681050d5d0bde17b839906352ade3a28181860e0eec0c08d12840b0d0c1a282c30409215e42b831e953716843a1495d8ba217c20ffc2ff03fd255e4ae89568c230d4c3084a438ab61f222e6c57d0b9a20ea320c71f1ba619021cbca4315360e5c54c4a4387420e6c56748ff899223fa51dc0611a1512de3868b0c829f12dc0a749d59f2e11f47ca49d191b642a24e5c089050241bc144908e938b0b3420f49bf8026009409d49bb817e405a4d7c0e7016126a6a7284a08b77042c2dd49a1898215ba4c6c6270c2e27b24c3c065042e18b20bdc39d02f5260e02280ac92fb0b3421143b1842e0ec46b0832292e32e4c61d46f18b9e1bc22dbcd210d422e322dac5f11ef216d20a6c5cf029a16da4b6c4e109b2347a4b3cc0d09c2301a4aec247049d255e127824504723d222c5c58b0769126e24d874e92a30194315494389be1b221fac3f508e504361dd8d13021a0d0a49dc2e30dc124de3158705064517ae2f587d89247186c20d8656922f0bfc3ec92b307b20d040258dd891ff0f9ca7248f5823e1e8a46cc027002a04e2465c8cb023e048455f48cb95e604745fb48a7823e048455b48a3810e13246e0489f86ca3012449c893204605a4792489382c2058c78748838dce35ca3e5c30711451b561b38a208cd349ec2f246658df21c1c1a146438826190a294c0cf045d12ce1ef84411f4511fe5fc845f86ca29c20c0c72912e64af483a834307b2060461a81ae882b070c0f243dd8a12311a1d8c405081a14cc632437f84c2464a11ec39b1781074e0e985e4842b085409b832282df1c1437b834082cf2bfc0b3816f1ce908961638dc482ef08f41d883b31475053e1ee841481db03b407987ca81db08947368eef1fa214a47ef80ed0daa3f34327866881db03b4332852908fe12cc7f08177029e017c15b845f1d8e53dc4c98083010e3f3c7e48fd90d12255c1bf83d71fa519962948fdf08fe1b5c36a86651f9911fe23f8fd68f170ad417746b7856a232a0bbcfd70a523f7c06981770f1611fe4418fda82ef03b423f852901a603340638fdf029e0d3c3258fe111063f6c0bb86b6910739b421a8eee88ff14a40698fdf05da39b477786d51f9a11fc42ec6771bad1ade7ee83d70eae3f4a319c06101aa008c21045299cda1ada102c205045d12ce3198fd11fbe14a407884b290270f9472b4529898a3f44294814f058a192c47446339fbe204c736864b0c663bba413c4f90b7e13f2409c4c51fbe1b4492247e985720f5c95242ad81ee0ab23e5cfd1044b095c11246558ca21954384479986122c2c7cd42ad85764eba134c2ad04d11b5673686d4829f053c076cfcd01da1b561228eee8c631b5427e448b9b9a09f2237c0d1017a13f2112ce6d1ddd053e1128e6d1dde058c0678eef029e372c23f414f829e08960e28fc6829f1adc7ef864b1fc2193c7eb84bb1dde08940a781c91fb9089677780cf045a07e423f414f9fae152c31881b501a20c9c0a787990fd210d440982251fb63f6421783db1faa122c23747c38b7a14ea35bc25d1ddd19a66eb847f84a23f2a135c0f304d503b67e680ed08fd18de1638e57099e008c06a4635821e33ca23fd34108fd18ce1228fcc8a5308fc7e644bd838e1ada259c2571ddd11fe11c8fca87c7290c2b843df87be3e6421a91d287bf10a42178fb4878b31cc1d6c58f0b3216545354363863e4acc025813a850f0d8c143836906c23342143cbcb06de2faa142c39307360e845dc4281850a0a1c1408fe8850b3f941429070873f331c6134395872a0e7c54f812115290e7e08e811f16410e564fe89d7024627ca1c9c39f074a0e645a0436394ca284c1b18a46872336bc823437786ee415423f8fda86ef120423c8fd8828301340a0434f9bba375c14d425587463692127c24f21fa097479b424f84a2094c7af4243931a227a0e6c393039a0e3211ec827144d005e4b8823d002e090c4b8823d002e3cea11ec971049e095411e8f4e8487090c79b4331886a10a47ce42fb9f6e10ec8f140078cea001a174c5090f950a2e09a85c5225d099e26f85f684cb140c2bc851a84b7170c2038b868493490c37042359626229c1b488fe836f0e5c42e417b9106389a047cc4d05f901de0ac8342800f001c4d48007011e23644638077137605ec4ae81b722a2067447a800125661f6408c8135041a261c70f880907c6274434d8259051506de0038919000e0d94463417b918e313448c8475069e250a047c07705f5001e0038023003e003c01090db124501de00380c70046198c03b8b51083d01de0bd808f12fa06dc47a808513a2021c040807703be236404989a908ba4014130895d189a08d42de891a846b246446c80870102007c00789870282048c7ec407782f625b40db88f5011e25f404289d1018a030c04389a908ba01dc4ae83cb075e09848c241b782f6381c0db896c81b71bec382865680ef03140618085010601dc1e6839080ef0214041807716210246331843b1cb101de06280c31abd005e124825b04aa43ba003c25d018e031404280210cc6005c0488007045e036c23a814313a2272c4ae898900ee067447a82610d7e08d203bc00f0042246410e8e0700ed036e04880db002d08d611a86350c6644b211ad18d0c6e44d2003c0170cc6) (ReplayFast.packedGroup 6 0x1b6c36c897305be308433682a708a6068c0c88627012e1c0c032858b076a012c82b8bf48323242436d86d9165606544b98c210e16082416f82a708a607f460c866d032213540198c1303262af404e891112260fe444b8be709d6101c94e8bf5184a0f0c1a58ccd067e0d042af8c0088a718bc96d8956854f08bc6eb86190c5108265808ca30cee1854396804f1212500432c4195832a2c0465186770c2a1b6c36c93f90cb624ac7384195976630641118e49184219f472d83570cde1cf43938c01135625220c9c193006647346094193832630042aa819483271d440c983ab04121a5461042098ea200cc60982090e3619f43404209832600cc00583ab0ea200cc609871b2786228438a84d512e64ab43708c2b01a225d20c9c7510066287c75a800b178a08240198c1308a617c204ec03315fe3ad404e8c010ea200cc60983ab0ff102760198aff05c6304c0c98bf50d66302c28c8be709b20a9c01f802d262e173c04e93b70d06130c34542a78f4600cc609819317ea1acc5f38aff181613641538eb50066304c1d583bb17661c742e788a08327064c0cad02b1841064e3d1819310d22c320c9c7330f4606540c98be6832b20143f187490066304c26c83fd091214840ca898c8327206440287a30d662fd40198c13006e2af46058df503263872359c03315fe170c6a386b28f4700cc6098597143d1dee354877a8eb71ebc41741918b961c4c0c84751806615f460941918066064429f85dc8e2b198c445886b1c5a1c52229c829241e4f0c0a184528cd3072433441918322287a34ac03318261ea49604681921224ec35184d521ad06460c88c01134608220c8c1910d021a5438ac67d18411a5660c80331302304a340c6630066304c33d8c210b2a17f69208e2c83230644600420b8d3a250a0c8c1911842307c01992911825064660f80331826287c0c88c191d5a223c3ef84e10d01064639386790322156492c41918c2a19e44a28191058a0dba104c37118410746114820a806707445d985fd184200cc2ff92bc83a317f461086950a7e07441048abd0bfa308401985cb143e38640a38bf50b7a1684958934b0e7614f2361caf3176508262fe8c2103be287c5eb86c30e520822361c0330bfe1b0a364c70d0f451b0e2fe873f18411a561528c008ce3168429b41d180660744338815d0bfa4af461046718bfe00ca229c3b3176510460ba869486df134435d42d58c2a2592019c71505aa15cc2d0859f17ea3004281836f17ae00cc208845317ce0ff46f289391155114e5eb8c010b7e1d3c208c70d0e8a4fdc5e28c0b075e28fa0dbc70d11e900ce1b78bd705aa167c600871b0b422fd450f81b70066307c3a4869f0d3a2cac5f385bf12362f141d7841124562af408f8e1b1006203490787e10d85104637e8edd1816174c34592371db10dbe16a859f180216845fa8033183e114c208869f0d3a0dbc5958be70dfa078476e8c0b248e174c345445390a220143de8be70b7e2c42208c033183e0b54339859f180216845fa8573143e06dc20887eb100a1ef45f385bf03c201d461a874e88230d54364436f8066307c34e874f0b7e2f9a1aac6a30d523064035841108a50b5650f803306aa2f5c0ef8abd06de17f461086710b7a2fd409e811f0b220b5433c905e8ce30d545eb85fd18424af40ef8abd143e07643388bf5027a047c1528bb3143e30040ae81470af64092338c35517ae07642fe8c21257a2ecc50f8c0b0ce230040ae81470ba6161485f4671960e234c3a8436f806626d43384355943e0dbc61083550e7e1ca45d946718ce23082361c75b0d860f52469c50915d906de26a8a1f036e2fd42de860b0b42308446981b717ea16f435941b789aa00cc60f81b70c1616fc26d8be685ab307c60c86b50d5241820dbca1f0066307c2b98bb917ce06dc600859f18421c4c82d8869100a2e3408f8e1d181506de2df86b309aa31945958033183e077c5eb82d50d3e1c3402a8bc5075e06da632c92124561cec61ac68b0ba6302a5dcc03309b6307a5c6cabd11a7077c4694b87898a0892366c5912091154657683ee8067287c1b58bd7006630845c38be70cfa2d444b98c0117661b342c28147255a2a6c60c8bf50826140c3de929f0aa12e1e50f85bf06d62f5c588c1df0d6508261aa8bb280672c442de85c10b7e2fd45f38c0b0b1e0ff428280331bca42446c082e304112c462aa86b280672af41d482a700662caa359c8bb0e9d1556399803680671d14019876717e900ce2aa80330e662c44104c2090d6638b44348805170e2f9c2df84ef093e0fe45894b8787fa2c4e72e8c0a8d67244448986630dc21b6c27984ed0cd603543598c1896230b8c3a348bb957a1d1474f88bb178a05d4605420983b20822586c6751c59263601b8abc8aab155438acc210bfb0dc450f4555a55e329c2fe867d1cb6134461544b38966478204bcb2b0d3e307c5808c191b022444489862f0c4e07f40d187030dfa1bdc04b804b1cc22fd42c7871510e21f7c31780470c4e1bdc37e8c0b131a16fc609855509aa4b3a2aac4a10aaa1b6257fcb2b07360ea45e2800b15792bce33c8972925f24bc27c860a902f1a5c40b47478e8e0d9c10449cb939636443558d9293971a9c3548d8e8c63131431849bd8e5615b231fc60f0d5618fa146c3a901264864146477b8ef61b223fdc5831379)))) (q (q (ReplayFast.packedGroup 6 0x250410b893d0a91227647b805f00b644fc1228f7a9133018402d88fd1c22181430382a689ff077c157434b86e20abc00c800d069613fc44e836711324acc442c1df027520f633a888489ff0d2c41e88ad0b5a22da1a5c4ff115a22741b388b30696226227fce9d0ece02542bf87170cea13fa41ec0950afe1c5c02f805d0cea227439b833f107a219a49ec0cd0192178c21d493384a2091487d491f86422386030805d1c850d2e74e805f00ba0d2c470489d86b6227247ece9d0e9d22764a08371113923de02f805b118b095c59c47c1887625322e4c5c90e9d1dbe09a8afc8a8b151485046bd81520a72323c69b0f8110ee030805f00ba0d2c61443c9826a1e7c5cb42af879210ec32388fd055e3a7406480bb00be01741a588b311c22c2495b85a9026a078a323c8fd055e0f2474e805f00ba1af41a588b311c2191c1b6806100ba016c4628999138e16142098fa302c642ca35ec3c908770db415783c906a62502157c05f00ba0abc1a588b311f62c22157c2af06a60f22157c0cb055e0f2406680bb00be016c33e8b5d05de10ec49986bd0edd22962d089910a911dbe354899b127e451a21dc35312790abe06580c9079a018402f805d055e22944a588f708761dbc84d48f780be017402d8f51065e3c7a452c06100be017402d8963065a0cac78d843b21010abe1e4805f00b60d7c4ab8b5f11ee085c15743c991fa0f244b58b2b123e0d644524b39847e3d62595c9b10c8e19fa589cf751c063df250fc23f1e7525ae1e480cb0176017c02d82ef16bd258e02f805d12c30cb4195908a92bf16f4305494b80be0174335ca1f22a50f261e48b390cd6032c064805f00ba0d1419f8307079519ae1e4866b12c61cb459c466b879219ac4af872f167119ae1e4866b00be01742c1894b067e0eac44285d312c1252e59c83c981960324030805f00ba25ac4a582a512be0f243928729079a258c48f84130ede426c195908087930f244b5494b92d6252c1e44b118af22702126c24d1eb52c362a2909e95532aa41d38b2c86630cc47dc8cb523c913fe2e884fe8cbb44cc1228f6e861b1c1437d87010e0e197418680da960f0afc40c43319c420cc47d34aff880e170c7294afd8b8a14f2472c74511ca3ff257cc61903f218a251fcbfb147e301a576cd8d0b1e353a574c09301d92b8e3b1802c95bb030c62683ca829f11dc0a74ad78e5e15b46ef86ff0e0e00724e8c2d105ae2e822a3d20d0a75007600e8b6a8a8b151c2a585452375151e8de85472389236e46d89d11fda120485b4ad195c6034c4c04abd8a56497a55cc49d02a12a661ce8399158129ee2cc858314f513ce27986dc8ed71dac97b8340947f174c5fe45df865e177a468c8d124b5287e19790a2936b0e6454c498fa56e4acc1e3498d919627bc0918a20930303dc27e45438a86151484d449f894639a424f497586be2ba24a7c9c50cc12526623870312c9250e4a185970b222fc24a1ca1b0b122852495c59d07b9248e2108b7484ab138412a491387960ae457c4911858e0f2a47ac6970d322fa208bc153022d23462668dde85f305d428288d105f123ae33282c30695234e0628cc711a50506945814091a71cbc97d839e8f2b234c3ca8a0e91a7047408f8bbc917714241f748ab9156348c08f811d17f122ae53889f10246288a450c8a117b20d9452a48a186be0dac510489789de1b823cac79515a204844ee47958246047451e4351999e0d443ca488b9c2a0c6a40cc6fb0e021c1c24547fb9d820e641d38adc8ff32b5c55c8ad7073a2f02089c1130315153628385d30a991fae07a8b868c7f1c6431f410d86160432308c34d0c211f9638d907c866310cc19847a38e8a330a300c1c90c011e8674e898e8ce316f4338463181ee18c23bac72b12450a1613f82848ebf170c3d0475da62e1d723a8c2e3052d09b615c826c896b1cac25a471589963a92361c509196d072e0e592dc8d674b4c74e8083004e371c02946958046325a340c70d1c6d196e1858cf48cb31c2c71743838e8a0e0a2edc7451a3508d611a8b688abf1cbc2ed45558ff623aa261c617217112ce1848f9a88a7039c0a843df80964aea1aac2b71b850d2e37c8e82854f0a9c1ef8439086210ac7cb42a7854e0d2c222843d1f410d2e8e4844b1f250a9e25991ca841316f42d0860a83fb1bdc38286fd12f906562e888a083271c9c3af409d89c2025e2fb894f105100ce0198bd706d6287a019c7a3181600cc60985cf012e307c0198c13013a30843899290813b025c60f81930066304c0ca8a1f013a20b427087e506a9064e04b809d032630840fe87190e3a1b0c60c41fd8066304c3788c0a832b025c3398c1e832720b44358cf7183d02760198c13012e307c27085f6812f0274610867d012e268c600409783262ecc38e80970d4600cc60987510ba21ea483e41938286308404ecc0b0066304c2e78595012e1a8c33a8774812f025c26a809d0db9025e04b86630cfa30840198c130b2a47345df409d812e198c0ca820918321c6433e8c210066304c2ca873710d2201404e870b1c5e0b8c6c0819307f2101c5898bf48327025c33180331826027433e8c210e16165471782e31b020b7c0ca820918321c6439b88691032064c45d8abd15fa264c5e2874f0b86302c5fa819182ea37d204bc1950412306438c80331826027448889131212) (q (ReplayFast.packedGroup 6 0x1e84584c8fd06412afe5c783ce95532aa458483a9157d146e1d3851a969b0ea41d28aae8ddb0e6c1308de50dda382a3ddc615000e198c58786270f7608a44e449cf9bba273a5a0c109027523d647a8032928b18544a283e50f752ce63828204965714444cc49c9880a2722594c4070c4d2c8e0d6853496130c4c1d28aa895ff2a3c34d8a0895f32ca41cd83a91786002c55d4aed874a0e641d38b4900162a9256bc3a507322aa40058b4c93ab189c0e78afe934f033c05e82ec839f1bdc38286fd0e0608140828159019e073c4d349d3817e05424e7c22f056e0a5a36ac3710da9272630a840d12951ac63ae802c8947165457641e993923042071cebf112e13bc25181e905c6038c90a44a3912e0b8c2778ebf1602328c3588403242a128c02949c7929a00b24d8ccc50d422d4a4d6c1530409269e30c822f02dd266e5ef86a1164526663978b7e932332f414c46c98e0a1b224c3c3671b012616206806492f7189c296874e92f34e9c39d862e9047101c4118c468d931bdc3644909921224ec3f58eb48d930d14364834292d7375c1ec48d18c2e2342489c4f109d60352364caf919dd128e3a2874d29ca244c37084a3052a0a7a2c9c3a702461b221cbc3970b260e741d48b4092c706bc19f495b8a1215c21b4c69306d228fa4a8c0bd0182178a4a7c7090e9a14da4a6cdff0eb9252e0d687fe92831c1c19b85708ccf0054333493f868a0bfc0ac8105064123f609b88fc82f70c1c0bd838e8b270e8c1cb4587996614da2bcc579142a161c5f645798af2164c50b493d87460d72445c34111160d12083c1070315249e18383bb207a344a48fc363137e054c44e428d8d420a3247ec12f005506de28181b691170f0c0ac465b8cb6077228dc5030246222c28d48f78f161c22479c50f0f8d2396083813a91c3071c97081e48aa314242de855090ef166c45d45519c52166c2a847cf82ea21dc3e793b491bf373413d48d78a121f1a469c1c502b912062e285370a1a230223cc8db02c6006600c8dfd08f2120477d48c191ba06ca45bcfbf02c64302213ccd3084d22ce14b829b01d20bba456c1350f3d22963818707129d228e4df83228a8f03a4058400d801a151a44ec00d15ad0076006801c9133003447243df801a0f7a1aac00d06a9225600688d28fd700343f5468d801a1a321d8c00d076121d60068950908f00344c3481b801a228a2ddc00d0b751f1e00687c68c6f003431b409b801a026a156c00d055908960068224873f00341cf47ff801a349a032c00d00c91ec600687b083eb00340fa47fd801a32520d0c00d03410c66006831883ff00340ff43bd801a0ef23e0c00d17b91e860068ce88f1700346634695801a211a348c00d11bd199e00686948c6b00346e145f5801a368a2a4c00d1b8d07de00681f689ff003494e44bd801a48ba157c00d2461035600680d48057003401541ad801a48320bdc1af068504fe73f80b101d21b72066c0a90535032e20688ef0a7503262d8820a81771004964409587ae12f2030c0f30f150176114881a80b704140ac401b8c6a056200cc9d51df1003600d800d0032016c19288570b4205ea02dc05b027e006a02dc01b0e7e225400cc01b0032003418f85f50b96238442b8325019202ec3d085a50792079200cc01b0bea172c3e08548801b006c006805d00b60a9400c405f89c2224a02dc05d001a006c02d89e91322006202dc05f042e006c2fa85cb1d3a032c06480bb00c2016c4bc867d0c4a1d3c17682a703ca1ff40d6891f0b49017e4a6805d80364af44d88729114a017427f805e80bb006c4d885f5019a152200cc92706b222b2006c00d00361a4405d80c900ba006402d809502ce04d40f287430e7e1be433340958d22006c2d08e9d007e032405d81e480331a4429f801b0032168404a40198a7e006c00c809590ea025200cc01b0e861cfc37c86670d210036348853f055e006c00c800d0a92229439f86f903be04e473b46918ffe14fc34847ff8ffe006c39f88959d3a2216302874e8fff1ffc1578019001a1bec44283208fff14fc00d854909fe017c09fc7291299017e00d873d0c4a1cfc0068019027e225402f860311f91e46217915a8d2332b400d46678c4a0fba2efc60f0ccd10ee2ef879120e50d2e10b8cea82f70abc00c800d110903362e5843a80bf018402d89ad209a411c2178f0e803702ec1a58899012a23f400d805f113a13643ff897a80bf23f400d889901761ffc348401b91fa22641a582af00be016c006801b019a0b8c47988b30d221b5c2e185c7092e23044d389570c4e261446b821d0e0a273c6fd870d06421a6c4ad811902f522ce030805f116622dc128824504ba110421a915721e618948b348b7913202541a588fd116613644bd85c3130a162402f805b116e16b47ad48b7913202541a588fd116613644bd85c3130a162402e805b047222dc7a28f190b460cbc49e8940916f23f41a58899012a22cc26c897b0b86018402d88b70b5a039245bc89900c2016c31285ad054d22ce066834b00c2017c02d88b31eb23e841238fb90da6391c7dd863b138d22ce030805f04a2091412e88b6819b226404a834b019a02ec030805f09fa274c27086731166094412288b7a1ee45dc8b1842f0c4a456a459c34b13a6226404a84e1019602ec17680cd09fa017c02e805b1e4a3d6411c832f1e86) (ReplayFast.packedGroup 6 0x33ac470921507b226bc5cd82c7180e4ef466188e70e6619fc2d485550d0a2d043268d0a91c333ac47083d893ef02fc4fb48e186fe2f7446587330cfe18542d485550d0a30444704ceb86fe086c3128b1b17ba232c13d87330cfe18542d485550d0a30446a8936f037a33dc691921501e60bb422d80d3277a330c153864d1682239e0b3824506b6239c80049f7819e079227dc39d13ed0e2e27a8de917710dfe1bf84fb19d50dfe27d838b0b5215546a8834b0436232c60f80a50d0a0dfc0b3831d0276009c0858d53242a4a2c6aa8423108935560f08615191235541ec8b9b180e0b1c13a4d559bb20bb406982bb04e9354e2d4927b17ea107e20f80e486ff2a4c5058a450ce60dfa6a8cadb05fe30026a7c4c1130134e693d8bf5083e0a9a49fc2ff0e5a0d041e182ff0e5a24fa27dc4fb1a72351e9a583249a734e9c27dc4fb1a4f0c9443d804d12b1348e07981e5019e0bb2679c331047233ca68dc32510f6013458344fb8716085c465867f0b521554342861518222b6c68d821b042e189427d4d1ba4862fd24e2c64d059a49b44e24d0b84ae049227dc5a90cfe1854685816714e2291450584fb1471342e2d485550d0a04ec084864d054d33de10b8e3500ae034c4c092150b521554342438b983e0e2c63bc7430e7a1bd444289e88cbb197463b4cf58426026a63bcc77048e0cc25b1c25d048a459c21a91768cbb0974122865d23021a248b74a9d848a46021c5ccb70cf21ad41c547a796862d9454e8b630f4e27ea669c25704a20914877438b863e0c0c3ec823110ae1bec3808707064a49c41c583d901e62f742d2887b05da237c3048015009a034c2118cd287170c7c18187d90462215c19292710716169443d8015009a108c3048c0719a753946748cd304720cc2679cf411e961a2479c4cd39e7e3d0c2148f3c957f334c7ac42c7858e2afa674c251048a43fc876868921e932de33c8cb699a73d4c2148f5482fb05f47c186891ec532de3128217043632dc9b783d701e60bb406780d303ca1094663873f0dea333692182a6998f1824302874f024e00b265bc8cb07b22cc4055873f0dea23846039243196d02ae2d281e10c0a02ac662c75d0e9d1e4612280318062110421a915680631e448b1402f806200bc07645efa25217bc89e4cc39eda3f043448fac996f10941534cb59eea10a47bb43319ab23d5a048c091066123560b188d5088210bc8584cb38eba0f62656c04d009e0c9264bc8e107b132567dd8fab0d123daa63bcfb11ede1a247e24c7389c20612632ce251c19015e07b8056986b1a0c2ea84290c7130ce61985970afa29f2619ca890b0a35aa610c4f5240e1a9c8fc4c1fa69630669d3832498270c849a58625188e13d4441c2a724f610920ded3f90f0a0c7c0de83248dcf1b9c4414b318fb20bfc39483c10786372c49f461b8e0a186c5984c11a5660d8c39681089817136469a48839ad2174c4414c0781a64e120c2c1850d9d300618f83210096493a328c65106892ff621790e097f719cc6c947cf962a356c3868bdd214a232c5538cc10f9e35fa5fad27b20412f9e4b7853103392f7e3a2830124e24adc31085250e112f764b7821717672ecc19248af8c8a33ba2c1c0650f16238a075c5990b0622ba006cd4b04b6101c2e1856713da011c0068d310156030407594e5252915fe38b857f07690e8634b83a097af1a6c32c4bc7995208640064bc58b1e0ed25e1c3c700590ec69db80b5053906761d8819d042e08546198567081a1e825dcc317097a1a525c0c58314b52d562c189e4944f0d6c1b8836d144d2d361688b80960f197c3174abd883626362d686ae92830b4c5aa40618d7a018406643c989b62f8a145c3c90516101409847d585361f5414e48cb96360c0493892b71b42086c4724811826604b403245df924206845ce445580d611521d1c98d119629ba105c6a504150e8634c8c54862b0e8c1d08a9e842b20442ef862d0e0a0852142c2850629234630a88d0908f1bec4a0454d8e3615320bfc69702fd1a5618b86948c3b0e6c5a6405d8c3a0172300c3e9157903d607a860087170e2c583475f8a161d7a038c29d00e20a6a1b1c2ff06c519b6580865e82ff19b40bf43b1833a0ec22efc19d108d0c6638f85de82630c640984bb3809a21ea56dc5af18b6056a553caa707520e6c56d4aa796960e745534b53826a39525a4c61505d122b609a88ad0fb92b865a983a915c12226395870511121e82295c70907d614ac63b4b318c3a2c22251c73309452b766268301256e04bc46b4911818a2b7247fc9110cc1222620d86608d974a0447f8570859f1a9c4288889059e1b2a596c50b11f90a16005828495af002c56b8bc707362cb258dc21311450bc614a82f0955f056c2d7850d1ced104628385d308212a5658d8a9507362aba57ecea71d2926464c8875095b30a3c19d4aa595b22a941ce8b4895b30ea41cd8ad88fa34b6c3ae448195fa3754240439387260e6c1cc8b1887272cc41d28ba282630c7c19281310f410a161c982850fa22c72473c8e714510efe0678277077d228e18188a2877f0efc19d4b1b87520e7458d47eb8db60f643f586e0971b264414b4b878d7a0a7405189c296ff039c14c4b75880a00aa45dc6150e5614242cd86c31176101444c4b6b8c2a2ca25b4c405060623f2048c0911be63e4c21f8fa096bb))) (q (ReplayFast.packedGroup 6 0x1d9468a403b809a02cc2de92b3025e062c02692b3025e0bfc01d80b30b7a1d3c58086f501ba222a154c8cb22e9088654884791a6500ee200804d0076013c110800111cd088601d804d016616f4959812f0317189420284bd0e9e001c238403b809a02cc2de8401116204bc01d83ef0a16062c25e8001989a00020c5c3ef0df2142c38186ff0b7a22c418e812f026e196c48b81f9078649b42f39215125d03fe238874e81c31974052c41106b60d64548403b807610040528e4b01ba024421280d301820bb45af40dd8ee225aa052c609016500ee02680b30b4210042de88b1264604bc09b860904422b6c10982b512361d3c0528001031601ec24785d50d0612ac26e80e109ce15945ae85ff266e00ec06e84ad01fe0aa40f983db0ed1107e53e85d31505088633f874f127e175434184290c9e18e2059c04d01660c7c19284010fb249c40008b690166256206dc52f0e9d02ce02680db0b561e7c34284010166013c3a78213080a14cc5ae92b3256e0002059c41f0166013406d85ab1602088220fc04d01b616ac3cf86850c4a02cc01a8677083e16ac44140db8166036c653441f84e61f3a06dc04d01b61cf437d86f7064214c431340db8cfa02ce06d804d083e02cc33f8221109e208c27a80e4844314e409b821309162204110448b839e189a20fc0db0166013439f86fb0df2304c3a140db809a1004109821b01b614b4298840512364acc0008b5c81b702cc02684010b5649ec212902101b60242110cb5d035b31340d340db8436084c93d87390c422f7c06d83d9038e27dc59883ce81b74dbc4728b5d035a0fdc11093bc8167013424580b3009e084c312840501b62d74063841e81671854313848b0802186c109804d0a7204dc48480b3063a04bc5fa82a70ea61ac44e24909a592096c0d6461b88020134472861b11e3013c473c21311c310145ae461b809a1004472861b11c2189a472c0b9018a0bb2470c48b009a10049b78539026e238402b8213063a04bc15387531bfe2712470c5c32592142c4f6448b9dda16aa018c031047e1e447bb87ad08523dd2200c04d042e0c7c3808767009a085c18f83030df61c043839271176e100414b89f70915100618f8325026e1c144b28d4083d313642708a6281b713d4738849703d210046fb80db16111e7e6838c328a731e7c29c48cb9eba11048af48b79f6e09048d348a391463d64222915a9147112c21e8f5290bb3f0c122917e909b08e47ae47b7a3b2474c2268f98809b0134693424d849a26547a28241221d09368a0824d21f11cc67a29121086a446a026d3a7009915fe00f8362809b21342bf8731009a1b6407287b71b7e0f94580484d8afe1cc43a185550d0a01343a787cf248609cc24b8b0113562112398c5a90b4a1c8e39e8605192115fe02687310cfa15fc1ec85550e451f3e921884c8e631f3c026457f8cc6013417183d710ba354419f87cf0cfa1554342857f10ae059c02586770c421cc45a04857947228d44ed89f507522f5a425cc8d23491f3e33e85a88f13381c484443396c6091c7aa84331eb11b963728f5a8ee7091411c8f448e471a440fc867719dd1c5e384861707bd1b968ae844122e505f611f824502f917be19882570bdd1a263448f5908623d52344c4390896458a046c789065a023434490788d231a4411f82451ef91a467ad8257228115fe2bf832f0656427a2bfc84b229d126e70382e30d22089414c8b8d09360ac2055d139085e44ea026c04d1a8e4e9c026403180622afa026c0ab009a215c68d404d809a23c4055857f0e8622dc3a188a3152229e453685030e2e0d6c3b986e5146915fe2bf80ab009a23c43318cb70cfe085c3108685242a425460882dd91960b743e78c848aff013447880ab0e461d0c10b88b70e86232c55388a3152229e4542887b0afd22de33a8bfa9147354445b487b951e1a7c5034723809a228c10b80ab11e21a1433f86211822198c6a888cb154e21ec0b38a91151e29e45368a85146a281c391869f0b1521ee312821b10f604ea451c0ab0e7e1bec190804b0276189443dc0271a7119360fe884f0c4d02ae02685a51aa202ac3ec88a317660c7c192870110f600540228bdd0c9a08c490a86090bfe238418f86fb0e0249c438388df0fb2301c1eb94e519a6104403f8359140d2386239841104860d6453c85d31501193605585a9063e1bec45e40ab97ba169410d80ab07b207849b782ed01a6331a055c3d70155104651a847918a50be658a8d5b19820be46bf437f873a104216ecaa70cb10b1e25393bc856b4fe45cd83d8809b307c026418d881e13d41f280e4809b2c6c1bf87330aaa19d42d4804d031a1f645d985b904620b720c6cb1b06fe1ccc2aa85a9009a1a1410d8217031a188c16382b5242a103c1f2924301c90ad639985550b5219d415a864d23250ad61008277056a310a326c64d01ca1d4c8f8868907ca1edc902464da46a07a48f8868924090b1e026837f0e6616a42aa86850cea0b1c608827b0d6a213c8c992050d12039491a91f0831b0dfc39985550cea16a402686850c9a48548ec8fbf108a11048fb84c1031919361bf87330aaa19d42d4804d23b23efc422844123ee13d418b8778858f4acc2f588e51a2501361bf8733058e0c9443d804d0cbd0b1e1bf8b1b17ba232c13d87330cfe18542d485550d0a30446a886250436) (q (ReplayFast.packedGroup 6 0x2d2206dc13b003e036a0d3c2fd04a2091487b4113822600ec3c185c8833b1c9c45e418b812216e40724113822600bc01d81b51d16062c19292b70642069c6dc8305033a1b7c10b8465248a4254242867f09ea10fc2b985590cba2a9c13986750cde363a139c85d0cb23eca0cecdb926de3a2c10b8465033a33d4922867f09ea10cc5b1865d1f723ec47d38eff1f8a3d7c23e863b1a55067633f84f50121062e08981b5005e062c0ce804b04e604ec5ee802708ca1082139c4f50b5a323c153419d8cfe06720dac18b04e60c94190870700761cac1828303036909ce089802f00761854139804b063a084c10b88e5025109ce01d872b02260c7c38382b7031600bc13942fd9e8608e47ac427389ea16b41e28c8f0ee60f7a0cec31f12ae0c0c3c2418b805e062c33f819d064a4adc19081a7060a09ca0cec02f031619fc0898137025e0d2c4728065033a0c745b4848a833b19fc1a588e5063e289425e418b822606f4017818b064a0c8418282fd033a239413942fd86420c9401d819d0436239444480f308b5062e089803b005e04dc56e818b063a2d220c5c31f060600ec0c5841b05fa23f20c5c31f0e0a04bc01d872b037a1424357866117ce0aec23286ba822700bc0c583250226062c19282b50076062c1908325005e086c10b80010f42106c186862509ea00c20dac03b0b5a1abc20d8bdd04360004015418b805e062c0da867f137e08c45af43238b5a2b3a0dac03b0e56062c2d683c5191e25bc30a800102122d04157804b0d5e0c8c3278690831749ec01781b5064a085c0c5430d88360c320c5c321060a0c94000818b0cfe09ce58784bc83170c8418283250076086c25e83d9056a0f840c541b59c6606d418e83030df604bc017803b11fa09cc33f83cf07ca122a1e7c67f025e14243578531091509ce38286fb0a12106c3578531277a15a20dac31f042e0c7c0978137007600bc00088d7022719fc7448b5e805f00bc06bd02b007500be01d83cf05ce00bc3ec92b30bd60bfc39780d701f716b460088d11681036e17f85ad123d035e39782ff0a12238c0978717018e18845a484f7185502961928321060a12f2046c9550b5a15ba026c5ad180215ba017c5c924f60f3c0de803b0a12145413982e705c600042a382df0a7e03540da81c501b60c9495b83211b721bec382865508da044c36f8b450ae60f5c3138b010cc61b4c189804d10ae035c052802f07e20232017c37711b6006401780fa809b4adc052837100991b7e6568a3a8cab071431a857081b70f3c17182df05ce000406a81c5037a00ec1398547026e04bc32a81c30c6a3a049de86df01b609e428483b90ad61f1c93b86bf07ca0cc61ef824507be00641f8837106611b7e06d856e8cab0f5c1e743f19452088c52f4273879e0b9c13981e487bf228c37243cf87b2071c01d81e501720f7c2d683cf256617ac17f88e3025e01921e7c9f707b2071c1e783df0b5a036c95b43df87b2071c0f280b924f627dc01d87690fb24acc2f582ff0e5e195492781530672142467083df07e21cd232ac72f068a07e444e85bb123a0b3432a86de8ed30f640e389f70ed20f3a3b6c95518b6055a3b4c3d924f620cc93886e119f618943488445887a08fc451443d8ed210f4222844b233910f67bd843d1ee91da64258f7c8db32d4c1e286848d634a04357802708c512c6258802708e516e62988c8e856f0adc481453987ca217c21086d908cb034c06082ec864718ac2dc8322866334bc62b8d3304460cc2227d1c3088246da224c0e510c610fe29c843f089e110c2248f96886f2114712843718c910a62328429085e11048dc4465a36a3e1421a91b28297084c30a812988ca23cc01540fb81f604a40a5461b888210d48cd4391932e3c3a1bbc3770722411229cc43f0a72111421e8fb88a733e7422591d48a5b1db44d084f8898311045fe4427883a134a191c7030e0a1bdc30b88d10646109c56744978e9e125c37088130db9062e37d8889083639f44ad403b8316306401d418ba69600ee01d81df0076062c14585a4831700ec0c5873f0dea1bec0f88320831b42ec6d58f26831714b401d818b031a171c0ef84031bee04c20c6c18b007622b4260852d03be32b40c644c18076062c312832503be1e7c34281f0839f18540e7418b8a72062c296803b0ede15540ef92b30256130229cc18b00761dbc2aa852d03be25bc0008131004e13061c5843e831700ec3b7855503164acc34281f10075062e01d876f03be3994342922b007625bc000813109820a9c3b781df1cca005456d852d0cfe1924153875303be076c057818b08f20dc469a8c211a65130601d81df00761dbc73286850a5a48ac27a44478982408221fc7b7088e10fc2208fbe888f3ed422391f68a5b00ec296867d05161cf448689e88a5b00dc01d44dd8cfa00da1dfc3011b420efc49a44ad8c3218b2245c937026e21d2214cf8708523e2a01dcc1f007507a6656808707ce2d720c5c5dd01661a4c8fa40b383d22a1c26d8a5c809b12840c5804d01ae0cbc046404d8942315c23c8a3880770134059803b063e16f442a4401814a33a467943db837a33b41ec418b91b62bac64e8b6f1a4209840ba90648077100401d8001009a23c4059804d0b7a062c61883ee831702cc200804d0b7a22c499185bd031633141ec418b8c1216f43a785d50d06) (ReplayFast.packedGroup 6 0x2442e7809a81b705f406d4099805e029491584f50076268c33c8001055e1c9c3c68131002a00a40c7853f0132119407083250c4a0bc43a781d503b61db41eb81a508b6178c9de80fb022604bc0598c95048a43348a6908515e244c2097c89308f20d642708c548227024420885cf048503ee06d80fb14fe290452e8a311c2e280a07dc47906b2313a070c1f1005d036e54284791a490296000802f02620054013803b055e0a2c05280d78b5a19fc1c58bb908910296013872b1579026e15488b70de6136438e871918a1024668e84791501023e37d87071399013642f80e4805f0134380831f042e023c0268701063e0c84025802f0076026c9918cb3042623940528091250237fa048c6f50dfe493c1f1408f809a1c0418f8217009a1c0419086f50dfe00bc01d9323138e4a044aa83e2809b00bc04783d90076013439782ff0bd64acc3ec8091068a07e4677861505d22d02048c03b0fb20bfc60088770c46238a047c03b009a1cbc3ec83d7042e245a026c02f0076013404783d903c207643b6874f0492181c30285fb0dba18dc2b7408f805e013490a803b054a0b8c2a3800103b206f427f876d0bb213b42a8808f0e9e084c3028d19077215bc190846d099e323c6dd8330811f00bc01d804d05c600040ec84ff0bb21db418f8885077101360268217009a00bc01d82a5000202441ec81e1011e4adc19082b5180e089410d88890cfe2d7a047c02f012207643b681e107b20004026803b063a012c90a82130296029464783bf011e1824296408f8096301c04740a591c221da048c00101220c8437d8707009a4adc6dc802f00764dbc9fc82a501e60764176876d05760f8c36f9281242a086c02b88890cfe0382048c465009a012c18e8001005e00ec90a814b00ae023c3b38c8e811f0a9433f887701220df409d404d809a0c943a78bdd0a660852026c31f06061c1437d8707064a49c4017803b054a000404783d907b61dfc4aa932303c20f8c36f8877242a18ac23686630cfe192460384f9009a05f4052404d805e00ec43b817d0099023e1928f8124e20c7c18180990df61c1c15b802f01e60bb415d921500ae023a052caa30441023e18f802f00760c9437d870712aa0f8c94080010dbe0a94200404d8942425401d802f054a0b72017c04d005e1c0418f803b011e085c04dc70106424c8c65993150e020c7c37a8c27068200b40a981f91bae026c580408f805e1c0418f8321042e4c8c93d9021011a4c543ae408d8e9a00b465c82c6809b00bc3808321063e012c3a2803b192e37fc026878324f6212409d404d805e1c0418f8745192e4dbc190803b009a388c3a686f50dfe271c25886b1250216b429884a709d609cc659404d805e1c0418f8217005e1d14026402f807600bc39387830e7a023495985eb05fe26fc5a08c01137222bc1a2408d805e035c01d802f0e4e1cf43c1808d0c4a2eca046c02f00761e0c5ee808d035a0abc393873d12b2188438483010099023601d819d005d01366918c96807302040268df6805f00ec01c85eb25661f64017872f05fe03ec284812f04b61c5a026c0870172031c41384a0807300bc026808d011e125c1ec81c7022606d424282750fd618dc36e84eb093600bc046808f0226013424b81b5090a09d41ec81c70fd618dc36e84eb077a244c16185f509aa198c1d580db007205f40c58e2d10e21f7c2fb835b18f500e601c817d154e3094052427589e2039c25041b5805e0234047804d092e2c020c5c18b190905f60be85ee83172a9c052cfb305f1023e046804d005e0b8c000808f090a0294192832126de1b7c0da84a0814b023c04682e3005e01347c080a5031606d636b8317076d062e24284a10c4a14e2052c08d05c60134000831f0e0a1b7c316408f811a0b8c00082df009a036c01d872b083a13fc0e2808f06421c1c2d686350ad5023e04682e30002013401d872b01b600bc7c082fd0076106c20e872b05c6000418f87070e0a1b7c15b89a90dae18c413a408d809a00bc0478113011a111c05283210e0a1b7c33f8626814b0294242818b07ca49ec210418b8942085c99140a58cfe044c18f87050dbe189a046c08f0226013401d841b011a0292089c085010231346b1408f809a00bc6a7808f02260c94190936f060a1b7c25083ed0979044e017804d1a9e023c046848502264dbc25083e50842085c23241138cfe06d2046c04d01b600ec046872b05f9023618f86df160d013606d802f0076044c026808d07b1013606d803b009a062a186c625094109ce16f865509fd013606d811304e60c7401d82e7247e013217ec31d055e1c5c38481050b5a2342139c03b064a0c7c38386fb06450236046818b86421c1c37d818a811b023473e8d3d24dd044e06d808f022609cc744867f042e16b40728b5f059b11944c04273811e044c33f802f036b0c7c1828bb8822700ec06d8273036a0c840258213022506d606d803b0e5606d2139c03b0e560c7c0dac70703170c144c641138e5616ec19140db806a00be01d81130fb24acc2f582ff0e5e00bc3c18973168230041a2864501b900be01d81130e5e0bfc2f592b3005e0b3406d818b099a16b45a08c0124b5062e01d8113256617ac01780db0e5e0bfc5a08c010ca1036e17f88e3025e130a017c02f09ea044c06d92b30cfe062a06dc113007617ac95980db05fe))))) (q (q (q (ReplayFast.packedGroup 6 0x54414d82db07b6498c945827d00e2061c2e4410d80de0f6c399813f040e0b8c17082db160e19fc0a8840d0c52241c14d86f704fa02140868064868f1d1418383bb1fe60d1c37b88e2868f0c1c1dd89930f02071a103c2dd07b619d410383bb1326344c3c0844e827f01bc1ed8733027e0b8c16d84890cfe0a6c1a78629070e1bdc85e42078e2609e44c383b4838b071419f413f827e0b7413c8675130e196209fc06f07b6264c3c38dba80df0f6c09f8615040e0d1c14b829d0c5a098c05193b706ee2b4c2028eb10f161cb4670806f0b650dde3969263081e0fa41f282e51d620b0433041f5890204cc0fa43498e7618540ebd097070627240eb81d0868f04fc6519095040e0b7433a81df07b20eac32c921106ce00cc3538ad6840f04fc30a8207053a114c31642718e8a09c44a5427b8e9e0acc1c14279952a18741d389b4840f19d416e813f19460ddc84a865883a30c240e841d78e5a4bdc3c0827b04f206fc46f820701a61e641a48563114904fe1ed8733027e075c01b8347052e2b4c33f8eb10c52241c69d816e868f1ccc0eb803703be425420a41d787b61ccc0eb81c3852e32641a382971d6a070c2568d3a890b0c2411741d787b6326416e867503ae121484a8486890b06940ebc48505ba04fc0eb8e6d07061d9a154c50912d2161c15441a593ee49ec41981a4891727dc13c41d79942075a23ece290d8614242cd82a991b2266409c413f8e6604fc154847d170d0aa6399813f006e4254154841585ba19d43858e2d10d221bc36387970417002c1058ad6827f0f6c399813f052e0a7420a84898cfe2c1c02489c2882b1e1c75a838f877634ea09fc4850e660f6c64c82a9071e168c09f438f85520f6c1c7841509120a5a1a3c67f160e241c1a344898f0e27dc13e4487890e19643fc8aa509c21ed2243c7fb0cb1105620a8485a12a0b7433a83770cb111663648628882b1ccc1ed82a9071e16b409fc2dd027a1e1c13d813f08b20e54819824b20750e3e6898ebb053a039c20a42a983be0aa21bbc38f15510aa615483db0c5a1c1437b861919320ddc14b83bd9d6234ec1a0437787b60aa464c89af056618b430c827b0dfa0b7409e874f0c0a181c22c839506ee1e9a154c1df03860f6c16e928b07f219d40c387131c5a21a440282a9077a2a5223ec0370cfd1176293874e88b7264c6898ddd089f40dc19f444d8b322d52223c59917010fb616e858f173d0f863978561184d0abe5cf8e2d10d2201472e8521114e0aba0e1c4530539061e48d8d130386061a15dc3e105750e861d083ed190510ce3a4803308660e6464d443389b61222110c4a30442121c244843308ba25b46b9443389b23622105c43307320e945a38aed1696082c5a14433806608f41f8820b15f110762e2862d102232a2110c2211a3d104630c806501462eda200cb7717222d2c1cc858a87e32c7c1cd8bba813f2fc45f183fd013d08f611e8b2687db1a5c34e8c5287c31a7c34e8b34877b0ef41d383a507c10fae1d3839915850f8e1d383a5152d0f8672e8aa087b70b741e7c35b06e20d9c50643cd86e2284a1c7c38f07b20eac77443bf97ee387460643bd877a0e9c1d28a9e877b2c841d48ab4877316641dbc3b7074e0e944eb43b793e60ea44ec438f80660e9c671803287171314268860a844f377411388b286fb03844c180bf04f90d1e5db89d304f90cc615c82ee864719fc9a584710a55005e30f801700c90c5603c86dc827f02c4487813e85530ed415490631cba2d9434c8b8882ff0dc41b68a5314a205fc52a42dd8fb20b72181cd1101262dea11dd135220a08ec7b842fd95fe1a5c43d4017818602e406280c711d2491c00b42fb886e1b4415342f98452196a178cd030d362d82174c9a51eaa08dc7bb42df944e2e2a161c9d11a0a274416142dd8002289a163c4e121b10b0e1698b6085772cfc3508c54856f08c47448cc8856b27bc13389e0855f29cc5888a688553418c350869b1cba3472124c24916de1a745d040c98192099a140ca2f06a6293213bc5a1257909d63d682738c3632d20e6c1cd0c5905860b08a9284b734fc2098d5684931a8434f8d34844339746874215880a23f20e6c3eb0a25071e4b1838e837b243c27941b59b4224d40678277039906b61c681cd0799057e140815f00fd069635f86dc833b15cc1a3879e826f04dc591418b8b4230bc1f7416395aa12920b0c6a91519052e0698930826b40d4572412f83823b32089c97107662e4c64340fb85f611346cb8fa481c3350c14b40db862a2b8206bc16102ed02965138b788137470c7c684352375026603f8163050102462278f8c811f1c643bd403b88d60fda017c3a907362772000cc1f005e077c00087d9007600bc2578091011e25cc95980990e5e0bfc33c80dd07ae0d0204cc1ab19650246017800103e24aca000c02f03be00bc01d80010e020c8418f8135011e268c33e8217007600bc000870106421d3437a86ff03aa1db40d589c719661b2c25882cd094d023e2d686d8800300bc000821703e20c92000c02f0076000481580368003000401781310c2e0054013803b055e0a2c047830111e61c2439380d6811f000401781310c2e0054014803b055e02943938ccf134619e491587090f1a15cc27a809907b207540ed876d07561dfc05780e1064a1894603808f10c2178c24280db02fa) (q (ReplayFast.packedGroup 6 0xd7c4f944ad9e1a2c72255c5970b122922253c4a706d60d7c50d44a797a60d9452744a38afa292a250c4a106d60d7c4ec44a193be0d94558449b937e125e24b8cef1fe2077224bc343068214a402d416382c613d219cc3d906721152244c1d503b61fa422e44858e5227dc93d80090fd209ac4d38343067e4abc2424487a222095c7a3415f82be0e52240d02d04ae3c0a23ec3c302aa0cfa219c13d086611e612582511e0d11d64998f4687c31ca41f0822f038b07141f443e1804a0c241f043f1844206c42fb83f108b30d94059445588aa116222ec3d907d21194763445999a6287c79b4455849608e41288f4e889f155c19a4433872a094403f412f825e18fa213ce7903be403c56041b794462b040db8c04882b0c2c5b941c982aa07243328c28882321cc82e44098b4a4af2200d0e321be10bc79a41018d26235423c807f02022d9a14cc8d90ebd07ee14c829d03f60e3a1f6c701007d072e2ee887309ea0dcc3cf85ab23e905ae2e281cb02b2016c286816b172d0fa65ab91d687c338c41a143db83be11f21dcc7290e061c1c32d413381761f0420481330a790eb66948bf8873b2a645e483a715bd0df61be8b2f07362f221bec3a507322d3a0cac4e103290dde3548e0e86e7481c6058d8c86ab283c50b89d906fe2862017c02f09f6275a1a4c37114310d1e1b3837113e50af615e8a1b1d2e284a191d043020a0772177d355093d0b9e81480328567060c2c7823c822f144408b42ad86e20d9c50e421f8aa6087c3ce42aba76e4d0407884a681a32254068408586da0212068c3cb06e6034449140e9814603a203bc2ff003e030c488807682171cb417f83631802042c82183430456192c327864506661d143b18cf105dd0a6e06a87fd0555099670e82650fa50a460ea811482f70eec0bd427d8796199213dc5db0b6509c65c782ad15de2e7211ece2d10ce483c38987770312205a0cfc5d115ed011602287d482db05b40cf422786ce15e2110cb470479081e0138b2a812b4c5404a40bb8a1602ea045ce9f011507d638686ec83a3101c4ea41b78af606da0e1cad7155106f61718990832b1c6c0ca41ab831e1e520cec9d9073a283a0b7c2d3051904fe1fe8454822b1cbc0a9851109ad022611389ce800b001416e8cd8810b0d9c5ea4045808a0df2037c70310222e5a021c7030dfa2ce200bc62d139e05ba005ceb1103209f4012881e800b01bc2b983db0e66005c002803703be002c58383c515a6103420281f501020a443e08025040d002e0378573002e0014399803703be0f6c33a800b05260eb42e288b51a0e06743978969081a1014096878b0f8201940e88322800b005c03783db0e66001417182e1160e05440218089078a02140fa834f0cfe0eec1384089802e0014170873305c62c1c0a883db01121d9c3a281f481130f6c00b800505c61ccc58382e102a2498c9458187176d001600b806f0ae60f6c3998089000a22d468383470526045409f41a58a1210144cc810c827f1cbc28489a708ca135c2f18153112204fc30a81d1083618b4206802a827f19fc21084050c5d04561ed800500de341c39780890a1215cc651811501a20554468856d0bc218b208ac005002e0b9c0f2410d881a10142c140eb909e425c26940afa12202da002c089002e16f4037857307b60b7400288e500ae11944af835507ae0cfc4db8e770b0e49fa002c00505ba0f6c2de854700de15cc65182a9089a4b5c223809309561d3a00bc06f0ae6022400b85c5015e0a740ef8d07035625a2057c5c500de15cc1ed873303be22d4683819d12d21034202812d0b060acc39d8382802f0f6c3998017053a070c6f584530cd9005e044806f0ae60f6c39980af116a341c1a380eb034a005a075c615069218b200bc5090cfe18bc3148b0f081a266400b40af80de0b741ed80890ae602bc08692d7089a111c04986a101d616f41dc870b022a0d2429e81191a021d2a08ac06f05ba0f6c0448573015e043496b844d088e024c4d786750e661c2c08a8a7b0d6a19fc317900b20320fe436288c8822b02242de81bd00ea09ea086ce290d8621dc23e8139003e0d22057c5bd1a26076408a8e770b0e1f5a044c3ed00df043403783db0e6600dc044813f015e2b4c583840d080a0acc0fa808105221e2c10380250f8216ac0a98221016e2d22110c67f08b1081e208802b0c52074433f41f5960e0b8402182db0536021433f8386815f1ccc086813f011201bc05783da81d317140088133118102be005803711ca11949de820701d237540578013026639340fa4207806e269c23288e50016081c0e589470f961acc9688c89004a004401382050f821cbc2d542078b8a06cc05b81f083070d9c01940898e66043401b806f05960b7433a8207160e0fe493181df030602245db41cd9f6a094489040898112073432c8e2d10d21f8c4028221102e10ca0e6c36711e9060e399810d006e0f6c0378207160e4a2c0ef84f50e8a0c1c1dd84751a26060c3fe909706ee18543968deb039a3a4c1f0864b084d0dde5839263139e19fc138c16f0c51081e399810d006e425403782cb05ba19d409f865900162b5c40b871300660e94200413f83be043603783db021a185410382e10c5a0544021813f010b0a6c04286150c5a1cb46a2840504e22edc1598dff08ba373209fc207021a1854316806f05c2) (ReplayFast.packedGroup 6 0x1c4c39b886904f21e5c389873710ce483c1b38033147e1a6c996897e82d70d1c34d8182829b057c01a85950dce19d42fe4035806a05aa037c72d160219dc6518945009e150202ec71b1dc2070483440358062074c01b8035165e303c56085cf00ba3434901806f17b624f434d874680df00c46078bf90a0a480c01b814c80bb00dc56083a9181e173c02e88791446116c2cb85f1179220ac0ba87a503360664049811913162faa02ecc0f0b9e30142be85070e3601bc37985b50de230741d584570d462c0433b802d00ba27220a6cac108b62f240ba814c806b074c018803706be00d41e28191160a25d466f850505e2164a0c8c03103a600d401b836508b60642023c047195d06465418a7113e206445224107915604f4208403586ca074c0188037038621e422d80350a2a0d94387817d150629942e7820a806b14243978037080e170c1ee829913162c0454189f1148a2e149a581070b9e05d41c284010ab6010c01a82048387074c01888730bba070a105c6a109b217ca0e1c0370a2a0d94387817d0f3e16ac53e820f22464e9c0e18fbd14ca095c1228407104646ac8bd8b010bad0646091819083a700c40af851283231ee40c841c38afa120a07dc0fb19b501be0378be082bf057c1b38f0902be165427083670ce6070c34f82d30d9e214c4358e2c83872c942e78bbe832f29941b28bea82bf19cc018815f1a1a065c60b8b95074a1a7c3cb885102361a9c6c541978062057c27086730d820f140be869f05a606140cb85cf181d05f659783651415057e0af816b8062142a0afc4e10d8200c40af803109c219cc360816b02fa09240cb8b2f181e288c16985cf0b2e31ca0cbc70f09fd05f630a8b5906fa142436085c3080e262c4b280cb0556500c92e87ff214a139c234823f1b3905ae27086730d8219fc0b5824909ea3b6c27f8c1d181e1c642e780fc82d719fc203898b160e500c295415f8f3e16ac43985dd039647d420380bb059a1c843bc8d0b1f7904d61b48bbe820717b43c78eac81fb1aa4164406f8fce20b44ae4031806201bc3c184a7013e12b40a188a1050a19cc34f82c68117173c278406f88121ca445e80310286022c07e87290062050c04585c500de04d425381030dfe032c27885dd24a61b8a09ac1350e0e0c2429a858716e904d625384a311421384258894909e2177427a85cf23e901be4c2806e82071ca4291862d0962497438380348203187c03740fd850a129c25188a109c212b434f81a3025a352c27a84f10bba173c76b883a81a3004401381530a2203441cf40eb92860d7c255409f8e1a13aa045c03103cd00d6065878a80632bcc0a18973006a18940d1925d274e2adc331832701ba022c6d3803111ba027c1d583c1012a36d435a80eb212a11cc0be803306ca2a3c059808f151503ae2e3922b170a233c2ea856526ae139c247807b0c7212e409a881507fe0fec0f980fd0205027e55b8973257a15cc33183d920ea0b2c380922b212a027c1f885b10415027e299887d100e03ac261809f08b23672075c5331b4a0d742e7896c806325cc01a80dd0c4a49749d3927b090a40842108030811703744b986250346497495e93a70b3a07142118e3107820f0c04a937d007e1f3c0184035828600d455b808b12e64af40ea85730cc639b40ed80eb08ca0b3414992e31d8e41d438082f32456425435a85330202069c05983650066065c173823b197e1c64307816b10b6145c0af416b844213840e1415f8f2e21f41678807077d040635a81a701660d94019819705ce08ec65f87190c1e1a04282896681d700d40ed808b03aa0f641e080d5257a39b41ec80eb245613d435a85a50e5204040af80430c59057e2ad855d089e0fd426941019cda498c677845481d709ec271408b806a4af42ce848903aa0f641e081db01aa2adc95e86b50b3a075439485dd0116010c4b284f501d618b2045c05b1a9605aa01ac4850069014609e84b9119e0e8c353808a806b49ec24083c307822adc4b992bd0ae61ca473681f70eba00d42d2813d00a2010c080813d09160bf40af8478820349ec430927b03ee178c245862d027a09e433183f90bc215c42808de5026a11e427c8433072a0b4c72f853880a3054c227861f00a2019201ad2bd1cda120493d83c1078607dc3ae9021156e00d42ce852d084a074c24593bd06720404243c48704a2092c7bf43399cda0ce2240c48507b111d623a8933109911e623c84808a7337943cb81351d1914ce386870f032d102e201840b0f1514b695e89730c3e148e394840d0a46101447b452b8d6a272c8c08a9d047e3f1407c85268a5334141b58a928a4f1ad429343238e5a0c8a293c9cb2361116e1dd845b0e5a249a28ace79201d0c1e5bd81231555071e00483d882f70c1c0bd899307761cb46ee81c68a27308c1b28a928a17305c1b28a8889ff0d945499233141513ee4078be089d713ac1b2835f149113e6537836517ed0dfe1bf8a6906ca2fba1bfc4f906ca2ad45de837f17d913e651e89e306fe299a278c4f106ca0d7c52644f786ca0d7c52344f386d6284a278cbd106d62862275cbcd06d6285226bc4bd06d62872262ca1706d62f3a251d18b06ca0d7c25144c3950e0d9460a40cd8bba1a2a005c1d501521d3c35e80cd05b64c6c00544bd94a20d945ea44b183ba1dc46e58343019e0562256c4ad06d6))) (q (ReplayFast.packedGroup 6 0x46a01ac107006a2bcc0048110826b13d400283b106e60732088c5a31cca04f4042814d0cea2e7c36a8e2d10e21f7c1b884f501660af415a812320b1041e01a800915e6168c732861500623b7439692530d0a041c3c582f90221041e04283170cc6177408b8153020e3ef4220813482232bcc2d18e650c2a00c476e92530d0a1ffc01581110cca177408b83ab107a041a0c3c3d702b105f66ee822f017e0b6c5c640178236005a0bac01500520e3c07040dd81ba273a0b7c5cf033d012633f890704322c1c31489cf00921bdc85e87d482db241c01582190d2903fe10c804900e21722053c0130432029c5db40358012169430980ff257a005433f92530c9a00d20a6c085029a17440ba41539cca169c2ee81070cea0aba07fc5a50c26108c95e867f12f200d634292bd0cfe039423787ce801300c407f878302da057c30a85090e5e00243ff878b02a6118c4a7802d006a04e2004c16d0c2a142414c840511b2106c2b485670e9a1cbc0b783d7039200220b7c3d902b21c54199415382da1e0c0af92530c2a14243ff878b1d3e05bc29881390c4e054c04c8c270c960f5c3b1416f931601fc27a802b0d060844002837282db1e0c0b4416b8e5e1e2c4d6802a82d319fc4838b0f02be00ac0a98099112a08ba0afc219081a2c1a01dc4190075046e30c82110c5903fe07f80310bba045c08d872d0b561e7c77187bb2402057c16a80050395057e30a8d450c4a08444a588d91249046e07f81170236177433f879f1046480433a81ca810b0214285415996fe2e3208dc0ff0b55045e1b48872822b1a4c1b28a3e81ff00c457989f724f60f841e1854903ee07ea065c8eb04f902663978414812b0ff48ed406f880e107202bc6a90191011e27081028063015c66c803103be015c0238031019600140d1818701320d1c33a806f012a1c4c1da83670d420f32037c099068e19d4385806f055a03fc223844d0d42024c3a587ab02da0d9c1aa40ff8e2638b41da836710ce266c27d83488197015c023803101321c4c33a8733019602540b583b4819713bc2df81ed0b5207641028ed081330dc41db404780ae011c1a386d50d3e1c4c33a845b04f20ed404c80958ae6015c018858f173e16f404a82a881331c2c002820d088e05bc2264047806216fc02b891b04f20d1c36a869f0e2619d402381d3178a2e7a023c0310b7e015c48d8279068e1b5434f86750e66011c1138658808f011c04c405780ae00c406582a510f1032e02b8879095a1ca439e81430cc619e445080af01960354076c5d309e102c605884f709e50356262836506be292a065c6a90d3e3ab444686c7023502c627b8bca815f12f41af84d680af00c40ef805680b72e8458b828d1a69015e02b805b041600c404a88ab027a02bc6518b0124ba013c20785bf016102be018805b00ae025409e820b11563434213815f015e0b2c06585130ce6367426d8196819711942df80b1160e49749b794e5094902c639d87ec815f00c402d8057012a04f410588ab02fa078403a80af0162144c169806b1e0d02be02d80570062025409e820b1156035204ac6151c521b0c43b850903a622ec46c934b02721ffc84b81a3005a09b41c1405780b601bc018820b084e02bc02d8047135e032c02b84650b7a0254046874e819700c41058427015e016c02380310416078403a85bd1236185439680ed034603fc61887c3019604e207fc6250f6207e44a240ed8c2a075c583404785aa101c14c85bd008e27b202dc05b00620f6c09e820b115605f40f080d5135e02c4076836520d62faa06ac1e10b7e01d43f6407f8616045a02dc20b0062109c02d80af027a22ac0a6817d03b2078406a80b1135e03b407f807f0bf618142aa905d0ba616dc08a8d4881ff15542d4807502ce40ec0ac8289034640ca06ac13d115616fc277849f0aaa16a403a875320b2413c21a8f10815f22ac0be815f015e288c549820f05a60642057c365036e2fe204cc67f03a1016e01885bd03c203fc03a81ed135e01fc662805a80ff02bc3a7405b841600c40ec80ff03c201d40f689af02fa03540e7805b11de0cfc09c8ddd2806009403f8099045e094412b841f01a6179c88840d5806207840ec85bd02d213b430480d50a6e20944754169806207b44d781e100ea07642de891b04161b8436e81bf02d20e2c2f3895e82d305f42ff81690346189471886650f8505a623c807f090e05a420f41ed83c213bc20381ed207e003207fc031041607842de851300ea19fc33980fe841700c40ef8031257a050c5798277054a07640f08e6d0c0a082a10fc36517d1082e3a7805108b908163f982ee834b166c43b85091122202c0d241d38b360f720e1c5770b25066e9e68eac833316a44558555027a0662058c0b1141504562aa811507fa12da0ccc9cb0d6a41820c1c23d030502c6532813d115602c457489f083230e94387874b24361f3412f82f7132629120bac5a71cca04f4455866920b9057e289869f02f9053644f8a7c822b2fac6888a651d22345a01ac3c3022900c601a8031010b0d9c7844031806221e404280350e1619d42ca8e2d10d21cbc7f5814d006200dc13c816b0f2d053601a815f0da9021601a85950cea053403787130e6e21bc43387b3241e203c0ba8cff010a4f0c20985d10756087c32041758062053401b806f006a165433a845b0e16) (q (ReplayFast.packedGroup 6 0x5e1ec802d05c21d3c91f860517310046152867f006e3ad4171845b03c2076403a829b261212a42ec84ed19420ac40fd8637002e0b8c36083d104fe189455c87510e9e37741c2807b26ae139c2d9868b03764ccc15182d8801700c4004800b120e25e4326897310f21e2402480dd002200d42d4843703be25e44b989c3133a21e4945862300761bec01f83d716bd00fe0ec881e807704f44b985550b521a1443c801b066a059c0b086b5033219d4902401b867e076400d40358ece01fc35a86ac802325cc43c87890b7e07443a785550b5201fc35a8ee6801700c4004800b10f219fc01b8eb505c607840ec829b09da328415881fb09a2004400bc03f008232f2008c61f0c4a054476889650b51002e0048143001624e435a81df01aa02bc45084130d5201ca005c00b01aa002413b84eb0a0602bc209871f0942027c0a188a1027a1ca439f85730cc600c4354801107f20ff408d80b10b7e246c57e8017041a188401a803b0756233c6778e090cb61a5c179851b006500ee19f89bb045d00d606a814501da1d6200bc62d0c1a1c1402181fd0d6a05cc1de81af231a439482983810355004635484130e3e270440487af0f66114412286428017002413b87290e7e050c0188ab70016046c06e81c5006a00449d380168023046c31687d5007e1c146a0801103b900d60a182770b7e1d3c0a6925300a1002e13b87290e7e050c312873b0016498c06e81c5002f0144442400b84ee16fc3a7811100a20a741a781c4801300c401a8907001621e43c48017001225e401d86150c4e021427a80650d06300c0868134810b2dac18b85ad052205b201dc035006225e4483800b10f21e2400b804902d216b4103802b062e033201ac031001621e400b8009006e19fc30a80350236197c10c93a7007613d403280850d0616b4601802b08360a9a042c0310012005c0058879006e00d432f821900764e9c08d867f0c2a17145e3812d0056106c2b4808502521cbc050866109964ef2050c22b108e254440d408589ea1a0c032c0b306e20dca01dc0a90b8e24840ed8162806b002c00480370cfe185400b86250e7600d400284f506e61a0c601810d24c604d201ac5c705aa16b41e28cba8017005c397873d0cf2005c3c18143001600ec253400b8062002c08d86790012005c3c18143031e4af455b81d501ba019404c92d1010a0864310802b0a1e00d4044c0991b4e4e9c27a80e90d06022419a889314ba29ac1fe80a0806b005c018811b01ba02640048ab7010a0864015850f0f06369c9d381d525a2050c95e806509ea1cbc0c780350d0602241e083350146105c0ed86328147143c2b48e6b0ae102867cb824522b502261e88327067e0f642ae828f08523a6c04480a10fb61e441c84089a08e1f6c86e4085823618b43ea80a302a5002e00480170f06050c01886250016129c2758061016205e4278400b802e00243c180310c4a002c33c9263139e1cec0a18089010a03a605983650792130a044c9cf006a021627a81a6806b02cc27084d9043d002e55b85c70015005e00b88790e5222f400b84a710f2050c450872901aa02bc01a87410ae617441c4888f0fbe3a5c05881d10b4900d600b80af10f2050c450872901aa00c40048413006a04046a29253010a213c31284050c7202243c5865a810b046c39485c5178e0fb424b403f82360e3c14b40178012005c0188037007e03a407f84f50b46076c03a80851bd6086422440858012005c074803101fe00dc33180851cca045c2fe81ca81ff05ec73285a3014e494c66e40e98012005c01880370f3e16ac08b85dd01d213d40e591f506e202ca074c5c51a6204ca01fc009002e00c401f8e650b4600dc024867f12f21a1491580cd89ea112201fc0370cfe241c0248b0f0b561f0200bc03100124af40bd85a501d2494c08a80cd007d00260048017028621e2075ccf916f902862608f328117377411785d7017e2e3200bc01700122bcc43c40178012129c00b803b81d6228427080af0116040a01ac4a701d6138404b80d4802f002405788a1094e138443c878301aa128c04b4009806200243c482e30cee005c108811b0ea20ec46ee8454802f00c40048eb501fe3ad41dd83c30782244c15881e505820282004c031001200ec0838009027a005c30a8af3007600d43978031078a16b409a8b0704324e9c00e8685004e143c20d88910ada0fdc2648155067a1ff4330871502b104d62d683c50e5e00c439d928b026a1a1410c862508ce00ac4ce841b096a0cdc2b6407f80fe272a0b0c16100ff1b5435482ac802f00ec0048031020e00d4018803b02fa11f4004807f002e494c0e380510b91005e10c801701ff0e3c0c3407f82fa11f427a873b00fe005407f867f0b5a112207fc9730c4a05d40e3407f81fe103a00ec78b0056007474f807e82a71c0c37e861702d5053610c80a70776005a01dc035001200c40a68af30062185476e872f078a16b4929868500760c2411484b320860d042b18b0b24f6241201dc615180604a401587070816106c01d89bd110e05542f1414d829a19fc2d68317040e05b20a6c72f257a2adc053925300ca186410883090236044414e834f20ea0d14028844e8223124c24e874f00a200b2032c0a701ba11f404c802b00ca100c08885690aba105c19f829b071e0282088c46b053609bc0504107a4c6) (ReplayFast.packedGroup 6 0x1cb403b8615191231340658ccb03d61f642b19247018e031401b86bb1002189466640178012001c005800d05fe1cb403b8b490afd0046579800d85fe002406380c5018602e400f88e91222207a005c007001208d439488bd000e002411a8143018e031406180b9001e1ae44749247015e228400582a5094e13f4270800d0d4a22fc1b28032801b45e41228fba8017001c00482350172031c06180c511d223b41f483b9001623ec1e540078012001c57980010019001e0008009000e0036006837106ce226a006c8c706ca2462003c011001202e40079247018e030c06288e90106344c00380810042050c4b992bd054a1e0c2b9800d176e098c31086250072005c0c7897707ae26dc044801d06ca00cc48a89010d56032200ec0071186015c45440179c660022006c0b9018e031406188e9001e0084176800c8023002406380c30172031447488ed067e003c923802107ae098c006c21d08a9002600482ff001a1cbc00880170e8a1bf43a683210fb2007445e8213000200bc0188035160219dc24a8037191e32e406c8896806b002400680170e9a1bfc39782ff0dfa0c8400887450fb2084c01780310096000445e801d24a60bac2d982c30cea11c408581310836157c01a88ff068100d600482ff001a1cbc00b87d90dfe1bf4190804b00221d14929874d042600bc0188001117a007417585b3058619d4238810b025604c420d855f25a6123c3128569270e18e402c876b0aca0a8403e83270456192c1e586ad08f612ec1e981b9285e1e4a018c2150b3604da017c009001a004400b872f05fe0c843ec804b117a494c01783c5189100be0048001095e079a00bc011001a002430a81ff0fb10046004801d001a4acc00882ff0e5e1d143b580010fb2012c92980170286084c3a680d1006e0d8c10a81370b36079a00dc23f0b65005e17586b50aca16cc356801707a611ec991875c802f1d145ad86a919f90046004800d0fb217ac109815303fd00360048017001a004400e8b010cee006c3a293f11972036437084990fa1006e00b800905fe00445808c890c020c82008c01700120044006801d05d64d2c579801b005e11c42d98675058500be00b861500120bfc008801b19121804313401b8036002400b82ff00220c8c1148af32696003400e82eb0c9600bc37f874d0d0a2b8c2aa81e90a6900be00482ff002e0044191822904560074006872d19122cb4085817103de0bfc64f834280370034004801705fe0044191822915e64d2c00e82eb0ae616a425788fd042a149433382e51c9616cc33182c30e2600ba00bc00905fe005c3ec92b3025612c43948037003600340bf401b8012005c3ec82ff256604ac2588729006e002400b87d905fe4acc09584b10e52003400e8048802f002400e8043002204640008045002e19d4389804100361cdc434880504c9006e06d836d1362196200bc0450012000400e801700863adc106801b00a200ec01a883100622dec168805a806b002400e801b0002010c0228017041a004475b821305fe43440da803f0069016e6888af516f6096c1818ded0519014633f82eb0586149c35a89cb1d4219cc02d40458012005c008821305fe125c37a87670089012633f82eb058614a43398526808b00040f3402f86e20bf401783b48087004400480170426010c00082ff09361bd490a81e680870bfc2e18c91092d01061b6877c80631c34020857715f600c45c140418aee345a01fc397007e1c343cd87c500820b440218afb0f7a2baa021c70d0e961f841468c9d075e0f52020ccd10f7a339a01fcb83012a2dba01dc9ab084a36fc18a403599be2bd46888ca516f60c0c168828d1bce03646f1403185a20a3200ec2170fb1006e004872905fe4acc24b82130fb1005e3ec800880234acc004400d80020022005c6f700850026004800d054a21e40ef8009001a0a94018800b002237ac10c88790f1225e4483861508b6005c09e801d0a1e106c25a87750456006c1b78890803704f41528885007612e433a88aa802f37ac10c8e29002e026409c4011801a0024152887903be002c004800d054a19dc33188790062185422d8011027a006c01a811b0cbe08649d3801d0a1e106c2b4803b02ca224201dc13d054a21e42b9888509720e8c0c188aa806b3434331887907f218940028513032e22ac1ce869d0f361e5c3e2847f0a3e1ba428282cf1afd006e09e88790b7e029c3a7925309720e8c45582b3173d00460e988771c521b0c3128139004a0112006c009001a25cc43c81df001200344b9800b0e5a00c430a8627128a37ac10c887902f625e400b85550b52004434281d90f9e112200bc22b0c2a189c3b38b6b070e425c00b400d8016002433c887903be002c33c8879006200240bd86770c2a1cb400685550b52004401a865f04324e9c342803b003607841eb80ad03f500ee33b865f274e1a14327887903b21f3c15340359a1a0fe431280050a26065c3f7839d0d3a37941bf40118b7e029c0d4874e801b21e40bd86770e5a16f43b3815f0dfe003400880e10c4a14ec46c8473002f061c01640118e0250241de802503b90036380872d05aa101c006829902720c8c4f681050c960a543b1834280170024018800b054a21e4008890712f21e2406e80490132054c01586270a1e0f941f381df07b61cbc00b80510e9e0cd42b885f90ad9)))) (q (q (ReplayFast.packedGroup 6 0x3adc727403d84b2095c6fc803d1b9d01c6049847700620a3412c825700e200f475b8f4880e33fec9d38efe80d31ccc02180010e660114005c00b16a201a4037c007079e2dc2034c00b16a200040214065800e1e144d983d880af2c645d38eb715d1002e1ac800b000e015c1e78b6c80af000402b400b80ae00c4003800106b2002c1b28aac8017001c54d805700020d6402d92ad006204f41b28bb1175619bc209806b20a2002c78a4061800e0d9458c405b823e04745d440578062010c3a18a9b0e7a1c942b98359000e0dac61d8c39158a310443284131006203c2a68c3c809f2eac2e98bac809b18243a14045800e0f3c511834d147100c601881df008500c6486873c805f00c4017803680770d5c5af4037800e00da018c007006200de1e78a22806316fc33e8014805f19f439e87430dee1c9c59485a480274d2c34280130d2207c402189bb0e8619f459b40298d6e0072009c013117200a4016d3f919921e12014c201002622e4013833b005200bc125802d274e02947c6402d917200b488b402f840222e4013833b1efa465c9d3802d85ba2de2014c201002622e4013833b04ae02948cb4013805a004c12b82510052443a016d0cf1d15004e01690cf046208cc00980bf248d00b67be824b1e8a00a68678e88804f0f1c5cd92708043001c010802718b900860108cd6804f00041a68bf080430d4c62e401599221cf2008c0a90b8e00b40088021005e00a401380150806177c24892430c120fcc3a2892d118100be00880a9005e13a4921931b00a50086010821700c100be0548e390022049c069802d004200bc2c680df127100460168021167a02a402a922b091a0044046402d804202a42e380370e9e19f498d8317005a53940718b3c8043008401886250922248425f81df09ba4082018c0310b8e02a4037874f0dfa1c040388a75063e18b401288cd0365008601885c700422aca018c0870172031c0ef8e07006100862e381d5274e00842c682e305b61d3c3fe82710dea1bf423886ad016e1cf4263865700c9008605483170b8e0a3c01080d3057e014c3a7403189fa2e72010c0df0e9d006634b8928801f001c516807b06a600045254005800a00640078ca31a8e0084026862e804319f40108813063e000418082ff078e2de4011c09b00d200c2010c62d05f6185c72b400f80320004002860b0e9a257c76893a70436008400784490c4a1b4c011862105f600ec0ff804f063a0c044c78044809f112417d8e57004e170409d8320808b2de42228090800b0064305874d12be3b4400293a7001e086c22486210002189417d803b03fe289a00ec3010039008e32582c51b9500667688019000a4e9c4af8023009e1894224402380321ccc01181e110f1008e768860b0b82006400293a712be003c21f82fb007611b401184cf0da61ccc11283d901d5008e21f82fb099e1b4c00280450e66163c1878023044a0f64003835080470784143400f801e008c224840f1cae0bea00ccca7003100863aa802110be18940724021887e015c17d40198042182c2e0895f1da2016c5608c0f17d62fe428283fd00fe0c44597821904224e9c22486d30c4a19dc045843d02b20bec1ef8241282211b400c407f92be182c2e088aa80b7257c30585c11156257c22f8ed112be182c02d808107f22c0401085c10d460ff45758d2f074e01fc406883f1c3a10ac2218d330c1e1c6431e40819a920ff4690405b8042182c2e0895f00b602046a48b03024601fc40685210b222a0a02dcc7d075a016c1d3893b13e204f445586250d9902064af80210c161704455807f101a254c22f407f841a1f3418d800705ea010201ac0351619015e667803a80430084768895f0f0e328c637860b0b8201fc369808108a6050442f873b053a015c041808515822cbc12682e9012610c421c8efc810b015c12682e9041e1a242188307046e40e2041cbeb041e2dba040c07f0c5a185c72b8e6d054d01fe65186e10c5e02d4026407d8ba220dc3f2407b869a0d6450b40778016213c21189ab004e056c0c640738026210a036c9610cd501a622584392371019633a89ca80b7145473c8ac08037005401180290e8a016c00d806509ce01a401686531bfe0f1c9738c071a7600042b287a303e64974112827f0aca1ab436d82690c4a19f43df85d5006e01b40a781bc80d30054013802908ae4a040d087610baa30d421692ff08e21b5c368875d0d5a11ec3ab92390d1501964d98785045a11ec0168ca1019e0b1428c86ad0dba13bc2f180688037005402d87450052006c11889b30f0a11ec1ec8a271dda2de200dc01500b6009c014801b1bfe1d9494081a10ec2175461a842b01ee12fc27e86090d09006e00a805b0036139a02dc745276e491c06080f125ca023202cc8590661015e3988cd5089610c479f402b843208440154051848e09747a84049975e2ea401f8baa808b039c65e4043800e0b7a020c365147100fe2ba85d10f521f9201dc6491b7d00e601c89f905ae0b44504403985a60b4452a40358a861512018cf8708623e2a006c00d12823392017c0d32991008633e8d94803f1614089401d835a0ae419d4017819e2cda008cb3d2041003616b8b4c8017109421180c1121500261d3816e800f00240038087005a02e4040800f248e2532003c0090016005c00780b90186001c006801105fe) (q (ReplayFast.packedGroup 6 0xd3462f4049809201361a68c6a8093140c1a681c3159100fe000808b007e433c5f9873f0df219c495e8bb10092333c736804d005d022e02487430cc6433c00080890ba2022c5f2867d183615f426c81950d3a06240c2408b8002433c01f8bf30e7e1be46234049a19e333c95e8c6b06b229da01fd0cf199e00fc0008bfe807f000495e90cf176200fc55d8bb1005e38642e98c08807f140c00481df0112174441a8803101e4a6c0174021869a022a004c0090e7e1bec08c832101160d34004d2bd0042012400481230242276a004c02100124af40508ac68043028c0048ca7199e4af40ef803f18b2318c04b8020807f077c65380a30092333c95e8121145a00fc51840a38012012486792bd18be0484519400980921c3c65381190e7e1be48678ccf257a1f74338886d001231ac5648c51190231e463883a70d3a137c2e640098e7e1be408c92bd10da19c43ee8049194e1c443a18ccf01321c3c0048c6d159a31543738c75074e141c9148c828013198c004809718950026354870f0d3a137c1bb800925250126653873f0df6046419087430cc61c4437c90cf199e4af45d88bb50d520124338886d01122e9c51f887e809304640508048807f048495e8a370d5200fa024c73f0df60c848678743199e4af45568bb103be19f45da86a90091028639f86fb02320c8495e805b005e4af439f86fb02320c8402d81231455007e00f8176801b003416981471665027e04f835906d6311204fca3706a6295204ec09d047e091478e409d9e36095c83d4081810228aa04dc34d18a102661b28a30812f15f404e4031854a00c421e873f0e4a26ac0928b12806317a401882a50e72025c04c809b220e4434217910906f2115204dc09b04ea001c04f8245227d027e3278e8881370a94003824504263bb411889ab0155026639c80970c123dea04bc2a504e6025c79d8679000e16cc000897d084a0c74182830102963c1c0ad8f7301ae3c7204bc0070882441c33c8e89048a44e204ac5970b220082049c001005d02460038b8a811f1b54611408d8b2e04fa028c0511f1e09148a9408b86b200ba044c007175e0d6450d4087a68249c2042c087010a322a043c00706a630b2042c00700022f041a68c2c809b16bc69b40378d0e0dac1ac8ba4805f0114015c0370f0600ac26a8037005e288477684e109b6286c50985a10412101c4a480bb099a4e9c153402b942e00dc0178a2100563bb450d8a1d2316025a01bc045010e00dc509802f010a288201bc045006e285450b850319563bb4026407d83362f82026ca17143a00bc510871b006601c418c860f1072513c0038329141900de01b804d054a250a026c037006601342e3801113e6246c5078261073600bc51086a70d2e285465581f507f2382c5738ebc809b00bc51080330d4e1a5c01b8cab13b2013450d84e104aa284403e87450302283438e86f1143101f64ec802f14421a9c34b8a0f033a342470784e5141901360178a2100661a9c2df859f16a219e435a8ee70e9d00be0178045000a19f44f4402f805e284c044804d0116462a026c4d9009a288c33e8193142e3bb403e8a1d0d5600ca045c08b0a3a288a045c5950113001450d40879dda2872015c5a1010e00ac8678a1c8057285c38d889b011202ec62389490a1a00ac52b89f30d3e03f2044ca170e36284c34e8a5701f9021e44d87270a1224ac43b8b510d86284c202861f0cc619e444c869d143a283c047871901fa0ecc2e581a51419021626d869d0e3203f404282a514ad021650d85cf14310136399804480873c4c2a58f00800b010c00080050089010e02180058cfa013433e8e5b010a35343468004810b19f4391406f80860004022c0450086000403740719d9a070418c4031802a002c01883530002293a018c359002b002c0038015006201c4041c36b187d0206003836b187100c60188071800201c203fc70d0e1e2ea2038c0710e7a1bdc37a800b13d225ec3a1407180de005201ec5cf175900c6005800700e201fc18b8081006200f2040d151026101fe00a807f000e0dac61b407f80e2010c00a807f01020d84041800703260a2c5d5408398ee010a040c0430016001c61d819313d101fe03880150b0217442f8882b100a001c3de836b18720a2c01e40718016079a034c0070d0d00f63438ba480630dac00ac07f000e00540188a2910822ca2018c007002a1d0c2b9800b1462064c51685d109b235b403e8829241e28d400386a71dc228dc9578a32802b31dc03f400b800e002c034801514722d443a18a9b0e7a1c94516857314561bdc3888a3308260a0c65885d3145d0056005803100d200544f8873d0dee189c1fc872513d62d444f284130e222a6c4f187430ae632c42e989e6802b002c01e808116a22a6c39e8725002a297c52d8a590e1a140c03889fb075229846e883290c8d01c60388080802b02042df8014807b00f4040c00b00ff010c0008044807b00f4038c73d0dee1bd4392874316a2002c1a58629274e1d3c32686030bf203ec1a68a56807b01a4005803d14162d443a18a9b0e7a1c944ff857313fa1c44502841307fa32c42e98a00807b0ea401e820d0d42002c1a6807116a21d0c54d873d001e15cc1ba8095142901c6034800b00860004511403d812611dc0388031000e00f403f85471bf2376c123825d27f203e46db407f9bc6) (ReplayFast.packedGroup 6 0x1c00b881d001a018c1278b5f000a0bac00183590012014400a802e801b000c1ac8009005e00347af800700ce00ac0068f5f0006001c03683c710b2021a007c021000500360028009001e0034009800d0002000c1ad800506a619cc682400d800a000c1a98009001a006400682530006001c9d3927113120f1c077843b0fe20c92007c24f16be003c0288011001a0014001835906a600241758015003319cc5ec4015851e001c00e81768023003c0288b5f049e0014001835b06a60024003801105d62f6c56c8b788023000400280090025003e0028009001e0044009c673011d00465af80070012000c1a9835b049e003c000800b17b5003e5af8005000e0164006c00500124ab4000866f0ce6306a005c3c710b200a2002c02b000a000c1ad835906a6001c0128611149e4abc33e873d06ae0d2c37b87270c4e292c39d85d1007601e414f815d103a1794121400986ce0022001c03d0bd201bc005801100de0054736800d24e21894736800d24e24adc0258001007a0a940078003002a004c0c5803f02761ce43108108802739b4000803d054a003c0018938801b000401e82a5001e004c001800d242a0c7c19287050c5a24e42dc400d803200f400f801500020a940078625042e08342e98005054a000400382eb001a00c43e4823f04ae3d72001c0070092006c01b85d3000500360008007013e0a941758031013a0b5c0068038803f3bb402040138002001c1e3803d054a003c39f86f90e4a00fc1f78aaf1cee213c009801f006a03d4011403f807a1cfc37d8001054a003c003803f0089010600382b6807f15dc0098320807b00ac037803d000e005433e809e801f001c007836b187500ae021806e80230044015403d80de010c0038015007a19e401f836b0b2e31043fa8046807f010c01e80150cf200fc0038a33012e1e0c007403f8086001c00a803d0cf2138401f804d14660104081404d8086001c01e803f09c2005433c836b18821fd40814045800e020201fc095007d010e399800900020044017403f8b1228aa01ec007010628c2004c03f00120d3401e40099dda002c1b28007069a28dc03480090ae628cc02380418b9e0062005c069069a0d94003803714620d341b2800700120a9451685d3001615cc33e8eed146e01f4519403f800e0d340204037806e00641a68359012500660038037003228ba01ec67d002900de01b800706d60d6461e4037800e0a02012c0450002024200cc001002339b41b280370032077c022800906b2001c00885a50b8a1d3c2ee804f0d1500460088365006e00640ef808903aa0114004857306b2005439c80070b3a2ea401283d9007a2e9c02a922b0cf21bfc00d8c070dd500f6331808d0f5e20bc133867d17690096003836506b2011401b80090b3a2ea400c81df011215cc00a8663004a2e9c0d8875b011900961ac8037008a002400a8739000e0d942ce807f0032077c00880890ae601540198ba3004a01841c982930d3609846d28565008500962e381df03b60b8c915922d007e1b2c05b401186ca00dc00c81df01120754022800906b2001c4698a4302ae16740128ba9175a019401e817908ea2e9c00881a2808713649158ba6803301341ac8365008a00dc004800700d6014c93d808900b6167400c804320422ed42708f0e8087001c1ac8045006e00240268365002a01ac029927b00b6167400c89f70cf608cc0218f0505c608fc78340538b3e16842ff8019009e3c4a021c06b06b2001c1b28aad00c20ea40268015008a00dc00480530b3e16842ff860911a62eac5d4801910ca3c14021880d04723c2c3d58f030ea63c5c186805680a701ac026800706ca0d6447c8015008a00dc00489f724f6016c2ce80191e0a08fc783826b00a5016e1ac8015008a001c46980538cfa0d940448359000e408402f8bb4809b011401b804d001100de0038036809b04f429780450b422364003895513ee49ec039822d0e9e4df402940498e8a2f0a01fc0a902c6248200ccd2d00b62b1c0908aac8013000401f80190e86198c66792bd00122eac024805d0065012601f8ccf257a013a004c03f005e006400490cf199e4af403d81470826161403b90b30b5e413a01fd2bd194e00fc1a68365146d00fe1a692bd199e1cfc0048019007e433c42780490e861bd4312873b0ece077c189813d009a0d94516404d88263c2c128902e8093006495e8049012e0262024cccf00324af45168c690b2e011c2e78c66807f00641a6870f257a012404b803f00e2006435487430cc61cfc38892bd009a0212038c3a507c6077c59d404d8d821a7c15d8c910b7e2cea01fd2bd0e7e00241a6801908261aa4360870f0e86198c38886f70df218b4106804d007e01c404286970742311c63040859c121e5c1bd40718032025c39f86fb257a0e9c042808b075601c463d81df1595022e1ec828f071902161cc83eb03be0212026c6a91012200c40687b30d8e483c3e68e3d1d9a1bbc1d5831b07b21d242304049999e0d94007403f8aee3aa200cd0cf257a00fc024809b257a1d0c867803f0cfa022c95e8ccf219e00fc02684e1257a1d0c867803f0e7e198c38885d100320d3463f409b869a31e2024c73f00921bd43b34049809200fc8678743257a19f4045c34d1901012601f90cf257a012434e809b10421cfa024c1df007e433c66792bd0092))) (q (q (ReplayFast.packedGroup 3 0xca008c00900060d4c1ad8bdb0cf2002a006c02b001a00140018e6d0292004400b80f303c6000c3088c1f127200141758007013e000c308835906a6293c56884e1042e069a008c00d00060274197832d00210036007800100de003c006800500060d641a98007013e1fdc0ab815b1d02005c1528177149e02f4002807508de1384462919480233d4412b9136801b04140878321001d002e001800d065e08e412380070016255c03390768017000c1ac8009005e00ac001800d065e08fc12380070022002c4c78b5f0d1e4262008c003001a0cac11f824700a203e48cc400d80060d64004802f000200340318b5f000a) (ReplayFast.packedGroup 2 0x24003800f1dda0ada006cd0516f2324c5b0899f1a05002e0078009000e00b2004c00306b2002401780010016000c1ad800d0cf20092006c011001a001c0a5800510c221641e392710052000c1ac8353013e294410b82230d5200e48a3401180060d4c004801117aa088c0028bd9001a0eac0058663025e)) (q (ReplayFast.packedGroup 1 0x3c0138005058a002c19d82170019002e001835b06a6004c008800500120b14003800f0402009c19d800b052e0032009c00f0012001c2a782028023) (ReplayFast.packedGroup 0 0xf0002000c1ad83530026004400380090402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41305 : (runProg 6 (evenMask 217) (s41305,get4 s41305 0) p41305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z6967,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4776 u76 76) u109 109),Z7849,(R u65 Z849 65)⟩,⟨Z1743,(R Z5386 u117 117),Z1743,Z1743⟩,⟨(R u80 Z2489 80),Z6116,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,Z7220,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1077,Z1077⟩,⟨Z1937,Z5500,Z1937,Z1937⟩,⟨Z2720,Z6464,Z2720,Z2720⟩⟩,⟨⟨(R u1 Z404 1),Z4272,Z7506,(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R Z5033 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5647 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6731,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z625,Z4564,Z7632,Z625⟩,⟨Z1464,Z5282,Z1464,Z1464⟩,⟨Z2249,(R Z5835 u109 109),Z2249,Z2249⟩,⟨Z3384,Z6837,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7047,(R u65 Z29 65)⟩,⟨(R u20 Z921 20),(R Z4796 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1814 u100 100),(R Z5413 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u114 Z2590 114),Z6208,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z289,(R Z3994 u76 76),Z7262,Z289⟩,⟨(R u7 Z1132 7),(R Z4929 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),(R Z5547 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2792 62),Z6529,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z456,Z4326,Z7557,Z456⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5198,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2162 u46 46),(R Z5730 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3033 57),Z6756,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4632 u109 109),Z7713,(R u80 Z679 80)⟩,⟨(R u62 Z1515 62),Z5310,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z5918,Z2280,Z2280⟩,⟨Z3446,Z6864,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,Z7144,(R u65 Z64 65)⟩,⟨(R u20 Z976 20),(R Z4819 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u36 Z1831 36),Z5438,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2637,Z6276,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z322 71),(R Z4038 u76 76),Z7288,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4950,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R Z5582 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,Z6636,Z2878,Z2878⟩⟩,⟨⟨Z491,Z4362,Z7584,Z491⟩,⟨(R Z1389 u92 92),Z5222,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2190,(R Z5761 u109 109),Z2190,Z2190⟩,⟨(R (R Z3121 u92 92) u122 122),Z6800,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z725 7),Z4698,Z7783,(R u7 Z725 7)⟩,⟨Z1584,Z5333,Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,Z6880,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,Z7169,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z4855 u76 76) u117 117),Z1032,Z1032⟩,⟨Z1888,(R Z5469 u117 117),Z1888,Z1888⟩,⟨Z2665,Z6400,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z4212,Z7378,(R u7 Z341 7)⟩,⟨Z1222,Z4981,Z1222,Z1222⟩,⟨(R u36 Z2047 36),(R Z5617 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6688,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4438 u109 109),Z7612,(R u28 Z549 28)⟩,⟨(R u28 Z1406 28),Z5245,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2228,(R (R Z5792 u109 109) u117 117),Z2228,Z2228⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z804 80),(R Z4740 u76 76),Z7823,(R u80 Z804 80)⟩,⟨(R u1 Z1677 1),(R Z5365 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6056,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3619,Z6900,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z6988,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4781 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R Z5392 u109 109),Z1756,Z1756⟩,⟨(R u80 Z2498 80),Z6136,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z247,Z3882,Z7224,Z247⟩,⟨Z1088,(R Z4887 u76 76),Z1088,Z1088⟩,⟨(R Z1950 u46 46),(R Z5513 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2735,Z6480,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z4286,Z7515,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5039,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z5710,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6740,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4590 u109 109),Z7662,(R Z649 u109 109)⟩,⟨(R Z1472 u61 61),(R (R Z5288 u109 109) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u36 Z2253 36),(R Z5847 u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z6850,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7062,(R u65 Z33 65)⟩,⟨Z958,(R Z4802 u76 76),Z958,Z958⟩,⟨(R u36 Z1819 36),Z5422,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6220,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z293,(R Z4008 u76 76),Z7266,Z293⟩,⟨(R u7 Z1141 7),Z4934,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z5559 u109 109),Z1977,Z1977⟩,⟨(R u63 Z2830 63),Z6580,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z464,Z4336,Z7567,Z464⟩,⟨(R u28 Z1342 28),Z5203,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2169,Z5736,Z2169,Z2169⟩,⟨(R u121 Z3048 121),Z6761,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z685,(R Z4644 u109 109),Z7726,Z685⟩,⟨(R u62 Z1520 62),Z5317,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5942,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3456,Z6868,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,Z7148,(R u65 Z68 65)⟩,⟨(R u20 Z980 20),(R Z4828 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u36 Z1835 36),Z5454,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z4056,Z7320,(R u71 Z327 71)⟩,⟨Z1177,Z4961,Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z5601,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),Z6652,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z514,Z4388,Z7598,Z514⟩,⟨Z1393,Z5230,Z1393,Z1393⟩,⟨Z2204,(R Z5766 u109 109),Z2204,Z2204⟩,⟨(R u62 Z3192 62),Z6804,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4703,Z7798,(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1602 u127 127),Z5338,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2396 u109 109),Z6012,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3859,Z7183,(R u36 (R u20 Z160 20) 36)⟩,⟨Z1046,(R (R Z4860 u76 76) u109 109),Z1046,Z1046⟩,⟨Z1897,Z5474,Z1897,Z1897⟩,⟨(R u20 Z2673 20),Z6420,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4228,Z7392,(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z4989,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,(R Z5625 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2940 57),Z6704,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4453 u117 117),Z7618,(R u28 Z560 28)⟩,⟨(R u28 Z1410 28),Z5263,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,⟨Z3324,Z6823,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z808 80),(R Z4744 u76 76),Z7828,(R u80 Z808 80)⟩,⟨(R u65 Z1694 65),Z5370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3651,Z6906,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7012,(R u65 Z21 65)⟩,⟨(R u114 Z897 114),(R Z4786 u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z6160,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z265,Z3914,Z7229,Z265⟩,⟨Z1105,(R (R Z4899 u76 76) u117 117),Z1105,Z1105⟩,⟨Z1955,Z5518,Z1955,Z1955⟩,⟨(R Z2743 u61 61),Z6500,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4298 u117 117),Z7519,(R u65 Z428 65)⟩,⟨Z1282,Z5049,Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z5715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨Z657,Z4602,Z7682,Z657⟩,⟨(R Z1497 u94 94),(R Z5294 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u36 Z2257 36),Z5866,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3424,Z6855,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7089,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4806 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1823 36),(R Z5427 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2613,Z6244,Z2613,Z2613⟩⟩,⟨⟨Z297,(R (R Z4018 u76 76) u109 109),Z7273,Z297⟩,⟨(R u7 Z1148 7),Z4939,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z5564 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z6596,Z2857,Z2857⟩⟩,⟨⟨Z483,Z4344,Z7573,Z483⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2177,(R Z5747 u117 117),Z2177,Z2177⟩,⟨(R Z3069 u127 127),Z6773,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z696,(R Z4660 u117 117),Z7732,Z696⟩,⟨(R u63 Z1560 63),Z5322,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3503,Z6872,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z7156,Z87⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4833 u76 76),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u36 Z1842 36),Z5459,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2655,Z6360,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z4082,Z7330,(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z4969,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2023 71),Z5606,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2910,Z6668,Z2910,Z2910⟩⟩,⟨⟨Z519,Z4404,Z7602,Z519⟩,⟨(R u28 Z1398 28),Z5236,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2213,Z5772,Z2213,Z2213⟩,⟨(R u63 Z3228 63),Z6809,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4716 u117 117),Z7807,(R u71 Z749 71)⟩,⟨Z1606,(R Z5344 u109 109),Z1606,Z1606⟩,⟨(R u63 Z2407 63),Z6024,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3593,Z6890,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3863,Z7204,(R (R Z190 u84 84) u100 100)⟩,⟨Z1054,(R Z4866 u76 76),Z1054,Z1054⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5483 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u36 Z2683 36),Z6432,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4244,Z7492,(R u71 Z367 71)⟩,⟨(R Z1234 u84 84),(R Z5017 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2072,(R Z5630 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z7622,Z599⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5269 u109 109),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2241,(R (R Z5819 u109 109) u117 117),Z2241,Z2241⟩,⟨Z3335,Z6828,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z817 1),(R Z4749 u76 76),Z7838,(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5375,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6080,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7036,(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R (R Z4791 u76 76) u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1803,(R Z5408 u117 117),Z1803,Z1803⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6184,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z270,(R Z3986 u76 76),Z7246,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),Z4923,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1963,Z5537,Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6516,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z440,Z4308,Z7547,Z440⟩,⟨(R u28 Z1302 28),Z5193,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2157 u46 46),(R Z5725 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6750,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4614,Z7703,(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1507 62),Z5304,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u36 Z2262 36),Z5890,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3430,Z6859,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7123,(R u1 Z41 1)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4811 u76 76),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u36 Z1827 36),Z5433,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2629,Z6260,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),(R Z4031 u76 76),Z7279,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z4945,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5570,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u117 117),Z6616,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4354 u117 117),Z7580,(R Z487 u76 76)⟩,⟨Z1384,(R Z5214 u109 109),Z1384,Z1384⟩,⟨(R Z2186 u122 122),Z5754,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3105,Z6794,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z719 7),Z4667,Z7777,(R u7 Z719 7)⟩,⟨Z1574,Z5327,Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),Z5980,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z6876,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,Z7163,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4849 u76 76),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1874,Z5464,Z1874,Z1874⟩,⟨Z2661,Z6380,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z4116,Z7349,(R u7 Z335 7)⟩,⟨Z1206,Z4974,Z1206,Z1206⟩,⟨(R u36 Z2041 36),Z5612,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6680,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),Z4412,Z7606,(R Z541 u76 76)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5240,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2220,(R Z5783 u117 117),Z2220,Z2220⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6813,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4735 u76 76),Z7813,(R u80 Z794 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5349,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2432,Z6040,Z2432,Z2432⟩,⟨Z3608,Z6895,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,Z7215,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z4872 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,Z5489,Z1925,Z1925⟩,⟨(R u114 Z2694 114),Z6445,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z387,Z4256,Z7497,Z387⟩,⟨(R u57 Z1248 57),(R Z5025 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u100 100),Z5636,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R Z4540 u117 117),Z7626,Z620⟩,⟨Z1455,Z5274,Z1455,Z1455⟩,⟨Z2245,(R Z5829 u109 109),Z2245,Z2245⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R Z4771 u76 76),Z7845,(R u65 Z840 65)⟩,⟨Z1712,Z5380,Z1712,Z1712⟩,⟨Z2481,Z6093,Z2481,Z2481⟩,⟨Z3671,Z6955,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z6973,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4777 u76 76),Z7850,(R u65 Z851 65)⟩,⟨(R u114 Z1744 114),Z5387,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2491,Z6120,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,Z7221,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1078,(R (R Z4881 u76 76) u109 109),Z1078,Z1078⟩,⟨(R Z1945 u46 46),(R Z5503 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2722,Z6468,Z2722,Z2722⟩⟩,⟨⟨(R u1 Z405 1),Z4274,Z7508,(R u1 Z405 1)⟩,⟨(R u121 Z1270 121),(R Z5034 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z5648 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6734,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4571,Z7639,Z628⟩,⟨(R Z1469 u61 61),Z5283,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u36 Z2250 36),(R Z5843 u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,Z6838,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,Z7048,(R u65 Z30 65)⟩,⟨(R u20 Z926 20),(R Z4797 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1815 u100 100),Z5415,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u114 Z2596 114),Z6212,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z290,(R Z3996 u76 76),Z7263,Z290⟩,⟨(R u7 Z1135 7),Z4930,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),Z5548,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨Z459,Z4328,Z7561,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),Z5199,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6758,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4636 u109 109) u117 117),Z7714,(R u80 Z680 80)⟩,⟨(R u62 Z1516 62),Z5313,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2289 u100 100),Z5922,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3447,Z6865,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7145,(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R (R Z4822 u76 76) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u36 Z1832 36),(R Z5439 u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2638,Z6280,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z324 71),(R Z4040 u76 76),Z7289,(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z4952,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5584,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2882,Z6640,Z2882,Z2882⟩⟩,⟨⟨(R Z492 u76 76),Z4364,Z7585,(R Z492 u76 76)⟩,⟨(R Z1390 u92 92),Z5224,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2194,(R Z5763 u109 109),Z2194,Z2194⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6801,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4699,Z7787,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1585,Z5335,Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3530,Z6881,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z7171,Z141⟩,⟨Z1038,(R Z4856 u76 76),Z1038,Z1038⟩,⟨Z1893,Z5470,Z1893,Z1893⟩,⟨Z2666,Z6404,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z344 7),Z4216,Z7380,(R u7 Z344 7)⟩,⟨Z1223,(R Z4983 u109 109),Z1223,Z1223⟩,⟨(R u36 Z2048 36),(R Z5621 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2935 57),Z6692,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4450,Z7613,(R u28 Z554 28)⟩,⟨(R u28 Z1407 28),Z5258,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2230,(R Z5793 u109 109),Z2230,Z2230⟩,⟨Z3320,Z6818,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4741 u76 76),Z7824,(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1678 1),Z5366,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6057,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3620,Z6901,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z6990,(R u1 Z18 1)⟩,⟨Z859,(R Z4782 u76 76),Z859,Z859⟩,⟨(R u114 Z1757 114),(R (R Z5393 u109 109) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2501 u128 128),Z6144,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z259,Z3883,Z7225,Z259⟩,⟨Z1098,(R (R Z4894 u76 76) u117 117),Z1098,Z1098⟩,⟨Z1951,Z5514,Z1951,Z1951⟩,⟨Z2738,Z6484,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z422 65),Z4294,Z7516,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6741,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4592 u109 109),Z7668,(R Z650 u109 109)⟩,⟨Z1484,(R Z5289 u109 109),Z1484,Z1484⟩,⟨Z2254,(R Z5848 u117 117),Z2254,Z2254⟩,⟨Z3412,Z6851,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7067,(R u65 Z34 65)⟩,⟨Z961,(R Z4803 u76 76),Z961,Z961⟩,⟨(R u36 Z1820 36),(R Z5423 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6224,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z294,(R Z4010 u76 76),Z7267,Z294⟩,⟨(R u7 Z1143 7),Z4935,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5561 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),Z6584,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z472,(R Z4338 u109 109),Z7569,Z472⟩,⟨(R u28 Z1346 28),(R Z5204 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2171,(R Z5743 u117 117),Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z6763,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4654,Z7727,(R u80 Z689 80)⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u100 100),Z5950,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3458,Z6869,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,Z7151,(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4829 u76 76),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u36 Z1836 36),Z5455,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2646,Z6352,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z4058,Z7326,(R u71 Z328 71)⟩,⟨Z1182,(R Z4962 u117 117),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5603,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2900 u64 64),Z6656,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z515,(R Z4392 u109 109),Z7599,Z515⟩,⟨(R u28 Z1395 28),(R Z5231 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2207,Z5769,Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6805,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4704,Z7799,(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),Z5341,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3860,Z7185,(R u36 (R u20 Z161 20) 36)⟩,⟨Z1047,(R Z4861 u76 76),Z1047,Z1047⟩,⟨Z1898,Z5476,Z1898,Z1898⟩,⟨(R u36 Z2674 36),Z6424,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z364 71),Z4235,Z7394,(R u71 Z364 71)⟩,⟨(R Z1230 u84 84),Z5010,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2059,(R Z5627 u109 109),Z2059,Z2059⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z561,Z4462,Z7619,Z561⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5264 u117 117),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨Z3325,Z6824,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4746 u76 76),Z7829,(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6072,Z2459,Z2459⟩,⟨Z3653,Z6909,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7024,(R u65 Z22 65)⟩,⟨(R u114 Z899 114),(R Z4788 u76 76),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1773 36),(R Z5399 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2525 57),Z6168,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z267,Z3966,Z7232,Z267⟩,⟨Z1108,(R Z4901 u76 76),Z1108,Z1108⟩,⟨Z1957,Z5519,Z1957,Z1957⟩,⟨(R Z2744 u61 61),Z6504,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4300 u117 117),Z7520,(R u65 Z430 65)⟩,⟨Z1288,(R Z5051 u117 117),Z1288,Z1288⟩,⟨(R Z2131 u109 109),(R Z5717 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6745,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z658,Z4603,Z7683,Z658⟩,⟨(R Z1498 u94 94),Z5295,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2258,(R Z5869 u117 117),Z2258,Z2258⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7091,(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z4808 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u36 Z1824 36),Z5428,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2619,Z6245,Z2619,Z2619⟩⟩,⟨⟨Z298,(R Z4022 u76 76),Z7274,Z298⟩,⟨(R u7 Z1149 7),Z4941,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5567,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z6600,Z2858,Z2858⟩⟩,⟨⟨Z484,Z4350,Z7576,Z484⟩,⟨Z1378,Z5209,Z1378,Z1378⟩,⟨Z2180,(R Z5748 u117 117),Z2180,Z2180⟩,⟨Z3071,Z6774,Z3071,Z3071⟩⟩,⟨⟨(R Z703 u94 94),Z4662,Z7769,(R Z703 u94 94)⟩,⟨(R u63 Z1566 63),(R Z5323 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2313,Z5968,Z2313,Z2313⟩,⟨Z3505,Z6873,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,Z7157,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4834 u76 76) u117 117),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u36 Z1843 36),(R Z5460 u117 117),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2658,Z6368,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),Z4103,Z7334,(R u71 Z332 71)⟩,⟨(R u20 Z1195 20),Z4970,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2024,Z5608,Z2024,Z2024⟩,⟨Z2911,Z6672,Z2911,Z2911⟩⟩,⟨⟨Z535,(R Z4405 u117 117),Z7603,Z535⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5237,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2214,(R Z5779 u117 117),Z2214,Z2214⟩,⟨(R u63 Z3229 63),Z6810,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4722,Z7808,(R u71 Z751 71)⟩,⟨(R u28 Z1611 28),Z5345,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2413 63),Z6028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3594,Z6892,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3866,Z7206,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1060,(R (R Z4868 u76 76) u109 109),Z1060,Z1060⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5484 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6436,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4246,Z7494,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1235,Z5018,Z1235,Z1235⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨(R (R u57 Z2948 57) u61 61),Z6719,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z606,Z4528,Z7623,Z606⟩,⟨Z1447,Z5270,Z1447,Z1447⟩,⟨Z2242,(R Z5820 u109 109),Z2242,Z2242⟩,⟨Z3337,Z6830,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),(R Z4768 u76 76),Z7839,(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5377,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6084,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3666,Z6923,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7037,(R u65 Z26 65)⟩,⟨(R u114 Z910 114),(R Z4792 u76 76),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1805,Z5409,Z1805,Z1805⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z271,(R Z3988 u76 76),Z7258,Z271⟩,⟨(R (R Z1127 u94 94) u118 118),Z4924,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1965,(R Z5538 u117 117),Z1965,Z1965⟩,⟨(R u62 Z2781 62),Z6520,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z450,Z4313,Z7548,Z450⟩,⟨Z1313,Z5194,Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R Z5727 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6751,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4624 u109 109),Z7705,(R (R Z676 u16 16) u46 46)⟩,⟨(R u62 Z1509 62),Z5305,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2269,Z5898,Z2269,Z2269⟩,⟨Z3441,Z6860,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7124,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z4813 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u36 Z1828 36),Z5434,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2632,Z6264,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4034 u76 76) u117 117),Z7283,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4947,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z5577 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6620,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4356 u117 117),Z7581,(R Z488 u76 76)⟩,⟨Z1386,Z5215,Z1386,Z1386⟩,⟨(R Z2187 u122 122),(R Z5757 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6795,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4668,Z7778,(R u7 Z720 7)⟩,⟨Z1580,Z5329,Z1580,Z1580⟩,⟨(R (R Z2320 u46 46) u61 61),Z5984,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z6877,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,Z7166,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z989 20),(R Z4850 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1876,(R Z5465 u109 109),Z1876,Z1876⟩,⟨Z2662,Z6384,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z4196,Z7352,(R u7 Z337 7)⟩,⟨Z1210,(R Z4975 u117 117),Z1210,Z1210⟩,⟨(R u36 Z2042 36),(R Z5613 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6681,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),Z4414,Z7607,(R Z543 u76 76)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5242,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2222,(R Z5784 u117 117),Z2222,Z2222⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6814,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4736 u76 76),Z7816,(R u80 Z798 80)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2434,Z6045,Z2434,Z2434⟩,⟨Z3610,Z6896,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,Z7216,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u117 117),(R Z4873 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1927,(R Z5490 u117 117),Z1927,Z1927⟩,⟨Z2697,Z6448,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z4260,Z7498,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z5027,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2080,(R Z5643 u117 117),Z2080,Z2080⟩,⟨(R u121 Z2957 121),Z6725,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,Z4546,Z7627,Z621⟩,⟨Z1458,Z5275,Z1458,Z1458⟩,⟨Z2246,(R Z5830 u109 109),Z2246,Z2246⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R Z4773 u76 76),Z7846,(R u65 Z843 65)⟩,⟨(R u36 Z1714 36),(R Z5382 u109 109),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u80 Z2484 80),Z6100,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3672,Z6957,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,Z6976,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4779 u76 76),Z7851,(R u65 Z853 65)⟩,⟨(R u114 Z1746 114),Z5388,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u80 Z2493 80),Z6124,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,Z7222,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z4885 u76 76) u117 117),Z1079,Z1079⟩,⟨(R Z1948 u46 46),(R Z5504 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2729,Z6472,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z415 65),Z4278,Z7511,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5037,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6735,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,Z4582,Z7654,Z631⟩,⟨(R Z1470 u61 61),(R Z5285 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u36 Z2251 36),Z5844,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3386,Z6848,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3755,Z7049,(R u65 Z31 65)⟩,⟨Z943,(R Z4799 u76 76),Z943,Z943⟩,⟨(R Z1816 u100 100),Z5418,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u114 Z2602 114),Z6213,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z291,(R Z3998 u76 76),Z7264,Z291⟩,⟨(R u7 Z1137 7),Z4932,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z5549,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2826,Z6572,Z2826,Z2826⟩⟩,⟨⟨Z461,Z4332,Z7562,Z461⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5200 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2166,(R Z5734 u117 117),Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z6759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4640 u109 109),Z7723,(R u80 Z682 80)⟩,⟨(R u62 Z1518 62),Z5314,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5926,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3452,Z6866,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7146,(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4824 u76 76),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u36 Z1833 36),Z5440,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2643,Z6284,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z325 71),(R Z4042 u76 76),Z7314,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z4953,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5598,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6644,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4380,Z7586,Z493⟩,⟨(R Z1391 u92 92),(R Z5227 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2196,(R (R Z5764 u109 109) u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6802,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4700,Z7791,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1600,(R Z5336 u117 117),Z1600,Z1600⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,Z6883,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,Z7176,(R u20 Z158 20)⟩,⟨Z1041,(R Z4857 u76 76),Z1041,Z1041⟩,⟨Z1894,Z5471,Z1894,Z1894⟩,⟨Z2671,Z6408,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4220,Z7382,(R u71 Z361 71)⟩,⟨Z1224,Z4984,Z1224,Z1224⟩,⟨(R u36 Z2049 36),Z5622,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2936 57),Z6696,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z555,Z4451,Z7615,Z555⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5260 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2233,(R Z5794 u109 109),Z2233,Z2233⟩,⟨Z3322,Z6820,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4742 u76 76),Z7825,(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1689 65),Z5368,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6060,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3644,Z6903,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z6991,(R u65 Z19 65)⟩,⟨Z864,(R Z4784 u76 76),Z864,Z864⟩,⟨(R u114 Z1758 114),(R Z5394 u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2507,Z6148,Z2507,Z2507⟩⟩,⟨⟨Z261,Z3884,Z7226,Z261⟩,⟨Z1102,(R Z4896 u76 76),Z1102,Z1102⟩,⟨Z1952,Z5516,Z1952,Z1952⟩,⟨(R Z2740 u61 61),Z6488,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4295,Z7517,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5047 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z5713 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6742,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z651 u109 109),Z4594,Z7672,(R Z651 u109 109)⟩,⟨(R Z1495 u94 94),(R Z5290 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2255,Z5850,Z2255,Z2255⟩,⟨Z3413,Z6852,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7084,Z35⟩,⟨(R Z964 u84 84),(R Z4804 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1821 36),Z5424,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6232,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨Z295,(R Z4014 u76 76),Z7268,Z295⟩,⟨(R u7 Z1145 7),Z4937,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),Z6588,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z473,(R Z4340 u109 109),Z7571,Z473⟩,⟨(R u28 Z1347 28),Z5205,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2173,Z5744,Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z6770,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4655,Z7728,(R u80 Z691 80)⟩,⟨Z1554,(R Z5319 u109 109),Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u100 100),Z5956,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3500,Z6870,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7153,(R u65 Z70 65)⟩,⟨(R u20 Z982 20),(R (R Z4830 u76 76) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u36 Z1837 36),(R Z5456 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2647,Z6356,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z4064,Z7327,(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),Z4963,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2021 71),(R Z5604 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2902 u64 64),Z6660,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z517,Z4396,Z7600,Z517⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5232,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2210,(R Z5770 u117 117),Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z6806,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4712 u117 117),Z7801,(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),Z5342,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3570,Z6888,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7202,(R (R Z188 u76 76) u84 84)⟩,⟨Z1049,(R (R Z4864 u76 76) u117 117),Z1049,Z1049⟩,⟨(R Z1919 u109 109),Z5478,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u20 Z2675 20),Z6428,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4236,Z7489,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1231 u84 84),(R Z5013 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2064,(R (R Z5628 u109 109) u117 117),Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z6712,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4464,Z7620,(R u28 Z562 28)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5265,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2239,(R Z5807 u117 117),Z2239,Z2239⟩,⟨Z3326,Z6825,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4747 u76 76) u117 117),Z7830,(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1698 65),Z5373,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6073,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3654,Z6911,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7026,(R u65 Z23 65)⟩,⟨Z907,(R Z4789 u76 76),Z907,Z907⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6172,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z268,(R Z3974 u76 76),Z7233,Z268⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨Z1959,(R Z5534 u109 109),Z1959,Z1959⟩,⟨(R Z2745 u61 61),Z6508,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4304,Z7533,(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),(R Z5052 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6746,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z669,(R Z4608 u117 117),Z7700,Z669⟩,⟨Z1499,Z5296,Z1499,Z1499⟩,⟨(R u36 Z2259 36),Z5874,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3427,Z6857,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7101,(R u1 Z39 1)⟩,⟨Z969,(R (R Z4809 u76 76) u117 117),Z969,Z969⟩,⟨(R u36 Z1825 36),Z5429,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2620,Z6248,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),(R Z4024 u76 76),Z7275,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z4942,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5568 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6604,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4351,Z7577,Z485⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨(R Z2183 u122 122),Z5750,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u28 Z3091 28),Z6776,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z705,Z4665,Z7771,Z705⟩,⟨(R u63 Z1568 63),Z5324,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5976,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z6874,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,Z7158,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R Z4835 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u36 Z1844 36),Z5461,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2659,Z6372,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z333 71),(R Z4108 u117 117),Z7337,(R u71 Z333 71)⟩,⟨Z1197,(R Z4971 u109 109),Z1197,Z1197⟩,⟨Z2030,(R Z5609 u109 109),Z2030,Z2030⟩,⟨Z2914,Z6676,Z2914,Z2914⟩⟩,⟨⟨Z538,(R Z4406 u117 117),Z7604,Z538⟩,⟨(R u28 Z1400 28),Z5238,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2217,Z5780,Z2217,Z2217⟩,⟨(R u63 Z3230 63),Z6811,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u80 Z787 80),Z4724,Z7810,(R u80 Z787 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5347,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u63 Z2415 63),Z6032,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3595,Z6893,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3868,Z7209,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1070,(R Z4869 u76 76),Z1070,Z1070⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5485 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6440,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4248,Z7495,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1239 57),Z5019,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u100 100),(R Z5634 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2954 121),Z6720,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z609,Z4535,Z7624,Z609⟩,⟨Z1449,Z5272,Z1449,Z1449⟩,⟨Z2243,(R Z5821 u109 109),Z2243,Z2243⟩,⟨Z3341,Z6831,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z828 1),(R Z4769 u76 76),Z7843,(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R Z5378 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6088,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3668,Z6926,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7040,(R u65 Z27 65)⟩,⟨(R Z911 u84 84),(R Z4794 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1808,Z5410,Z1808,Z1808⟩,⟨(R u121 Z2548 121),Z6192,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,(R Z3990 u76 76),Z7259,Z287⟩,⟨(R (R Z1128 u94 94) u118 118),Z4926,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R u62 Z2786 62),Z6524,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z452,Z4316,Z7552,Z452⟩,⟨Z1322,Z5195,Z1322,Z1322⟩,⟨Z2160,(R (R Z5728 u109 109) u117 117),Z2160,Z2160⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6753,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4630 u109 109),Z7707,(R Z677 u46 46)⟩,⟨(R u62 Z1510 62),(R Z5307 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2271,Z5906,Z2271,Z2271⟩,⟨Z3443,Z6861,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z7127,(R u65 Z62 65)⟩,⟨(R u20 Z974 20),(R Z4816 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u36 Z1829 36),(R Z5435 u109 109),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2634,Z6268,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4035 u76 76) u117 117),Z7284,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z4948 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5578,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2876 u127 127),Z6628,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4358,Z7582,(R Z489 u76 76)⟩,⟨Z1387,(R Z5218 u117 117),Z1387,Z1387⟩,⟨(R Z2188 u122 122),Z5758,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6798,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4695 u117 117),Z7779,(R u7 Z722 7)⟩,⟨Z1581,Z5330,Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z5985,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6878,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7167,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4852 u76 76),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1879,Z5466,Z1879,Z1879⟩,⟨Z2663,Z6392,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z4197,Z7372,(R u7 Z338 7)⟩,⟨Z1212,Z4976,Z1212,Z1212⟩,⟨(R u36 Z2043 36),Z5614,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6684,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),Z4416,Z7608,(R Z544 u76 76)⟩,⟨(R u28 Z1404 28),(R Z5243 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2224,Z5786,Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6815,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z799 80),(R Z4737 u76 76),Z7817,(R u80 Z799 80)⟩,⟨(R u1 Z1666 1),Z5363,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6048,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,Z7218,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u117 117),(R Z4874 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,Z5492,Z1928,Z1928⟩,⟨(R u114 Z2703 114),Z6452,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u1 Z392 1),Z4262,Z7499,(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z5029 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2081 u100 100),Z5644,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2958 121),Z6726,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z623,Z4548,Z7628,Z623⟩,⟨Z1459,(R Z5277 u109 109),Z1459,Z1459⟩,⟨(R u36 Z2247 36),(R (R Z5832 u109 109) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3378,Z6835,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4774 u76 76),Z7847,(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),Z5383,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2485,Z6104,Z2485,Z2485⟩,⟨Z3675,Z6963,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z6978,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4780 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1755 114),(R Z5390 u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u80 Z2495 80),Z6128,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7223,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z4886 u76 76),Z1082,Z1082⟩,⟨(R Z1949 u46 46),Z5512,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2731,Z6476,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z418 65),Z4280,Z7514,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5038 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z5709 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6737,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z647 u109 109),Z4584,Z7659,(R Z647 u109 109)⟩,⟨(R Z1471 u61 61),(R Z5287 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2252,Z5845,Z2252,Z2252⟩,⟨Z3388,Z6849,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7052,(R u65 Z32 65)⟩,⟨Z954,(R Z4800 u76 76),Z954,Z954⟩,⟨Z1817,Z5420,Z1817,Z1817⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6216,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨Z292,(R Z4000 u76 76),Z7265,Z292⟩,⟨(R u7 Z1139 7),(R Z4933 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),(R Z5551 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u63 Z2827 63),Z6576,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z462,Z4334,Z7563,Z462⟩,⟨Z1341,Z5201,Z1341,Z1341⟩,⟨Z2167,Z5735,Z2167,Z2167⟩,⟨(R u121 Z3047 121),Z6760,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z683,(R Z4642 u109 109),Z7724,Z683⟩,⟨(R u62 Z1519 62),Z5316,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2291 u76 76),Z5934,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,Z7147,(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4827 u76 76),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u36 Z1834 36),Z5441,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2644,Z6288,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),(R Z4044 u76 76),Z7316,(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z4956,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5600 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,Z6648,Z2897,Z2897⟩⟩,⟨⟨Z503,Z4384,Z7587,Z503⟩,⟨(R Z1392 u92 92),Z5228,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2198,(R Z5765 u109 109),Z2198,Z2198⟩,⟨(R u62 Z3190 62),Z6803,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4702,Z7792,(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1601 u127 127),Z5337,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3534,Z6884,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,Z7182,(R u36 Z159 36)⟩,⟨Z1044,(R Z4859 u76 76),Z1044,Z1044⟩,⟨Z1895,(R Z5473 u109 109),Z1895,Z1895⟩,⟨(R u36 Z2672 36),Z6416,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4224 u109 109),Z7384,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1228,(R Z4987 u117 117),Z1228,Z1228⟩,⟨Z2054,Z5623,Z2054,Z2054⟩,⟨(R u57 Z2939 57),Z6700,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4452,Z7616,(R u28 Z556 28)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5261,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2236,(R Z5798 u117 117),Z2236,Z2236⟩,⟨Z3323,Z6822,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4743 u76 76) u109 109),Z7827,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5369 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6065,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3645,Z6905,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7003,(R u65 Z20 65)⟩,⟨(R u20 Z875 20),(R Z4785 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1760 u100 100),(R Z5395 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z264,Z3885,Z7227,Z264⟩,⟨Z1103,(R (R Z4898 u76 76) u117 117),Z1103,Z1103⟩,⟨Z1954,(R Z5517 u117 117),Z1954,Z1954⟩,⟨(R Z2741 u61 61),Z6492,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4296,Z7518,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5048,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z5714,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6743,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z652,Z4596,Z7681,Z652⟩,⟨(R Z1496 u94 94),Z5293,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u36 Z2256 36),(R Z5864 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3415,Z6854,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7088,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z4805 u76 76) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1822 36),Z5426,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6240,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z296,(R Z4016 u76 76),Z7269,Z296⟩,⟨(R u7 Z1146 7),Z4938,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z5563 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2842 63),Z6592,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z476,Z4342,Z7572,Z476⟩,⟨(R u28 Z1349 28),Z5206,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨(R u121 Z3060 121),Z6772,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 Z693 80),Z4656,Z7731,(R u80 Z693 80)⟩,⟨(R u63 Z1557 63),Z5320,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2306,Z5960,Z2306,Z2306⟩,⟨Z3501,Z6871,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,Z7154,(R u65 Z71 65)⟩,⟨(R u20 Z983 20),(R Z4831 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u36 Z1838 36),Z5457,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2649,Z6357,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z4068,Z7329,(R u71 Z330 71)⟩,⟨(R u20 Z1189 20),Z4966,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u71 Z2022 71),Z5605,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2904 u64 64),Z6664,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z518,Z4403,Z7601,Z518⟩,⟨(R u28 Z1397 28),Z5233,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2212,Z5771,Z2212,Z2212⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6807,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4714 u117 117),Z7804,(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z5343,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2404 63),Z6021,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,Z6889,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,Z7203,(R (R Z189 u76 76) u100 100)⟩,⟨Z1051,(R Z4865 u76 76),Z1051,Z1051⟩,⟨(R Z1920 u117 117),(R Z5481 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u36 (R u20 Z2676 20) 36),Z6429,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4240 u117 117),Z7490,(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),Z5014,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2070,(R Z5629 u109 109),Z2070,Z2070⟩,⟨(R u57 Z2946 57),Z6713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4516,Z7621,(R u28 Z566 28)⟩,⟨(R u28 Z1413 28),Z5266,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2240,(R Z5811 u117 117),Z2240,Z2240⟩,⟨Z3333,Z6827,Z3333,Z3333⟩⟩,⟨⟨Z811,(R Z4748 u76 76),Z7831,Z811⟩,⟨(R u65 Z1700 65),(R Z5374 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2476 u16 16) u46 46),Z6076,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3656,Z6912,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7033,(R u65 Z24 65)⟩,⟨(R u114 Z908 114),(R Z4790 u76 76),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1802,Z5401,Z1802,Z1802⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6180,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z269,(R Z3984 u76 76),Z7244,Z269⟩,⟨(R (R Z1124 u94 94) u118 118),Z4922,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1961,Z5535,Z1961,Z1961⟩,⟨(R u62 Z2774 62),Z6512,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z436,Z4306,Z7535,Z436⟩,⟨(R u28 Z1300 28),Z5054,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z6747,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4610,Z7701,(R (R Z674 u16 16) u46 46)⟩,⟨(R u62 Z1504 62),(R Z5303 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u36 Z2260 36),Z5878,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3428,Z6858,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7106,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),(R Z4810 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u36 Z1826 36),Z5432,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2623,Z6252,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),(R Z4030 u76 76),Z7278,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z4944 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5569,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6612,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z486,Z4352,Z7579,Z486⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨(R Z2185 u122 122),(R Z5753 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3092 u64 64),Z6793,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4666,Z7772,(R u7 Z716 7)⟩,⟨(R u63 Z1569 63),Z5325,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5977,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z6875,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7159,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4836 u76 76),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨Z2660,Z6376,Z2660,Z2660⟩⟩,⟨⟨Z334,Z4114,Z7340,Z334⟩,⟨(R u20 Z1200 20),Z4972,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u36 Z2031 36),Z5610,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2923,Z6677,Z2923,Z2923⟩⟩,⟨⟨(R Z540 u76 76),(R Z4408 u117 117),Z7605,(R Z540 u76 76)⟩,⟨(R u28 Z1401 28),(R Z5239 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2219,Z5781,Z2219,Z2219⟩,⟨(R u63 Z3231 63),Z6812,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4734 u76 76),Z7811,(R u80 Z788 80)⟩,⟨(R u80 Z1640 80),(R Z5348 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2423,Z6036,Z2423,Z2423⟩,⟨Z3596,Z6894,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z7213,Z194⟩,⟨(R Z1072 u117 117),(R Z4871 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5486 u109 109),Z1924,Z1924⟩,⟨(R u114 Z2693 114),Z6444,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z370 71),Z4254,Z7496,(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5021 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u100 100),Z5635,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),Z6722,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,Z4536,Z7625,Z615⟩,⟨Z1450,(R Z5273 u117 117),Z1450,Z1450⟩,⟨(R u36 Z2244 36),(R (R Z5828 u109 109) u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z830 1),(R Z4770 u76 76),Z7844,(R u1 Z830 1)⟩,⟨Z1706,Z5379,Z1706,Z1706⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6092,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3670,Z6953,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z7046,(R u65 Z28 65)⟩,⟨Z917,(R (R Z4795 u76 76) u117 117),Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5412 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 Z2589 114),Z6200,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z288,(R Z3992 u76 76),Z7261,Z288⟩,⟨Z1129,Z4927,Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z5544,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 Z2787 62),Z6528,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z453,Z4318,Z7553,Z453⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5197,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2161 u46 46),(R Z5729 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3032 57),Z6755,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4631 u109 109),Z7708,(R (R Z678 u16 16) u46 46)⟩,⟨(R u62 Z1513 62),(R Z5308 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2274,Z5910,Z2274,Z2274⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,Z7139,(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z4818 u76 76) u109 109),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u36 Z1830 36),Z5436,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2635,Z6272,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4036 u76 76) u117 117),Z7287,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4949,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z5581 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6632,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4360,Z7583,(R Z490 u76 76)⟩,⟨(R Z1388 u92 92),Z5219,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6799,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4696 u117 117),Z7782,(R u7 Z723 7)⟩,⟨Z1582,(R Z5332 u109 109),Z1582,Z1582⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,Z6879,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z7168,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4854 u76 76),Z1023,Z1023⟩,⟨Z1885,Z5468,Z1885,Z1885⟩,⟨Z2664,Z6397,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),Z4200,Z7374,(R u7 Z340 7)⟩,⟨Z1217,Z4977,Z1217,Z1217⟩,⟨Z2044,Z5615,Z2044,Z2044⟩,⟨(R Z2929 u128 128),Z6685,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z548,Z4434,Z7609,Z548⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5244,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2225,(R Z5791 u109 109),Z2225,Z2225⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6816,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4738 u76 76),Z7822,(R u80 Z800 80)⟩,⟨(R u1 Z1672 1),Z5364,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u109 109),Z6052,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,Z6899,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,Z7219,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4876 u76 76) u109 109),Z1076,Z1076⟩,⟨Z1931,(R Z5499 u117 117),Z1931,Z1931⟩,⟨(R (R Z2717 u84 84) u100 100),Z6460,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z398 1),Z4264,Z7500,(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u100 100),Z5645,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2959 121),Z6729,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z624,Z4556,Z7630,Z624⟩,⟨Z1461,Z5278,Z1461,Z1461⟩,⟨Z2248,(R (R Z5833 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3382,Z6836,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),(R Z4775 u76 76),Z7848,(R u65 Z847 65)⟩,⟨(R u36 Z1727 36),Z5385,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u80 Z2487 80),Z6108,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3677,Z6965,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41305 ok41305)
