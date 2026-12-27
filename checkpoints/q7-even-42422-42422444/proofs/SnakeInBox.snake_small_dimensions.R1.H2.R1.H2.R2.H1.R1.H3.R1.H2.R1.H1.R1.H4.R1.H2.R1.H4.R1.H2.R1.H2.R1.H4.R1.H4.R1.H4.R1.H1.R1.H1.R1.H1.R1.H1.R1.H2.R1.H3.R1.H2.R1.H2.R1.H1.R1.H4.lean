import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s19145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302459464) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 1044926383752790048) (lf 819750800901554310) (lf 819750800901554310)) (lf 16040714439) (lf 3440993)) (node (node (lf 1155211) (lf 7969741112153366380552) (lf 1155211) (lf 1155211)) (node (lf 105564995944592) (lf 855785095410728998) (lf 105564995944592) (lf 105564995944592)) (lf 141302345375905) (lf 126452897726516)) (node (node (lf 1286293) (lf 828759097855049740) (lf 1286293) (lf 1286293)) (node (lf 105015911309471) (lf 972881985465417790) (lf 105015911309471) (lf 105015911309471)) (lf 16712130791) (lf 126454307012636)) (node (node (lf 4228128799) (lf 7305649325995941199894) (lf 4228128799) (lf 4228128799)) (lf 98530627489893313900199942) (lf 3277083) (lf 1117002666804314164))) (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 936853186835628064) (lf 837765199746654346) (lf 837765199746654346)) (lf 1605780) (lf 3473785)) (node (node (lf 81605370723245044590002182) (lf 114361558433800) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 8781532975879558823974) (lf 30239992635415) (lf 30239992635415)) (lf 125909249589412) (lf 1116998269764829248)) (node (node (lf 10805764233) (lf 8191327223218675843084) (lf 10805764233) (lf 10805764233)) (node (lf 141300197744825) (lf 118761215950936) (lf 141300197744825) (lf 141300197744825)) (lf 1153058410315055288) (lf 125356539822120)) (node (node (lf 1318945) (lf 882806692101259286) (lf 1318945) (lf 1318945)) (lf 1477229061188648968) (lf 3162411) (lf 8265006136212335362102))) (node (node (node (lf 2483200005) (lf 828743704423596040) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7305658340891777351716) (lf 1433647) (lf 1433647)) (lf 15101272265) (lf 100064618266635)) (node (node (lf 1187857) (lf 8191246156226359771144) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 855785095679164458) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076843046387410583718) (lf 15033491552)) (node (node (lf 972878685320429716) (lf 828753600833699860) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9445602263833815416992) (lf 1044946176975650878) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3227907) (lf 126459138850856)) (node (node (lf 2886000675) (lf 7453376400973216923670) (lf 2886000675) (lf 2886000675)) (lf 7969930299079227113608) (lf 3391803) (lf 136351656640566))) (node (node (node (lf 581639) (lf 6051252706886319079432) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1071957877390688292) (lf 12819226795) (lf 12819226795)) (lf 6510338079) (lf 13691314216)) (node (node (lf 14027202705) (lf 936830095748923404) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844155546) (lf 7305793455477668479024) (lf 855787295844155546) (lf 855787295844155546)) (lf 131407076245678) (lf 10469408796)) (node (node (lf 18143888236557) (lf 936857584076898324) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 972891882009591878) (lf 13758931139) (lf 13758931139)) (lf 3293453) (lf 112163609215048)) (node (node (lf 125905692565637) (lf 936838892781600794) (lf 125905692565637) (lf 125905692565637)) (lf 112713499443340) (lf 3227975) (lf 13691781184)))) (node (node (node (node (lf 286739) (lf 126457528238166) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 7010555469509138186272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709085556881) (lf 3424615)) (node (node (lf 9887580933094851559428) (lf 936842190108573704) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3557187603) (lf 114361558679590) (lf 3557187603) (lf 3557187603)) (lf 1153045214162190496) (lf 112162400952374)) (node (node (lf 10256632915856606773254) (lf 114361558466572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 891820490707484740) (lf 864796144299262110) (lf 864796144299262110)) (lf 2039929) (lf 105564659515432)) (node (node (lf 6375596059) (lf 6494001593950499291158) (lf 6375596059) (lf 6375596059)) (lf 127007486173379) (lf 3490077) (lf 15033172020))) (node (node (node (lf 1335443) (lf 5534653800828964536328) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 7969876233336327274528) (lf 103915460059301) (lf 103915460059301)) (lf 48934106488855) (lf 3219847)) (node (node (lf 1433745) (lf 1071957875511640072) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1044943976341749798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13208400242012121219142) (lf 1035937874518523976)) (node (node (lf 14564139159) (lf 6493929535256949604372) (lf 14564139159) (lf 14564139159)) (node (lf 106115557171377) (lf 999917876880851032) (lf 106115557171377) (lf 106115557171377)) (lf 2097340) (lf 125356808290344)) (node (node (lf 10625612834976808796176) (lf 999900282413105174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 119311039013063) (lf 3326251) (lf 900819986804178998))) (node (node (node (lf 11074084997) (lf 8191020976244990836744) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 936842191987621924) (lf 7449485359) (lf 7449485359)) (lf 1777865) (lf 136348502523915)) (node (node (lf 2214731785) (lf 999913475613114376) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 8781541985277836836906) (lf 16711622839) (lf 16711622839)) (lf 128108608659657) (lf 1867787)) (node (node (lf 1269787) (lf 7969741118750436147220) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8191327250706466537534) (lf 5033746499) (lf 5033746499)) (lf 3482023) (lf 109962706092084)) (node (node (lf 15235063971) (lf 1044943975268007958) (lf 15235063971) (lf 15235063971)) (lf 1486230763019452426) (lf 3309887) (lf 1026926280639512634))) (node (node (node (lf 1630343) (lf 7969714090555602108424) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1044943976207532068) (lf 16040583343) (lf 16040583343)) (lf 193520556818520) (lf 136348502523944)) (node (node (lf 1812127763) (lf 7305604284502109274124) (lf 1812127763) (lf 1812127763)) (node (lf 12685107357) (lf 7969885249331675054128) (lf 12685107357) (lf 12685107357)) (lf 2023651) (lf 100066027552796)) (node (node (lf 1279039888305635340) (lf 972891878654148628) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 1044953874094030918) (lf 125907840344261) (lf 125907840344261)) (lf 3244303) (lf 125359359361120)) (node (node (lf 125355399856260) (lf 855785094605422618) (lf 125355399856260) (lf 125355399856260)) (lf 6375989323) (lf 3408201) (lf 15302393920)))) (node (node (node (node (lf 1106053) (lf 15436709990) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1044931881311010848) (lf 26940786647049) (lf 26940786647049)) (lf 941365585509941392) (lf 3457393)) (node (node (lf 112711552966797) (lf 7305703361494888349704) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1071957877524906022) (lf 12282388627) (lf 12282388627)) (lf 15369789603) (lf 102263641784378)) (node (node (lf 84023517546408279781031942) (lf 936856484028383244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 127556503666756) (lf 35738356162593) (lf 35738356162593)) (lf 141303956299961) (lf 13690634280)) (node (node (lf 12819112095) (lf 7969741119849947774998) (lf 12819112095) (lf 12819112095)) (lf 1035941177416278150) (lf 3244321) (lf 16643981364))) (node (node (node (lf 1089541) (lf 6493884492663606050824) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1044943975939096608) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3408255)) (node (node (lf 1695883) (lf 7969849198544423469064) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 999913477626380326) (lf 105015642841255) (lf 105015642841255)) (lf 128108608643239) (lf 15302492295)) (node (node (lf 12416360585) (lf 7969669061156398088212) (lf 12416360585) (lf 12416360585)) (node (lf 141300197695665) (lf 1071978769453793374) (lf 141300197695665) (lf 141300197695665)) (lf 210014640521278) (lf 15302492200)) (node (node (lf 12953329821) (lf 936853186164539414) (lf 12953329821) (lf 12953329821)) (lf 119311039013061) (lf 3375413) (lf 112162400550966))) (node (node (node (lf 13221601413) (lf 828744803935240200) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 7969786163542802956324) (lf 4228243495) (lf 4228243495)) (lf 16711950553) (lf 900805696441352220)) (node (node (lf 10805715085) (lf 1044953869933281288) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 114361558761520) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128108541542600) (lf 1117019160485757030)) (node (node (lf 10537361555) (lf 7453277320681902964756) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 936857587298123844) (lf 13624713411) (lf 13624713411)) (lf 3227913) (lf 125356540788790)) (node (node (lf 12013887651) (lf 127557308694550) (lf 12013887651) (lf 12013887651)) (lf 927853687049044106) (lf 3506497) (lf 123157785346106))) (node (node (node (lf 79791760605864921497911300) (lf 7453223270889304653832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362477585) (lf 1071971071530221604) (lf 4362477585) (lf 4362477585)) (lf 123710025179345) (lf 11543830614)) (node (node (lf 10403111059) (lf 7969714092754625363980) (lf 10403111059) (lf 10403111059)) (node (lf 864795044787617948) (lf 936859784979234864) (lf 864795044787617948) (lf 864795044787617948)) (lf 2023543) (lf 105563585773596)) (node (node (lf 103914654638221) (lf 1044953870738587668) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543813) (lf 1071975472529522776) (lf 15369543813) (lf 15369543813)) (lf 3227925) (lf 125356539822132)) (node (node (lf 30239724216359) (lf 1044943975536443418) (lf 30239724216359) (lf 30239724216359)) (lf 7449862223) (lf 3244363) (lf 1035940077903855688)))) (node (node (node (node (lf 1597573) (lf 126459138850902) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 114361558630432) (lf 102816082665643) (lf 102816082665643)) (lf 14564237461) (lf 3375481)) (node (node (lf 7527046286980775231620) (lf 1044931879700398088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347856932) (lf 1044939578295173158) (lf 169328347856932) (lf 169328347856932)) (lf 128108474179749) (lf 1116994971229945914)) (node (node (lf 10805764245) (lf 972891878117277708) (lf 10805764245) (lf 10805764245)) (node (lf 106115691421881) (lf 127556637884486) (lf 106115691421881) (lf 106115691421881)) (lf 141303956054201) (lf 864791188308672552)) (node (node (lf 14966579355) (lf 7969786155846221561878) (lf 14966579355) (lf 14966579355)) (lf 40136939708425) (lf 3162407) (lf 1026922981836144694))) (node (node (node (lf 4630585349) (lf 936825697433911304) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 1071971071261786144) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526963769417) (lf 85771235328007)) (node (node (lf 1433759) (lf 8191237149027105013768) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 1044953871946547238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 128108608413863) (lf 15301926998)) (node (node (lf 14564139169) (lf 6125057704176870785044) (lf 14564139169) (lf 14564139169)) (node (lf 9445602264933595545776) (lf 936857586895470654) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141303889002688) (lf 126450683002920)) (node (node (lf 8265006124671624773776) (lf 7305793441184017317910) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 128107668971721) (lf 3522869) (lf 1008906378532274230))) (node (node (node (lf 1105927) (lf 8191029983444245594120) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 114361558663204) (lf 11879702695) (lf 11879702695)) (lf 1818778) (lf 11543830568)) (node (node (lf 11879456905) (lf 6124985642184786214924) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559963) (lf 1071957878195994672) (lf 105016045559963) (lf 105016045559963)) (lf 909391) (lf 125354794876956)) (node (node (lf 12550627475) (lf 114361558532116) (lf 12550627475) (lf 12550627475)) (node (lf 1017924579749298371) (lf 127557309071428) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 3178765) (lf 1008911881190768704)) (node (node (lf 29139809902627) (lf 1044957169407737878) (lf 29139809902627) (lf 29139809902627)) (lf 114912724033677) (lf 3195205) (lf 8486403099391829803072))) (node (node (node (lf 106507) (lf 6494001586253917896712) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 7305703377987562766374) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025113761) (lf 100064618266676)) (node (node (lf 10182836931262867980292) (lf 828753600296828940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228341815) (lf 1044953872617635888) (lf 4228341815) (lf 4228341815)) (lf 974951) (lf 13691486236)) (node (node (lf 846764701413228684) (lf 7305631311597431685142) (lf 846764701413228684) (lf 846764701413228684)) (lf 56629748359235) (lf 3227927) (lf 900825483422728244)) (node (node (lf 88859811084653856798556166) (lf 828753601639006240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040730831) (lf 3277145) (lf 13422477384))))) (node (node (node (node (node (lf 286725) (lf 126457259802696) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 8781397864592202580000) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16040845519) (lf 3490145)) (node (node (lf 1269899) (lf 1044926382142177288) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 882806693175001126) (lf 1466419) (lf 1466419)) (lf 1153045214564909264) (lf 136348502523956)) (node (node (lf 1220741) (lf 7010555458514021908492) (lf 1220741) (lf 1220741)) (node (lf 7084410014100092207262) (lf 999903583229689918) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16712130743) (lf 136349911810076)) (node (node (lf 6375612447) (lf 936838892513165334) (lf 6375612447) (lf 6375612447)) (lf 98531217785703672605851654) (lf 3375389) (lf 1671220))) (node (node (node (lf 1204363) (lf 15436906598) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 1044939577892519968) (lf 837765199679471754) (lf 837765199679471754)) (lf 14497120404) (lf 3506553)) (node (node (lf 1187979) (lf 972878683709308936) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 936857585284857894) (lf 34638307581975) (lf 34638307581975)) (lf 127558718357668) (lf 112163608911944)) (node (node (lf 14563942551) (lf 1044953870201716748) (lf 14563942551) (lf 14563942551)) (node (lf 106115691323553) (lf 122059750834270) (lf 106115691323553) (lf 106115691323553)) (lf 1121531562716496056) (lf 864793387331960872)) (node (node (lf 35736342749213) (lf 891813891356016662) (lf 35736342749213) (lf 35736342749213)) (lf 114912455614661) (lf 3195179) (lf 1026926280371077174))) (node (node (node (lf 4630683653) (lf 7305577260705321746440) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 936839992964333604) (lf 3288719403) (lf 3288719403)) (lf 16711950553) (lf 102263641554955)) (node (node (lf 1140957193) (lf 1044943974328483848) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 114361558712362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266164902) (lf 15033171979)) (node (node (lf 972878684649324680) (lf 7231871355800711905300) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 972891881472720958) (lf 1597507) (lf 1597507)) (lf 3285391) (lf 1867816)) (node (node (lf 11208532131) (lf 936857584211116054) (lf 11208532131) (lf 11208532131)) (lf 8560262138234951729288) (lf 3440955) (lf 7379562422871689527354))) (node (node (node (lf 1122439) (lf 6125039683181291503624) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 936853187104063524) (lf 16040452267) (lf 16040452267)) (lf 123160269275294) (lf 9060401192)) (node (node (lf 7674638256168252833928) (lf 936831195260567564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846779546229620890) (lf 936856486444302384) (lf 846779546229620890) (lf 846779546229620890)) (lf 24696963120) (lf 6863008536317934354460)) (node (node (lf 15944730714125) (lf 7969885233938512265236) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 999913479773864006) (lf 125907840311491) (lf 125907840311491)) (lf 3326221) (lf 13691617366)) (node (node (lf 94569074278532) (lf 828753601236353050) (lf 94569074278532) (lf 94569074278532)) (lf 114362968211596) (lf 3260743) (lf 125357211172928)))) (node (node (node (node (lf 548883) (lf 1671254) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 7305703374689027883040) (lf 26940786663461) (lf 26940786663461)) (lf 123709085524113) (lf 3457383)) (node (node (lf 9887580933094851559428) (lf 828759097586614280) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 972878685722574886) (lf 3959873587) (lf 3959873587)) (lf 1859683) (lf 100064618528822)) (node (node (lf 10256777031044682629126) (lf 972878683977744396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 114362364133444) (lf 864796144030826654) (lf 864796144030826654)) (lf 206716307161176) (lf 11543429160)) (node (node (lf 4228112407) (lf 828753600967917590) (lf 4228112407) (lf 4228112407)) (lf 927851487757353094) (lf 3522845) (lf 126459138850868))) (node (node (node (lf 1597587) (lf 5903588682303826657288) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 936857584882204704) (lf 95119232770189) (lf 95119232770189)) (lf 47834326425623) (lf 3416479)) (node (node (lf 1695889) (lf 7231979435594699227144) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 8781541983078813581350) (lf 101717107957927) (lf 101717107957927)) (lf 13208400242012121219110) (lf 13422878792)) (node (node (lf 10805747849) (lf 7231799298206673846292) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171361) (lf 127557845844056) (lf 106115557171361) (lf 106115557171361)) (lf 7449862207) (lf 125357210992680)) (node (node (lf 10625756950164884652048) (lf 127555698081814) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 128107132035271) (lf 3178801) (lf 8265042165009354391606))) (node (node (node (lf 13221568645) (lf 6051207670890045292552) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 828759099465662500) (lf 3154468903) (lf 3154468903)) (lf 2040025) (lf 94568469200907)) (node (node (lf 3288473609) (lf 127557308579848) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 855785096081817648) (lf 16711688377) (lf 16711688377)) (lf 136904835915977) (lf 1867915)) (node (node (lf 10404098780955983101962) (lf 7010555462912068419604) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570617411) (lf 1044953873557159998) (lf 5570617411) (lf 5570617411)) (lf 3383707) (lf 1409076)) (node (node (lf 11476983971) (lf 936859783234404374) (lf 11476983971) (lf 11476983971)) (lf 113813212455107) (lf 3350935) (lf 8486367067296275890234))) (node (node (node (lf 1122313) (lf 1044923083607244808) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 972891879727890468) (lf 1450033) (lf 1450033)) (lf 1585320401457315872) (lf 100067101294603)) (node (node (lf 10134659219) (lf 828750301761896460) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 8191246178216592326704) (lf 12953559213) (lf 12953559213)) (lf 2023603) (lf 7084387479601361141788)) (node (node (lf 1279038238836817932) (lf 999913476418420756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369576645) (lf 1071984267951456326) (lf 15369576645) (lf 15369576645)) (lf 3260687) (lf 126459139424358)) (node (node (lf 125355869642884) (lf 114361558581274) (lf 125355869642884) (lf 125355869642884)) (lf 7449731147) (lf 3457353) (lf 136352327729216)))) (node (node (node (node (lf 1138821) (lf 16644669560) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 855785095008075808) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1008921229322190992) (lf 3482023)) (node (node (lf 6346382602072256233604) (lf 7453277314084833198088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 936853187238281254) (lf 12550824099) (lf 12550824099)) (lf 15504007363) (lf 1008908580172857402)) (node (node (lf 12282159251) (lf 936857583540027404) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 114362498351174) (lf 175926223028272) (lf 175926223028272)) (lf 136905775456441) (lf 15301247016)) (node (node (lf 14966595743) (lf 8191102048734865047574) (lf 14966595743) (lf 14966595743)) (lf 1035941177349128326) (lf 3277089) (lf 7379535399074901999670))) (node (node (node (lf 872488965) (lf 828739306377019400) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 936859783905493024) (lf 103915728511117) (lf 103915728511117)) (lf 53332287348809) (lf 3441023)) (node (node (lf 1302663) (lf 8191210127429340741640) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 127557308825638) (lf 105015642841239) (lf 105015642841239)) (lf 131407277777095) (lf 1671179)) (node (node (lf 14563844233) (lf 828747003763834900) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695649) (lf 130857454469230) (lf 141300197695649) (lf 141300197695649)) (lf 17249018081) (lf 1671208)) (node (node (lf 15100813469) (lf 7969849206241004863510) (lf 15100813469) (lf 15100813469)) (lf 128107132035269) (lf 3391797) (lf 1008918478931623990))) (node (node (node (lf 11074183301) (lf 7305586267904576503816) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1044931881579446308) (lf 7449468967) (lf 7449468967)) (lf 16711885001) (lf 85770967367708)) (node (node (lf 11879456909) (lf 1044957168468213768) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 972878686393663536) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 136355080093896) (lf 16643981323)) (node (node (lf 12550643867) (lf 936845489448812564) (lf 12550643867) (lf 12550643867)) (node (lf 15235326147) (lf 7969885260326791331908) (lf 15235326147) (lf 15235326147)) (lf 3260681) (lf 12483657786)) (node (node (lf 15235113123) (lf 1071971070590697494) (lf 15235113123) (lf 15235113123)) (lf 114912724082885) (lf 3522881) (lf 15302344762))) (node (node (node (lf 9740205152082650513412) (lf 936838891573641224) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11215908654132681310224) (lf 8191327236412815376420) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 141302345490649) (lf 123156845821963)) (node (node (lf 12013723795) (lf 936838891842076684) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 972891880533196848) (lf 1564735) (lf 1564735)) (lf 991351) (lf 918844285615931420)) (node (node (lf 103914386137229) (lf 1044957169273520148) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 130857454665838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3293461) (lf 12214255668)) (node (node (lf 56628540153895) (lf 1044953871141240858) (lf 56628540153895) (lf 56628540153895)) (lf 14027448523) (lf 3342667) (lf 13691846728)))) (node (node (node (node (lf 1138823) (lf 1867862) (lf 1138823) (lf 1138823)) (node (lf 102815948431523) (lf 972878685319921696) (lf 102815948431523) (lf 102815948431523)) (lf 1769668) (lf 3408249)) (node (node (lf 253969) (lf 855785093397463048) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 7305793449980110340134) (lf 169328347856916) (lf 169328347856916)) (lf 127558718603460) (lf 105562176667712)) (node (node (lf 10134659209) (lf 999913475881549836) (lf 10134659209) (lf 10134659209)) (node (lf 106115691421873) (lf 1071965575314260038) (lf 106115691421873) (lf 106115691421873)) (lf 136904835801273) (lf 112162400288808)) (node (node (lf 12819095703) (lf 8191147084731138834454) (lf 12819095703) (lf 12819095703)) (lf 48933166964745) (lf 3211559) (lf 8486340043499488362550))) (node (node (node (lf 1409392645) (lf 5534689829625983565832) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 8191327234213792120864) (lf 846773498580123788) (lf 846773498580123788)) (lf 12691900407449987498056) (lf 9060024331)) (node (node (lf 1695903) (lf 1044942874816839688) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1044957170481479718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266394310) (lf 126452897726550)) (node (node (lf 14564139145) (lf 6493992585651732906004) (lf 14564139145) (lf 14564139145)) (node (lf 9445602264933595545760) (lf 7969885257028256448574) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 3162371) (lf 704552)) (node (node (lf 1335331) (lf 936856484699471894) (lf 1335331) (lf 1335331)) (lf 119311039013001) (lf 3359031) (lf 12214517814))) (node (node (node (lf 73735) (lf 1044917586049024008) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 972878685588357156) (lf 12819243183) (lf 12819243183)) (lf 1654938) (lf 11543052299)) (node (node (lf 14026940553) (lf 6493920523659648335884) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 7305766433879904206896) (lf 105015911211163) (lf 105015911211163)) (lf 16040902862) (lf 10469310492)) (node (node (lf 6862900449933387776138) (lf 127555698065428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 1071971073677705284) (lf 1613893) (lf 1613893)) (lf 3195149) (lf 125357211877440)) (node (node (lf 10773132748219717271556) (lf 1071984264730230806) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 114362968260804) (lf 3342661) (lf 109964048269376))) (node (node (node (lf 221195) (lf 828753600028393480) (lf 221195) (lf 221195)) (node (lf 105564995961004) (lf 936845490656772134) (lf 105564995961004) (lf 105564995961004)) (lf 141302345490593) (lf 105562176487476)) (node (node (lf 1243008891726479364) (lf 7453232280287582666764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 96111964126363120197550110) (lf 882809992917844030) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 974935) (lf 10469687324)) (node (node (lf 846764701413179532) (lf 936836693489877014) (lf 846764701413179532) (lf 846764701413179532)) (lf 47834058006599) (lf 3277079) (lf 12885426228)) (node (node (lf 100617059360931) (lf 7305658338692754096160) (lf 100617059360931) (lf 100617059360931)) (lf 13893198023) (lf 3342681) (lf 1026943873765343304))))) (node (node (node (node (node (lf 548869) (lf 136352864600136) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 7305676353091263610912) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123709085573321) (lf 3514795)) (node (node (lf 1400971) (lf 8781397851398063046664) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 891813892429758502) (lf 3691421747) (lf 3691421747)) (lf 1013431976446263456) (lf 864791193073483830)) (node (node (lf 10537312389) (lf 7305703363693911605260) (lf 10537312389) (lf 10537312389)) (node (lf 864796144299327662) (lf 127556101013566) (lf 864796144299327662) (lf 864796144299327662)) (lf 16577781943) (lf 11543150632)) (node (node (lf 2080595991) (lf 7969732112650693017622) (lf 2080595991) (lf 2080595991)) (lf 98531217821735768226848774) (lf 3391773) (lf 126450683002932))) (node (node (node (lf 1335435) (lf 16644866168) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 7305793446681575456800) (lf 97318390292645) (lf 97318390292645)) (lf 52232775721031) (lf 3539321)) (node (node (lf 1187975) (lf 999900281473581064) (lf 1187975) (lf 1187975)) (node (lf 65424633159703) (lf 7969885243834116915238) (lf 65424633159703) (lf 65424633159703)) (lf 1892455) (lf 109960223178824)) (node (node (lf 12416376969) (lf 5903633724897170210836) (lf 12416376969) (lf 12416376969)) (node (lf 141300197744817) (lf 15570960568) (lf 141300197744817) (lf 141300197744817)) (lf 1153058409375531192) (lf 112162668757032)) (node (node (lf 53328528777233) (lf 114361558548502) (lf 53328528777233) (lf 53328528777233)) (lf 128106595147973) (lf 3244331) (lf 8486367065097252634678))) (node (node (node (lf 9463472261) (lf 936830095480487944) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 7969741127546529169444) (lf 3288719399) (lf 3288719399)) (lf 1843417) (lf 105562176487435)) (node (node (lf 2214731789) (lf 936859782294880264) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 127555698245674) (lf 12953526455) (lf 12953526455)) (lf 9076870067985174806694) (lf 1117015861950873696)) (node (node (lf 972878685320429704) (lf 7305658332095684329492) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4765294659) (lf 999913479236993086) (lf 4765294659) (lf 4765294659)) (lf 3318163) (lf 15435874344)) (node (node (lf 11476967587) (lf 7969885235038023893014) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769480) (lf 3522875) (lf 864793388808405050))) (node (node (node (lf 1237127) (lf 6493974564656153624584) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 936857585150640164) (lf 12819226791) (lf 12819226791)) (lf 1843297) (lf 123154362794024)) (node (node (lf 1543675923) (lf 7969669056758351577100) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 7969876242132420296752) (lf 12953559227) (lf 12953559227)) (lf 811059) (lf 7084369465202851627036)) (node (node (lf 18143888187405) (lf 8191246162823429537812) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 127557309087814) (lf 15369543875) (lf 15369543875)) (lf 3162383) (lf 126457528811622)) (node (node (lf 125355869642914) (lf 7969741122048971030554) (lf 125355869642914) (lf 125355869642914)) (lf 1695823) (lf 3293511) (lf 1116998268757917760)))) (node (node (node (node (lf 548899) (lf 15034056800) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 936845490254118944) (lf 22542605918217) (lf 22542605918217)) (lf 1008921229322191048) (lf 3285391)) (node (node (lf 1206973497100812292) (lf 7010555456314998652936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550856883) (lf 999900283486847014) (lf 12550856883) (lf 12550856883)) (lf 15504023779) (lf 1035927978913873974)) (node (node (lf 10256777044238822162438) (lf 127555697999884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 860289795624386718) (lf 972885284000301124) (lf 860289795624386718) (lf 860289795624386718)) (lf 25233924214) (lf 123156845821992)) (node (node (lf 6375596055) (lf 7305658333195195957270) (lf 6375596055) (lf 6375596055)) (lf 8486430125394151096454) (lf 3178785) (lf 1867828))) (node (node (node (lf 1597603) (lf 6051162634893771505672) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 7969885240535582031904) (lf 103915460059277) (lf 103915460059277)) (lf 52232641372183) (lf 3359103)) (node (node (lf 1302667) (lf 7305766411889671651336) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 936859784308146214) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012120989734) (lf 1117002667811340360)) (node (node (lf 12416458901) (lf 7305586274501646270484) (lf 12416458901) (lf 12416458901)) (node (lf 106115557105825) (lf 1071975470918910040) (lf 106115557105825) (lf 106115557105825)) (lf 210014640652382) (lf 13422362664)) (node (node (lf 10625756967207516225552) (lf 1071957876451164182) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 114912455614601) (lf 3244337) (lf 8486403093894271664182))) (node (node (node (lf 10000375941) (lf 6124994647185017716744) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 7305703376888051138596) (lf 4228243499) (lf 4228243499)) (lf 136904298930377) (lf 85770967089180)) (node (node (lf 3288604689) (lf 1071971069651173384) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 882806693846089776) (lf 136352328261814) (lf 136352328261814)) (lf 136904835899593) (lf 136354743771256)) (node (node (lf 10671595675) (lf 7231916391796985692180) (lf 10671595675) (lf 10671595675)) (node (lf 6644359235) (lf 1044957172092092478) (lf 6644359235) (lf 6644359235)) (lf 3178761) (lf 900819992575541302)) (node (node (lf 12013854883) (lf 972891878788366358) (lf 12013854883) (lf 12013854883)) (lf 13893214411) (lf 3408193) (lf 109963645616186))) (node (node (node (lf 9740061023700435124228) (lf 828752500516749320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362477615) (lf 999913477492162596) (lf 4362477615) (lf 4362477615)) (lf 193520556818464) (lf 105564660097088)) (node (node (lf 10403094675) (lf 7305631306099873546252) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 1044943977012838448) (lf 12953559197) (lf 12953559197)) (lf 1859763) (lf 8486340029205837201436)) (node (node (lf 103914386186389) (lf 127557308678164) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369609413) (lf 999917878491463768) (lf 15369609413) (lf 15369609413)) (lf 3293455) (lf 1867948)) (node (node (lf 25841275035683) (lf 127555698114586) (lf 25841275035683) (lf 25841275035683)) (lf 6375989319) (lf 3162443) (lf 112163608510536)))) (node (node (node (node (lf 1204357) (lf 125359358738518) (lf 1204357) (lf 1204357)) (node (lf 1342097980609806346) (lf 882806692772347936) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1008921229322158224) (lf 3359091)) (node (node (lf 7526974222789667537028) (lf 936845488643506184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 7969849215037097885734) (lf 12550824083) (lf 12550824083)) (lf 15504007331) (lf 125356808921146)) (node (node (lf 12282224791) (lf 1044943974596919308) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028256) (lf 972886383511928902) (lf 175926223028256) (lf 175926223028256)) (lf 141303956185305) (lf 426024)) (node (node (lf 10671579287) (lf 7305703369191469744150) (lf 10671579287) (lf 10671579287)) (lf 1646665) (lf 3195173) (lf 837769592020877366))) (node (node (node (lf 1409359877) (lf 7305541231908302716936) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 972891879459455008) (lf 103915460010125) (lf 103915460010125)) (lf 66526963769431) (lf 3506559)) (node (node (lf 1433735) (lf 1044939576281907208) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 1071971071664439334) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777063) (lf 136353133158520)) (node (node (lf 14564139157) (lf 828750302298767380) (lf 14564139157) (lf 14564139157)) (node (lf 141300197630113) (lf 7305793463174249873470) (lf 141300197630113) (lf 141300197630113)) (lf 17249018049) (lf 123151745466408)) (node (node (lf 15100813457) (lf 8191210135125922136086) (lf 15100813457) (lf 15100813457)) (lf 114912455598217) (lf 3424565) (lf 125358017265718))) (node (node (node (lf 13221666949) (lf 936831194992132104) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 855785095276511268) (lf 7449600047) (lf 7449600047)) (lf 14966939803) (lf 10469212171)) (node (node (lf 14026940557) (lf 1071984263790706696) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814563866) (lf 999900284157935664) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 136355080077512) (lf 16644137080)) (node (node (lf 102815008776339) (lf 7969786154746709934100) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 1044943978355015748) (lf 13624729795) (lf 13624729795)) (lf 3293449) (lf 900825490133680192)) (node (node (lf 8338730055520019054755) (lf 8191327228716233981974) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912724082829) (lf 3547567) (lf 136351925076026))) (node (node (node (lf 13490069641) (lf 1044925282630533128) (lf 13490069641) (lf 13490069641)) (node (lf 106114751783085) (lf 828755801064947750) (lf 106114751783085) (lf 106114751783085)) (lf 123710025179297) (lf 15302230027)) (node (node (lf 801725406134829203) (lf 7969732107153134878732) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4362592315) (lf 127557308907568) (lf 4362592315) (lf 4362592315)) (lf 8121147479) (lf 109961632350236)) (node (node (lf 720662262378037388) (lf 7969687076654419230742) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 1044957173836922968) (lf 1630279) (lf 1630279)) (lf 3162391) (lf 900822184887795764)) (node (node (lf 30239724199971) (lf 7305649331493499338784) (lf 30239724199971) (lf 30239724199971)) (lf 14027448519) (lf 3359063) (lf 1117004871196672072)))) (node (node (node (node (lf 1204359) (lf 16643981398) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 127555698163744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1769620) (lf 3424633)) (node (node (lf 385055) (lf 882806691161735176) (lf 385055) (lf 385055)) (node (lf 169328347742228) (lf 936856485773213734) (lf 169328347742228) (lf 169328347742228)) (lf 127558718603428) (lf 12886007872)) (node (node (lf 12416376981) (lf 127557308612620) (lf 12416376981) (lf 12416376981)) (node (lf 106115691421857) (lf 114362766786634) (lf 106115691421857) (lf 106115691421857)) (lf 1153058410315186392) (lf 100061329932328)) (node (node (lf 14966579351) (lf 8781442895090918227990) (lf 14966579351) (lf 14966579351)) (lf 48933166948361) (lf 3227943) (lf 7379562420672666271798))) (node (node (node (lf 2483134469) (lf 5903624711100845686792) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 1044953871543894048) (lf 846771849111306380) (lf 846771849111306380)) (lf 1549291054346977352) (lf 11543830539)) (node (node (lf 1695919) (lf 936857583271591944) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 1071984265803972646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266394278) (lf 704523)) (node (node (lf 828750302433935496) (lf 936838892378947604) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9445602264933595480224) (lf 8191246185913173721150) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3187075) (lf 125359358738472)) (node (node (lf 2617548835) (lf 7969876227838769135638) (lf 2617548835) (lf 2617548835)) (lf 128107132035209) (lf 3424567) (lf 123157516910646))) (node (node (node (lf 188423) (lf 6493947543058389352456) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 999900283352629284) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 100064618266664)) (node (node (lf 11879587985) (lf 828743704692031500) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844221098) (lf 936853187909369904) (lf 855787295844221098) (lf 855787295844221098)) (lf 16040902830) (lf 85767678754844)) (node (node (lf 1286173) (lf 936856484565254164) (lf 1286173) (lf 1286173)) (node (lf 1459205866317692932) (lf 8191327254005001420868) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3244301) (lf 1035933478955040832)) (node (node (lf 1315073083908046852) (lf 828750302701420570) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 936861435992506508) (lf 3162439) (lf 112163071639616))) (node (node (node (lf 352267) (lf 7305658325498614562824) (lf 352267) (lf 352267)) (node (lf 97318457409680) (lf 7969786164642314584102) (lf 97318457409680) (lf 97318457409680)) (lf 141302345441489) (lf 109960223064116)) (node (node (lf 1220755) (lf 936839991353720844) (lf 1220755) (lf 1220755)) (node (lf 106115691405495) (lf 891817192172601406) (lf 106115691405495) (lf 106115691405495)) (lf 974903) (lf 123155772080156)) (node (node (lf 2214846491) (lf 7969714098252183502870) (lf 2214846491) (lf 2214846491)) (lf 56630151028807) (lf 3293463) (lf 1035937872303685684)) (node (node (lf 127005875298467) (lf 936839992695898144) (lf 127005875298467) (lf 127005875298467)) (lf 14966972619) (lf 3318163) (lf 8486511190180933402696))))) (node (node (node (node (node (lf 286731) (lf 123158993305686) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 828759099197227040) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 123709085556937) (lf 3539297)) (node (node (lf 1663115) (lf 6494019600652427411464) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 909828290939273254) (lf 3959857203) (lf 3959857203)) (lf 1153045214564909216) (lf 900819990092513334)) (node (node (lf 1237015) (lf 855785093665898508) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 1071961177267748926) (lf 864796144299327646) (lf 864796144299327646)) (lf 136356019617974) (lf 100067101294632)) (node (node (lf 4228112411) (lf 8191093041535610290198) (lf 4228112411) (lf 4228112411)) (lf 98531217821735768159698950) (lf 3440925) (lf 704564))) (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 936856485370560544) (lf 97318390292621) (lf 97318390292621)) (lf 52232775720983) (lf 3187075)) (node (node (lf 1302673) (lf 127555697967112) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8191246172719034187814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029808136231) (lf 125357748445256)) (node (node (lf 14563860617) (lf 6124994653782087483412) (lf 14563860617) (lf 14563860617)) (node (lf 141300197744801) (lf 130855843856494) (lf 141300197744801) (lf 141300197744801)) (lf 2105533) (lf 102260353220648)) (node (node (lf 53330676293661) (lf 972878684648833046) (lf 53330676293661) (lf 53330676293661)) (lf 110514274869385) (lf 3309867) (lf 105565330604086))) (node (node (node (lf 10000343173) (lf 7969660047360073564168) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 1044926384021225508) (lf 4228259887) (lf 4228259887)) (lf 16711885001) (lf 9060401163)) (node (node (lf 3288473613) (lf 972891877848842248) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 936857585553293354) (lf 136902151184567) (lf 136902151184567)) (lf 136904835916005) (lf 1867783)) (node (node (lf 972878685320413320) (lf 936839991890591764) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033730115) (lf 127557309022270) (lf 5033730115) (lf 5033730115)) (lf 3449251) (lf 16643981352)) (node (node (lf 12013838499) (lf 8191246163922941165590) (lf 12013838499) (lf 12013838499)) (lf 8560262142083443753096) (lf 3244351) (lf 8265006138411358617658))) (node (node (node (lf 1368199) (lf 936836692550352904) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 7969885242734605287460) (lf 16040452263) (lf 16040452263)) (lf 53332690018337) (lf 15301926952)) (node (node (lf 1812111379) (lf 828747003226963980) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 936857585955946544) (lf 12685107373) (lf 12685107373)) (lf 1666396739890462770) (lf 819740899860201500)) (node (node (lf 1279039888305635348) (lf 936859783100186644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758963909) (lf 8191327255104513048646) (lf 13758963909) (lf 13758963909)) (lf 3211535) (lf 1671340)) (node (node (lf 1026915284114751620) (lf 7305703371390492999706) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5302214727) (lf 3342663) (lf 123158187999296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1867980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 7969786161343779700768) (lf 26940786663433) (lf 26940786663433)) (lf 8265082710607389065360) (lf 3408241)) (node (node (lf 95118293049477) (lf 7231916385199915925512) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 127555698212902) (lf 12282388643) (lf 12282388643)) (lf 15369789635) (lf 1116992772206690358)) (node (node (lf 10256777044239291965446) (lf 1044939576550342668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 999906881764573252) (lf 1581121) (lf 1581121)) (lf 25233924184) (lf 126455380754472)) (node (node (lf 10805829787) (lf 936839992024809494) (lf 10805829787) (lf 10805829787)) (lf 1035937878814244998) (lf 3211553) (lf 15435874356))) (node (node (node (lf 7158066364012550996100) (lf 6124949611188743929864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 8191246169420499304480) (lf 103915728511141) (lf 103915728511141)) (lf 103367511432038939215151126) (lf 3383707)) (node (node (lf 1433739) (lf 936853185225015304) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 972891879862108198) (lf 135802102669479) (lf 135802102669479)) (lf 128108608643271) (lf 13691314262)) (node (node (lf 14563942549) (lf 936831195797438484) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 127558248497246) (lf 106115288670369) (lf 106115288670369)) (lf 210014640652350) (lf 123158993305640)) (node (node (lf 106113677910173) (lf 7305766419586253045782) (lf 106113677910173) (lf 106113677910173)) (lf 128106595147913) (lf 3309873) (lf 109963377180726))) (node (node (node (lf 11074117765) (lf 6493929528659879837704) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 936845490522554404) (lf 7449468971) (lf 7449468971)) (lf 15101272265) (lf 819740903148535836)) (node (node (lf 9731940489) (lf 8191327221019652587528) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 891813893100847152) (lf 1531963) (lf 1531963)) (lf 136355080093924) (lf 15435874315)) (node (node (lf 102814874558611) (lf 7305703368091958116372) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1071984267414585406) (lf 13356277955) (lf 13356277955)) (lf 3211529) (lf 112162401255478)) (node (node (lf 15235080355) (lf 999913476552638486) (lf 15235080355) (lf 15235080355)) (lf 13758980291) (lf 3440961) (lf 13691732026))) (node (node (node (lf 9740205138888510980100) (lf 7305649318299359805448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477609) (lf 127557308809252) (lf 4362477609) (lf 4362477609)) (lf 193520556769312) (lf 105564659515403)) (node (node (lf 12013707411) (lf 936836692818788364) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 8781541988576371720240) (lf 12684992669) (lf 12684992669)) (lf 16510632114) (lf 102265050841116)) (node (node (lf 88521223348365) (lf 1071971070456479764) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 127557846040664) (lf 125907840311429) (lf 125907840311429)) (lf 3195157) (lf 16644407416)) (node (node (lf 30239321546787) (lf 936857584479551514) (lf 30239321546787) (lf 30239321546787)) (lf 7449731143) (lf 3195211) (lf 1008918480139583560)))) (node (node (node (node (lf 1335429) (lf 15033172054) (lf 1335429) (lf 1335429)) (node (lf 1342104577880973322) (lf 891813892027105312) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 1008921229187940496) (lf 3252619)) (node (node (lf 7527046280383705464964) (lf 7969786148149640167432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 8191210143922015158310) (lf 837769598262853778) (lf 837769598262853778)) (lf 128108474425541) (lf 12482723851)) (node (node (lf 819742003734659206) (lf 7969903243938975268876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926222913568) (lf 999907981276201030) (lf 175926222913568) (lf 175926222913568)) (lf 141303956185273) (lf 837769590141796392)) (node (node (lf 12819095707) (lf 936845489583030294) (lf 12819095707) (lf 12819095707)) (lf 48933166964805) (lf 3309861) (lf 8264979114614571089974))) (node (node (node (lf 2483101701) (lf 7453115184498247565320) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123812) (lf 127557308776480) (lf 846773498580123812) (lf 846773498580123812)) (lf 66526426882121) (lf 3539327)) (node (node (lf 1695879) (lf 936856483759947784) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 8191327237512327004198) (lf 135802505322647) (lf 135802505322647)) (lf 135805324288199) (lf 123154362794070)) (node (node (lf 14563942537) (lf 936836693355659284) (lf 14563942537) (lf 14563942537)) (node (lf 7121298999747529801888) (lf 7969876249829001691198) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17248821441) (lf 15301525544)) (node (node (lf 15101075617) (lf 1044939577221431318) (lf 15101075617) (lf 15101075617)) (lf 128106595131529) (lf 3506485) (lf 13691699254))) (node (node (node (lf 13221798021) (lf 7969669054559328321544) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 891813892295540772) (lf 11879702699) (lf 11879702699)) (lf 1818826) (lf 1116978478555529244)) (node (node (lf 10805715081) (lf 5534689831825006821388) (lf 10805715081) (lf 10805715081)) (node (lf 105016045559979) (lf 127555698294832) (lf 105016045559979) (lf 105016045559979)) (lf 909415) (lf 94568469299228)) (node (node (lf 12550660251) (lf 855785094202769428) (lf 12550660251) (lf 12550660251)) (node (lf 15235342531) (lf 972891881875374148) (lf 15235342531) (lf 15235342531)) (lf 3326217) (lf 105564659695680)) (node (node (lf 1351717) (lf 1044953870872805398) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 3178821) (lf 918844288031850560))) (node (node (node (lf 900799099506311300) (lf 6272640657369000624136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 828759099599880230) (lf 106114751766673) (lf 106114751766673)) (lf 141302345490641) (lf 126455381024870)) (node (node (lf 1220629) (lf 6272640659568023879692) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 8191327243009885143088) (lf 4362592311) (lf 4362592311)) (lf 8121147447) (lf 1035940074951065628)) (node (node (lf 846764701413228692) (lf 828750302432985110) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 47833655337027) (lf 1071984269159415896) (lf 47833655337027) (lf 47833655337027)) (lf 3211543) (lf 12482723892)) (node (node (lf 88858040197222780681601030) (lf 936838893184253984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966989007) (lf 3178841) (lf 125357748043848)))) (node (node (node (node (lf 1335431) (lf 15302656096) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 7305766425083811184672) (lf 783720904639398026) (lf 783720904639398026)) (lf 14497120404) (lf 3449251)) (node (node (lf 647215) (lf 891813890416492552) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 7969876236634862157862) (lf 1499191) (lf 1499191)) (lf 1044961022799544484) (lf 12885426187)) (node (node (lf 14563860629) (lf 1071971069919608844) (lf 14563860629) (lf 14563860629)) (node (lf 106115691389105) (lf 127556906319946) (lf 106115691389105) (lf 106115691389105)) (lf 1153058410315186360) (lf 1008906378532012072)) (node (node (lf 14966841503) (lf 855785094336987158) (lf 14966841503) (lf 14966841503)) (lf 1477229061188665412) (lf 3309863) (lf 864791189785149494))) (node (node (node (lf 4630618117) (lf 6493920521460625080328) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 828753601907441700) (lf 846773498580074636) (lf 846773498580074636)) (lf 1549304248486510664) (lf 9060122635)) (node (node (lf 7600842271574581133446) (lf 7969885227341442498568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 7305703380186586021930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8781695141208057757862) (lf 136348502523990)) (node (node (lf 972865490509791368) (lf 6494001592850987663380) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9445602264933327044768) (lf 1044943977952362558) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 3195139) (lf 1035951066443415592)) (node (node (lf 2885984291) (lf 8191237156723686408214) (lf 2885984291) (lf 2885984291)) (lf 128107668906121) (lf 3359035) (lf 15302311990))) (node (node (node (lf 319495) (lf 936833394015420424) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 127555698196516) (lf 11745452199) (lf 11745452199)) (lf 6510338135) (lf 109960223064104)) (node (node (lf 14027071633) (lf 7453151215494289850380) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844221082) (lf 7969849220534656024624) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040706222) (lf 1035913683047710748)) (node (node (lf 18143888236565) (lf 8191237155624174780436) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495683) (lf 1044953873959813188) (lf 13490495683) (lf 13490495683)) (lf 3260685) (lf 12886310976)) (node (node (lf 125905692565667) (lf 7305631313796454940698) (lf 125905692565667) (lf 125905692565667)) (lf 114362968260748) (lf 3211591) (lf 1008918479602712640))) (node (node (node (lf 614411) (lf 936839991085285384) (lf 614411) (lf 614411)) (node (lf 105564995960976) (lf 1044931881713664038) (lf 105564995960976) (lf 105564995960976)) (lf 123709622460577) (lf 9060401204)) (node (node (lf 10537312403) (lf 7969741114352389636108) (lf 10537312403) (lf 10537312403)) (node (lf 105015911309487) (lf 114361961480254) (lf 105015911309487) (lf 105015911309487)) (lf 7986798647) (lf 15302098972)) (node (node (lf 2214846487) (lf 8191075027137100775446) (lf 2214846487) (lf 2214846487)) (lf 56630687899719) (lf 3326231) (lf 13422362676)) (node (node (lf 127005875364007) (lf 7969741125347505913888) (lf 127005875364007) (lf 127005875364007)) (lf 14966972615) (lf 3408225) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p19145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fc62a460582fe30d2301c17f17d517f603c8c3a8bcb092c2f2407180b601c2036c05b00d901ce02d807280df016c03741f780be07da046c0790119085603e8214829701ec0a5438380c20e0a1c0c06107010e1e0308386870b01841c241f980be07e2085c05d0215043602e810c821f0174087410980ba04221e4c07f0791022e03c808a842f01f410b45ed8c3e18222dec61f0b7916163158584801f185c00745718c2e15c22b2c6270ac914ee313853a8bab189c2f645d38baa174a2e2c5d50b8916e62ea85b88b1717542c545fb8c0a180a2c4c6050b1117e6309860a8bd7184c2f544e78c5e139a2e5c5cb0bf5176e2e585da8b2f17f42cb45d98c1a17e22c9c60d0b2514fe314853e8b2b18a42ec45418c521652273c61509cd003e2a0800e8a7f14fc007453b8a76003a604c0c900b630225f9c0e900ba2fca5ebc50117ad317602b8b8e970701a45c14b9981be2e6204cc0810131025e04080968403019c10043d1810e0f42104c0670411081603382048407019c101420780ce081a111c08504450876042821c84430214110438d80d20e3208bc065022d0256040809481270204049407780c601da0adc08302b50e3e034838e872301a41c84ba986aa2ea25c8c04917212ff606d8bfc8adf153c314856f01f5316e2478358981330240364c5987b21042603c0cb180d2ece29b8bb298af02a4270439380d20e4a2e3c5790b8d17260c98462867f17f42e44337867e149c19b45f38b9617ca044c079018e00f40444c5581ca0422629c23d01a609fa628c2c504fd313e031804900ed3136227848898970384375c3f7017d14f629e808c8dc71b8c17b86ea989317742a64c478bbe17be31485ee8ad7021412b80be814302842b5810a988b034c61ec06704b202fa0c3c18700f630f2621c0ab017a09f2620c26709bd30fe151859e987b03a41518110987700cc0464c39815609fa2d2c5510b4930de23f8414986b016c0854c33814e02e413e45658aca02820f5c1eb03f130c617a87168f2b0bdc3ca4bff80b6083401b806c8b5b15442d64beb8192083c122859f80b62ffc2fe859f03ee00240018bea97ff016c2aa857d17fd2fbe00780a117de14fa617c1c50475179e2e585e68a7b14f405045678ace0282604cc09035130b62a8855c97c3019c5f04c278172309a109c07d042530ae17a83128b8318ac2e04c2980b603240bf81a9021215e42c84c27814e09fa612c0dd04fd0e2e03483f5069e0e2a2d3c5a70bfa1582611c25904fd301604080d304623012610c1b70911307e30e85ce983b0db42504c1b888a10725f0c25917c1105e20b846a983313cc2864c17898e127260ac26f0625187630f861c98270a1c14d4c1189f6117c2984c0f850e0a62186c197061918b6317862d17a9152e143854a981b0fe405f4c0b8386078a5e1c2871785168e10a80a117de168a2d0c6270b41167630b859c981316442a8c6170aa1301e02f820f180d044602e80a10ad604425e1c29917860b4a2dfc62f0b7d301e01a806c8ab718a42ad4c05809e024a2f2c07d00be070460282150b3618a42d1459980be30122a2c17d02c20284045853d8aca189c2ac40058b32167c29e85450a9a179400245698ad20282002c00500e1178630b85e0980b07040fc4c03869210b41c34c0181d2150a5ffc06d000204225fec04917392fee0438bf987e602fa5fbc56b0141150e2a180a08af3185c2bc456b8af2185c2b445438a8615aa2d7c5450b5d001600283828aeb189c2ba4bf580ba00dc0648be580da16060508be50a9915ee30685808a87150c2bd810897cf2f9c2cc4bf3830a04225f8c6270b31177631385dc97df18a42b34bed81422f942c64beb821201b45f4c57517cf189c2a6456d8c5215ba0f5c59f014215142b641e583ca005c0f545ab84e602842d58be58c4e15925f1c0a701520c325f0c1c30401184603382650386080a2a4c5490c212f7e279852f16fb2df42854bdd80d20d3c1c74bdb803200b40f14b8580962e125bfc36b08350c1e2798b7e860b0c1c05c830497b310e45dd454b85a616fc2a586190a192f0e5e185be839f07340e784ee97af111c265851c97ab13cc2984bc1978216fa5e9c61b0b6718ac2d94bd186ce106a2a3c61d0a8e173c1894bcf8a0614d41638520979b2eac0174bcb886210725e4c4fd0a6116ee31785ba978f02f423145b58b6a0c542a385ce978b18b45e1c62f0b612f0631786188553151c2de82a88beb18bc2fa421f85be0b84149821e977f187c2da4bbd888614cc28e4bbb8a16180623484178c3a187c300440d881a02ac20b4bb989fa0bdc1534bb78a6614925dac2e705c52ece1758528976301a41c54baf8bc612de306857a895f12bc25b84ee975b02c405b802e9757071c0e484ee975301a41fd838a974f01a428e850107252e9620180be974714d42924ba18a02148a5cfc0a5016606e25cec063077a01da5cdc44d0a492e6623c8b9787ee10525cac27f017206e25c9c4d509a214042774b9180c6036403b4b8f80c60edc03b432f81ba0cbc13f4b8d84ba13825c5c4810a512e2623b8528970f14dc2944b8580c6036c1da807697070fd41d6838a97030bbc294440b85da14a2202c405081602fa5bfc50d0a5e2df630c8b7b8c5e18b25bcc53305921eae22885208f531eac3d484390f711eae21a84370f55) (ReplayFast.packedGroup 6 0x23a60b2815f11d12d8e279852c85030a8c128828095ef10e421986be95d70bd45ea4a4186920f224ecc0b501660c6418546298c3616cc14c40718c52022a006c00d000601c24e7c06900c60dfc461451f8072319c03742c78a060b1c28f49bf84de0c5a43ec06900ce018c43e8a41042229e24cdc06700c621fc521821114f51a161378684930f0d141ae48b3868a319a35dcd3d0d760b2c225898700ce2adc03289d516da22cc42c86bb016a02cc164899b0cba0a8c1858b489337083c4c9cc8915ed261e22588b310b2019457589cf16c634fc032885913b2019403489c70736019c4c980b50022007c26683b3191207a44df899b130e00e41a280cb17fe319e2a7859506b92d8e16586ba95d71aec165806700d222cc2148aa716c6112c42c86bb016a02cc1648aeb0cba0a8c1858b3c95d7019c0348aa7016a083c54bcc8915d52166034806500c6233c42c8429118122ce35d80b501662a5c63382cb05920c2c459868a98cf1aec16580650d7602d4059869b18ce0b24185868b05ee26d2633c69b0d762a5c16486630d1619fc107820d05460a846334a97816a02cc03382cb05921a6c185868b05ee2a5a6a0c26f0d351aee2258d3d0d7534fe0328069016e029420a8b6d139e2d8c1cd84290d491aee032806900ce2ca45918b1713522a342148d3f0a02140c35d868b03e6198a69fcb2900d22c5c03289a9085202d429085350d363224331826f15a934f605b80b308c522ce032806310b20a8c4594d3b89ae14b269cc2f7179234de1898d358ba618da699c20b1131333e1778cce9a6302d4052827e9a5f019c031887b14ee084451f4a4b841e08345254d2d80d2019c24684c09a5701a4031889f1a53083c5674d278022007c0f44d25816e029420a4c9583023252002c00503f1348e17382de9a430d141cb8380942310041c64a019422083c5004c578156315a68fc1cf0401347603e807b11120b6c42f4d1b814a028c1a88055005d3466067807682db05b46624cd185ca33425f4c06500c606dc09f43c387862fa41e34d17888e2f4268ac19119c934362468d0c9a270bdc18a4d1190f62a0c1cc8a848a3f14d428f4d0f8102020c0d881748beb0dac1e1442f8bea10ba686c4c909352e960be8ba49267101c24448dd926a24cc0b088dc9a170a6c2dc86250a15342604080850475341e220841a9a0b0a1414d4d038c3616cc6074d01810e020c22d4cff847602bc051827e99fb004c01281e885530aa43194cfb8b72189428641d384be072c10141d183a2074c2774cf98386080a65cccb905de025267bc463014e104a67ac0e1082514ee02f81bd0a7533ce07480a099e301fc1f4856499df031c066882a832f065c16d815a99db13e42974ceb88020e42674c25704f918b6316861899cf152431045cb8b96155a47bc243048a23da2bdc57b0abe022a672c08504c202fa671c26504012e561ce8b948b4b14fc2a740a180ba0282109c5a5042533860e0821299bf015c66ec49903d1336e02b802e99b314142774cd7848606fc10a4cd5817a02ac101801700ed2fde0ca80f1022d0a060bf8bf7021d09ee14080a904f5334e5df85ce99a30bf414682dc999f02440bd4ccd88a22eda665c5fb0c6933262288486998f14d42944cc581da056a661c36708453306225841c997f110c20e4cbd8806138265dc2cb0a4132e606a8096996f068424342d585ea0b5265ac36d084132ce1b584228b87170c5df8c1299630d6c20d4caf820a1082656c491091e00ba655c15308b132a627484a0994f13d42858c1f983e0c52652c1010839328e1738528994311045bf4c9f85ca14a22c3cc9f0b0d05a603d8079034e05a264fc61d0a150c3613082db0619001e2b4800703f1327600a81e28b1f06a42c7808a9937014404a438380a607a2038c383189201c2481c24904aa240a375c19301be1baa64cc03b00ba031464b86090aea156264bc16501153256123831105f5324e063803f01192b865728ae9073a2b82572c39907362b92648c0d9171f012c5c74c8f83160a8c08445a7849607042d343bf80920efc03b435787ee118a19ac35709dd05c60b8832d866a0cb4294417182e22e2c13f8281017a02442094c8d87ea0e32645c29f06152f9e0de8bff17ce07da644c0e104fd321e032819b017d32161948528990730b40454c7b86120c2c1748c7a990303842084c7f849e15a263ec233058131ee14682e298f3096c13f4c4b84b6067c6254c77833e09a263ac3450701302607581168b1f156c2c74ba580660584604426984d22e92639c3ff072131c61a78c6f87fe2ec2168c28705a12e7606d8b9c98db00cc0364c6b82c603ea634c3f51761319e14c8c658b6617341894c6387ea103a160c0d10581318605480a70611317e11a852898ab146c25284d298770c842944c35869e2ec25e1c02d06e503e65e180f8980711c420a45718ae215a25fac34f07252fce0ae80fa97d7301c2b7c0350add2fa61fa8392972b15bc03746178c2e1572317c0d507b2025a315c56f00d9169e04585a7042918a62ae85718ae203ea313c5d306290d4e1a984ee8c3f01b45f48bf28c2f1544036461581be103a160cb8b08290ae615c84eb058114f603c853c83d7017c0f5454b89ee152a2a2c0c50a89001603080048c2705fc5fa418784a2061a306c3e91805182e06e8b948c13)) (q (ReplayFast.packedGroup 6 0x5fc0648067154a02d405985530b2606b41878c8915d2180c188829f06162cea0edc83d00ca01a416b89c509ce0d2c0c3847b08f228b40bf80c900ce2a9433080b5003e0d6c6a5839f14ce17a401b820d037a2ffc2d9854f0aa615042c981ad061e322457486031a0a076a16bc4e7069620f40c3847b08f201940318145030e0e74273834b107a11ec23c847700d201942408a3113922d54064817f0c2e14a416b866d13b22cfa336c06500d227240338aa905461a2216bc06500d227240338aa913b22cfc1288c3f041a0b5c534461780ca01a44e4806715520a7c3018aed016a02946284481830e0e74273834b107a11ec23c8477016a01a42408a250c2e19a65708c851911185e03480651372019c54d8603053e0a8c59a8617063214a230bc0b501660c0c29482e70cd912060528395016e1044273834b107a061c23d847908ee007c6a583d9090219a41b686668bfb185c2fe466984d6083c43e44818a5202cc034806700ca120464f8319065205b456d8a79132a282c4828a4d13ce0a8c0648033041a187a240c06900ce34c453c8a0b120a29340648bff0a9e156c2fe447b88ee01a44248b1688ef02d4034853708f612043348477152d19a60348d3115cd120629b80b50736120423b8d3115e512064c98b6c88f70e5405b80a500ce019402c801f019619a41cc839b0ce2083c23d8b5d16da27545ba8d4b090210445398a3b07b200dc0bf837d124111ee29b80b50166019423d8477146a2734301829f05460c2c5a14671956e11dc557466980d2019c3348aa708ee0e1a334c245041e19c40658669031630fa334c5330c7a19a2338c06900ca271c23b89c2830f20f4273834b00d2018c0c388bd00c6231c2ce806310b2019c032801f072e21fc42a88cb116e10a46a588730b5614dc299847b1a62219c44a820b0cd2033402c84f3183218645bd852d0a620fbc1888645050118f63168c188b5704b4244459d80c622820c3c34b09ce20f442c806500c611e40a28395016e02940c384108ac3230c1cb88ba830f20f40c3841a86fb09140de837c82e70294008817286fb14f4046837d0aba16740fc455f8652322216bc01f06da0e0a10ec0631131061e1a584e7107a21640c38b89016e02d4034806711720b9c26f8671097e273c33b418787b20f4c273834b107a216423c84770cc202cc034806700ca018c00f8d4b05ae327c10e8b8906320ca40b6888d112221e444b8865109e224c418885d08520f9c0628186843b0c3c135821d05d608fa10ec06319de02d4034806500b2007c10e863d0b5620a42af886f10962184438817f105a0f9c5f6455f80ce0194031803d011a157c2b085930b5e09cc1058863109a20b60bf81ac9053019c0318245048621da2d5c06319de01a4033806500b220d4415882d106e20bc41488f702fe082c1f385aa85af0d2c1ec83d309ce20f442c8479016a32245c488b905ce0b5c336c66d04de1962443ccfb1a090b5e034806700ca018c02c889110f2225c432884f112620c40bf842900fe0f9c0628281111a0b6416b885d110e092c67948b98696139c41e885907a62e24059816d08b521661ca80b7016a02940348063003e233c45288c110b20e5c46488d31172352c42485270a6e3224208895d87b208fc3384849825a121a423c0b5014a09f241ec44509cd1b165858471161d139e1a584e70d8a0e5405b80a500c63554273813506951b1620c86c489cf0e5405b80b309ce118c69f44e7816e02cc03184e708c6233a362c395016e029403481351a4d139e33086bb09ce1b12332c2a31671139e21b86b6870f01a40338aa2869701a41a5896100c601a41a5896500ca0d342388479027d0d361ca8d2486970e5405b80a5107a0e6c1a5897112da300c4b9434b907a19841ca834b1a4a0e644ae834d11da24f21a6c067128e0834332434b872a20f41cc839b06960d342228968869b11c420e434b92d6257c15082a587a6115a150c0b7014a1042088c4a704a615a42f0838700160d341a58111054a0a8428584e70c3120f6031884900ca20ec420866115ee20f409c88470852211423c86b695ef018c03281a1027e11140318d3d109119861ca80b7014a018c232866115ee354e20a884495ef119435d8af70cc20e5405b80a500c6354c6aac4151141354e09a866100c602dc0528395082a231a6a8c48d093934ce69988829a9f195c0d386a09a9313542698d45891a12826a1c37d03f1151603d85448cc319846a281351a8535166a4839b1a8a18042874d4d8bf611a26a2cd4907360e646a28661072a1aec05b80a500ce007c20a8aaf16ae352c535820d0cd1352e24c83829a931aec57b8395016e02940348d4a9a8b19846a18d451a91352e20a8b609a931aec57b8069026a2da26a2c6611a860e641cd8d45026a2d7a6a2c39b0cc20e5405b80a5083210545b74661872a02dc0528661082a25b2261c5b3053912fe26184e9097d19861ca80b7014a01a4330841512c119861ca83991a4a257433086bb09a91986033894706da126449e820d0cc1350e1ca80b7014a350c20a89589a8735141ca80b7014a350c35d8af69a8f2cac1cd8b189a8b0e5403484191a4a319a6a1c415164134be58883991631349e20a8c6796262f561cc8b0a93bf292c697417382e6024a476c4991a4d01c60b2807091d323a44ef816311d9) (ReplayFast.packedGroup 6 0x111420742d9843a0e540108011054a10641b9837d02e602dc052806309321114207884500ce01944978947127a10b416c42a5843a10640b9845d065e0a944b6432f82e60df410e832f08f61204216835b0862146c24283a10bd6188428786be890b0874197817306fa11ec240842d031a0fb403384a9090a139c1ec83d7128e254c2cf896689cf019c02c88e111b2236c1e988df00fe16aa242c3ed0902063428d84a9090a0f4c0618079085a06341f6839509aa134c24c84a509ce019c02c85ab1272084433144e780ce016449f8951127618346248bfe890b12144a9448187da02d4032892f07b211fc23e88d7124a14a40c184810abe24a2240c06500c620ec061803300ce1204493447b86fa0e540b9806508f610b4692892e88f705cc1be83ed065e0e54033806508f634944978947031a139c47083d712ce12a44a9859f80fe01642d544e7872a34942428953095334c4198c33119091216061803300ce251c240c059048a14f223dc063016e02946a9437d80d20df44b08419043911de26b84a886fb08741a5c44506990cbe1978395043a02dc0528419069630dc49a434b80ca018c0d0813c865f087420c8958865713d428542d9841a198a10ec17300c60b6410e8303065e0cac463838708ba018c212837d0d6e04b41a5438780d2018c45e432b80d20194195838708ee270c573842708f511de0348b6086fb04b4242432b80ce01941cd8aaf139a1674579421d85b205cc22e8395016e02940328059003e087423b834d06560e641cd859f09ce24c44cc89bd13ae1204065820f1a962e2c4c2841112fa00dc1ec818306fa2392273c39502e60b6410e8477069a0cac1cc839b0b3e139c2ce8af889cf05cc195842d072a0b6410e8477069a0e641cd859f09ce11ec4aa44e7885a0e5422e80b7014a120420884e708f62b922cfc45d016e029403380651292264454f8ab9090210b42cf432b82e60b6410e8477069a11741ca80b7014a01a4033806506562a944a2898d073a109c2408a9b0b3e2aa2195c17305b2087423b834d08ba0e5405b80a500d2019402c801f065627144968995073a1204065820f048a26e44e48d4b171610444c0897907a600dc0c189c100da33c42a6432b82e60b6410e8477069a11741ca80b7014a01a4195894f15c22ba4240842715da167e27384108657091410e820f019605cc0c68477069a11742cf8c3f053e0cac2f445fd8a1a2f4c14d45e980d2258c59d8849016a02cc29b830a8b57032c10782450aca02842a6800100d911de10e806905b205cc033806508ee2c544d38a8b15a61676216847b841e198a23bc06902e6019c032839b13462a14695832b884e198a10ec2d902e60e5405b80a500d2019c0328063043a222c44f887b10a2228c1f68425072e09140c6889d069a10441ec8833028a191c02c81b70d3609c429e8001014108761a6847705b205cc22e806900ca018c240821d112e22fc42b83ed031a10b423d80630c8e019c440806510ae01a445f80590a520cac5c585170d3621a435f8271062204445ef447b80c6234410ec17308ba11dc16c859d043a16ac212832b08f516ae03480631185167622e848100d2019403185ab1122214c213859c8b5702941ca80b7082211742408063084a0e5c273888f0b3b14a429b847a89cf007c6a5895c8903149c424447785b205cc22e839500d20194031883f1086210441d842d08ee11ee6a0866288ef02dc0528415065714dc294832b090d09f6644827d08290e7e05a80a51a4a322413ecbb304f90cbe034832912c20e6c4b4432980c6211216cc17305b20cbc19483028697119c4334329865234c2197c52708ba0e5405b80b5014a1054243832d19110b661ca80b7014a019403182d9060610545c58144860701a42ce8b1307362c8216cc529066234c216bcb55073a2da20edc39907362d7a0c3c39b16dd05ce05a834b09ce20f40c3847703b60e6c0b982d716420cbc24442d7873611dc03280630a5211ec0a280b50abd05ce0c381db07360d2c273883d08ee0b5c1a584e7107a061c0ed839f07360e64033806508f605cc5148b0d137a2a7c57280c902fe180c1078245187e0a7c4ec8b3682e70d2c273883d030e076c1cd839f08f601a4033806502e6351c51e8ab913ae2be4064817f0c06083c1228c3f053e27645a541738696139c41e818703b60e6c1cf847b00ce019400f817312fa26644c88d4b041e09144c2865900ca0e6c0338991037a0324059805905ce05b44ba807b02fa2ffc2a68bf11a8615920b9c34b09ce20f40c381db073611ec033801f02e629f45078d4b0192294401b82a1841a06f45ff854f0a8207720b9c34b09ce20f40c381db073611ec3308067003e032c15089ff1a9605fc5228037042201b42a98593035606b41878311152a0c0c17382d902e627940b088fe860702d4059806702da0c0c4f2829f0c3d11ee23c812d16510a860c381db073620f41a582a107a60f64240847b00fe245a150c39505411206122820f0736007c1e9847b11e2245c6a583e70c2623d223dc20f019600cc2fe439f88ee14a216bc5ab1641076e1a584e7107a061c23b806903b616ac58941db907a01a416b8b69030e20f403482d709ce0d2c23d8479145a03240338aa5162a11dc33080b503b62d4c01c839f00da083c334439f80ca01a44e28479145a))) (q (q (ReplayFast.packedGroup 6 0xc7c07d813902220e54031824b090a0df40bf851b108e34c46a4830f046220e401d8165018a163a13cc06700c621fa125c0b5066232220f8c0b7014a0cba003c00706960c7a0f7c07900fe23ea003c2130732044401a831f01f604e4033844504f203240f7800715662a740f8806d095223b44cd41f18732019c54e803501ca15342a785750baa15b430282c106ee0dec1eb83c91559001e064839900b2001c0f882d9049612a457142d997fe0c0a125c059000e00d4072854d0a9e15d42b6860505820ddc1eb84a915e2293c03f853a83e3016400381f115ea08c42d5400782fe03240728c07041e09142a685510aea2fc4302837f06f6001a0f8c17f01920e64072805911da12a45718c07041e09142a685510c7615a42ba837b0c0907be1cc82d903de2444476891c83df0e6403381ef156623b454e41ef82ca01e4064803500b2092c03681ef0aee156c04541ef82fe032401a80e50c1218140f881ef06ee0dec5f742d981ca0b6406480b70166019c47e88f317fe15342ba859908c6246a16cc0c9006a03940b282d90c5612a44cd42d9819200d4072805905b2092c60383038952293a125c16504950b6603c82d884f30e6401a80e500ce016451389fd146e09e44778079018623b44fb82d9837a0b645ff83770b4909e613c88ed13ed09e603389fd006a016410681bd04f20f5c2548a33141a01fc1a485a5180d0b660de820d00f2030c5ff854d0aea2fc429d810b06f202740fc42a58b9e09f630e8c1884570c5c23785fb0ba103ee03180fb0cb222820fac2f30c79042601d807901ca05fc2af80c50aba15642bc800f0aca07d408441ed816e029462c40fb81f6032406580c304260e641ca81ed15a22b34480822b140d07b607d80c90186084c1cc839b072a02dc05281ed0822105413e83d905b22c3213ec8eb08fe242a0f6c0fb019207b450c4279858215cc2cb81dc83db02d4052832d04fd03ee034806701f607b46338a89164a2ffc4768a5883db044407d821307320e5405b80b5014a019c0f68a83180e09f45664225976610520f6c111006a03ec036839503da0e7c47689de83db0e5405b80a503da2c7c10ec3d3082107b610980fb0222019c5478c0715ae2ffc52f8065135603940348d47006a01b41ca805900fe0f9c1a481ed0aee0a9450e860902fe184c0f8856883db01944d58067151e02d405280590a7e07040f781ed158a150c112817f031609e450e8323160903ee0888035072a02dc05280690a9e156c07d8d2f1a8e2c9430f847f081e0f64046890c81f715342ba854f0426044403380650ade187c32c8303134a2a240728c8f15fe167c07d84750b322c8a07dc11100ca2694072856d0ab600d4059801d0cc20b0448480fb09ce057410e4661816600741eb8909011605740b1821d973e27ac193821c8b3f04441098065134a03940338a890a9e15b42a68035072a01640108011163a01fc1a4853b03822964561849906e603ec0ae859f07bd196630f8395016e029461b8063022203dc2f4c065028516660c6842d021515be2a6857504260e641cd811100ca2c3458589a101ca15bc23f86c5142a10b4302456f84260e641a68b0a843b327c0ad42138ade01a410e8213072a0a94589456f8222019410e806301ee050a10ec21d063f0e1c08842c1814a00445f98094845702dc052801105820f6465c421d8272084e0348213142e08742548a0a843b04440348065042625e4072806713f60874059801d180e09142a685a10aea323c50f831f02ba08ac474819702b628141678ce08457044410e821300d2285c18f815d00ca25e407280f700ce27ec603854d0aea323c50f85550b5e2fc4122820f01960e540528011012609cc1878a3100ce01a44fd806300ca15bc4fa822b140a04fc62a85988adf02d40598c8b17cd0c7e034806512f203940338beb13f5084e2f48213063e0874088806900ce019455189c315ce092c603431f842617a410e811100d2019c0328b131546270c0728d31061e0c7c3328c28849703942b742138bd2087408880c901660294034806700ca0074008815d02ca057c55189c3122627bc0bf809302b60b3c32c8c05044e29945638bff037a092c1094659803a02cc0ad82cf00ca01a44e1806715462b9c32c8c07041e30fc2a68b390b42065c6708ac68cb301a400e824504a2092c56d8197157d191e22284888c3f044407b861780ca018c09e45e9872a02dc05285e90829184e2bc80e50c1207bc007460d985a301a2f4c11101ee01940318445027d16ae05a80a5066209e22afc1650abd167e05280110456024a0e0c07d038214fa2cec03b0abf0314045421d822208741c344e7807631aa1c3c0f708390876222821c865300ec038c0c500e108761ca80b7014a10541c34111872a02dc052821d082a044403188a102220ca2242c06310cd0df603188ca86530df4194421d888a0872240c06500c62152088c21d088a0d34088821d00d22c4c09a896088f70a8c301437d826a0872152c47f1a4905ce246849a82230e640b982a5043a0e5405b80a500d20df423d8c67082a019c541842d031a0fb4218805908fe285422880c90c8e167435f81110a1e339c271447b82e60874152839906fa019c09a8943095216744a6437d80ca268409a892a85b311fc50a42a5843a0e5405b80a5054a106416c896d065f) (ReplayFast.packedGroup 6 0x225e14b83528b7b16f431940ef81de13ba449c4c70a021302448c2c905751a4e349845f0d21223e6818c18911b07cc5dc488184de34e243ec2f509010c2603280b306120ae243cc4c30c1d09f613e8b6290ef111420d487186c2106a437c0a9014e0c2a12dc25b06150c4e17b83128a5f34d429748698a66113449948658a66114465d4407880e3132431c4f70a1921862188ca48353124c0d444e589e61392217c42f0c31217e1ad84228bab17542ac485d86962f1431f48598202330242bccd30535214e0a9845a866b0cd41c9484f84ce347a426c0bb081d212e22982cb1745212622f8568908f0b2429147598eb209bc386484581f62b62421c3fd07a1127e246849e9083123466c407189fa01c200dc083003620f241fc29505b9087e174821e907b0b7c1708085052920ee041808505c120de5a2846714410a561498295005d20d624881d49067035420a421f9a0232ac0a9845b07fa087c231483186a20f42417c05d180120b626385229057040422484228cb3040432c48299a6e14ba40bc4c1097a10062008bb0843f02e40cf821e8c3f0a1430f470188a62e8237dc7010df615a23fbc535193d1bee22f86fa8127013404946c583ae187a29fc53f0a1d1ade21a84390ff119f617b8c108cef040421046718a0a1254277466d88721fda1c3c3871a0919a6224841c8ccb069c689466380ae014c2104661851a140c27745478a8e143218bc26b062d19660d8817a8c4f069c313465181a2024a324c4ad03e61c52322c28d0a0a0afa18bc1a1062d190e02780988c8306dc243463f850a0a6231dc14908b118b6172828d05fa0b7a315c0070d0d18a602780948c4f0bdc2b8461f8c52306230ec6270c6d184e1e9841a8c1b14042624609834e28ea302cbd30a1d17be05d830a8b6b0bac66345ab8896106a2d2c1a708dd167e21c8437102d167600386ac8b2f3524251459181b601da2c7c5330a510b4617a8c1917820b422c6c56904fb09f4319457d86d234322b9c2f70ee515c62da8d048adf131c246854a82e7131c0b9456989f234ea2afc3010579152e28084ba8a7f130c30d453b803207a2273c00d02891396316850a89bb131425e84cb1761136e05a802e8957101c226848289530dbc242c1e10941120626b8cec88fb0b1415c4477800e19f2201c0070ca10f5e0d38166873f072c12f822286fb117c5ec437b831e06e21bcc4f908ed0dde1fb8cf68427020410942d7807a02320edc1db05ad0aae0d98cc8839b0734155434d8076157a1a5c2f717910cfe2998b9a865f011468c4005894e0012131c40304c602fa196c1c304010c8e14682ba863f09641034303805200540f442ab8556081216cc1c304090a860248c0a801b30240a34005801a001213cc4d7100509a6282848d0975092e06c827e830f232c0c38b648427018c067826883e301141de8d1883db066466241e789de0d4c0d4c495005d01662798058822312cc50841098932015c0f384d50452145429440fb89b602f426e407189ae14bc31985bd0bda0a9c27284aa800f0c7c00380fb088a01c41ca80b7014a1054032813912f501c62228065000e03ec1098111072a019c084803500e234944c788e30952157c306899680e306a41ca80b7014a1054032806700e2263c1eb84a91396265c1f38349180e06b62a685d5079106a61ca80c9006a019405b80a500ce0084008840f00e2263c4e8837309320a844c1410980c6001c0328445069a2152038c06509020e644dd405996fa14b2003c213022203ec18f8007035207c41ca813900c61114038810903da23144338059019a09e202cc0e500c609e40bf834907ce01fc02c81ac83db0e5409c844500e20424072806300b207b441b824b10550426033806310fe07b4417407181ca019c031803b021201c44314109872a02dc052806300b2042420a8866821300ec03c80e502fe0314084855e849701fc1f3834902fe092c41880cd035b09140d682c18bde0f2213cc4a9112907c601081f1016e0f420f8c0fb095207c2084c55d0ab615e40d6810b013e0ddc08441f183520f5c1ca831f03e2001c031827900f220e213cc1a9072a0c7c0f8800701f604e4031886703520f5c1ca831f03e2001c031883902fe001c08880e50426019c031805902ca03142ce855b035a21fc122889483e30f4c0f841a9863e0d2c0d441c188fa14a20d6c57705b2159a0d4c213000e018c1608895063e03ec088832d10720cbc13c824502721214066817f01ca02cc031801d035a323c151857d0af20cfc2c88c9503520b3c0ae815f02b6217a0d6c063116e010c1a2837d0a3604e4242817f04f203941ca8059115e06b4162832109aa134c24681c103520c0c03188af00f6192468e86410c7e152c32141c1814a00440ae809318be12820d6c17f01ca018c02c8645060606b40d4846506f60c8c44481c10acd0cbe0318007042602dc05a832f07de137c466432f80c6001c1608213112a0c7c07d8111027212141888279048a03340bf80e500c6016445b88af068a010c1bc856703822224197837b80c600740ae815f032e217a1bcc26f0c750cbe0728570865b084c003827900c60b0444a8245063e03ec09c8485019a05fc08880e500b201e401d8165060606ac23285710647018c05b80b307da118c46443038b2216342bc856505b30dec08542c1800e)) (q (ReplayFast.packedGroup 6 0x17da4a6cc49064d07e612281f892930f6464d4947831623824a2c5050585250e54789ab05462c1249fc2651a3d181607b8c130862181249dc45b03da115a262c4ef098a073c49d493d802e2f0a49dc2650562080249ac36d093524be1b6841a91d306644744875925e34cc43a492f925e083c1068a52925f291c1088a7e925b032c0668866925729941f78a70924f070c1c145ad80da08442d648e780aa106a3e5c7cb124e239a2cdc59b0ab6031a3e5c16511cd1e963e582f90f490ad60e182b519c500161f7800492530fd41c848eb8906037c24348e791d6057c473492782c62772036c03700d9042e29b81a11836249c0858419090e327c0f6845a821714dc20540e981d2042a493c1a10a6e306c20c8693091124965d583828d270f4c349489785da05e22d6c5ad04e501b6108806c90c3321c0a24837885210f235dc3a307151abe019806e8d43029c05d84108d270fcc41842d3802a1a4a145c28b05a51a6e0cc815a8d2700ac1b94691805a00ac44b468b950a0a8c57e467f8092126c0f4467b81b60ef420a832f081a0fcc1f046538a661222327c8371685097e2468c168397072c12f82008c9b036461143fb87f60d541c94609890209bc69b45c784ba30e45c6458784ce081a272c4a716310aa627e82a9179111f60c7808301be2fe2217c1cf040910ae0c6842711c10f5e1f68d20864f0f9c1a48380863b0e8c63842fb812a00641e84289806a2e5209ec327063a14a2010ca8b05462c0200ec01d000e1124355401d883a1b0405b80b308c601a4033806508b2194c35d858709f60074341843516ce2adc4ea842b085e19e4652864d027a2e7c304867a803b0084360801d0d7624ac2ce401d89f611640a480f7016601a40338065003a10d45b38ab713aa10ac217847d02ba0f5c0ad82cf1a16139414482510316323c2e382fa88fb019c22c80b300ca0074652815b0c9e0a3423e82c28b0f001c35743d78b0e0f5a329c6c108be001c340892e804319fc42c8021173e1b0433f86bb0ca610c40328063028a144c0038929125d19fe3608653124a194c01086c10cfe21846a7467f8042194c33f8b9f0d7e1b0405b80b300d20194493846312fe10a4517467f90c2194a32bcd3511b1194e01086530d161aec2ce8449016e02cc23186bb0d8219fc034806700ca2d9c55b89d5125a18d42fd846b194a195a345c0210ca619fc36080b5016624d435f850306161a2c17b8007125e111c5808513169519fe36086a10cfe1aea329c0210ca61a4c360867f88be1a6a329c6c10d2619fc22e8459029224ec0d386c108ba13c4285861b0b82117c34885b70ca51a4617a86538ca632ac348493b89e21b0428589398c4617ec237467f8d261b0422f867e92672c1c2538afc85d3054c17482de82cf001c35240218d8200840b38925886210d421c86af88361a941b386ae82cf059c01086938d8213c45dd447d85e6139209ec0b300ca018c00e82c508fa0bf40ad81b1020204f223ec06700ca11f2334c1010cd11a065e886ae8b6f0a1c169416788ba1a043608021000e24bc0b38693050e13c42db89331a1516de059801d08621074492845882cf1b04003892f126a1174340802109e232ac32989390d160a144998d051a1616dc23385890c76059a49cc06700ca0bf423e493588be1b02499c0f70cd11a0601086c10cfe10d405b80b308c6117c340806700d22a9c03289c709ca2c5c15182c50cf11a06360867f08be02dc0598463004210d40338681156e2aec033847707722ac2340c4f112661a042828679085e10ac03289d5089211da499c4a700b110be27282a3085e0caa496c4f10a6214b415184a70d1e141436840218d82001c49686bb1a7a24bc68b80b7004224c61e88456925f117c352492d800e1ab4224892b97a21ad2494c0b7014a01a40318bd108260f12493c45f0d7d2496080815a8d17117c34540018002042a490c44916fd2476033806509da13a415f48fb90f6129c44f489380d2019c032850511f613b41614543891a01a403388928a3f0d1428f42d786d63432109c19f0425031e06382d6855714cc15542818a062de2084c3b30211017e02f828080bb01742a1417181aa05c248dc469199614c248bc445090d244660f850c8c831114320485790ae2362235c1a708d5242e11f823d04ea088a482c081010e0f82480c1db11a1006e1748083010a02b40578c7b003523fe247836509351dd617a877489b702bc26d48fd89da13a415e48fb8a0a130247bc49103be127247aca81041a226a479c45d196e0c52472c28711c923c60808c1a87c70db41f148ef86ca1082476c52b14a90b8e041808505c523a60cf82de91cb0bd4169484d814e2132471c02919392386072810a91bf228c569820f1515236e13282028c0728f44688af913ae180c55c48d985ea0c521edc3cf07b505465808b290a562cb20a7c151029e210e421845a829f115c22c83d102a22eb207ac14f01ea048c0bb48998a0a235c277479385ea1e4a391c03500dd1c663918c310e3121b644c886d149628fa46bc28f11ad0c2603380b5061118be028862e918b06740a24899918a226246bc291005d234e1fb840e8e470bdc17c87229193099c10148c58422082c43d48c1914e2b5c45fc20f151d22ee01780ff08391e5617a879491732c0456983111435226653b8a4b1115) (q (ReplayFast.packedGroup 6 0xefc03b81c3015233e43c18269096214142624849849209544818a0915be3264099894a856b21241248049077e01dc06d8b91132e092412a83bf009201dc06d8b91056a2b72424c3bf172221244ce812515b121261238849056a0494583484980920efc03b80db13a520be4178aef049e2afa417c24304922b221c2c385021d062e0bf818b14411e4603d882e85bb0b9c16e467f8cfe10b42138b3a8cff2cf42148b48877f1e440e183bf109221040e1804900c60b64101811303d202bc656867e90930efc3c881c310920b6446d888102622192440c3bf10920b640e188db0f22219409d841e90cb23f433f4849877e2122425c55f083d0efe03a83bf0f22106a1cfc39f047521263c881c3108301240f4848d0cfd1e960c881b884d3070c13481e88f2301240e1836b03d10e161f783848f1f01240f4478d991202f43bd4789809e07a2235c0ab08d5098e04282628f0f029c05d84148f07264c03b44e596661394547477f88520c9a3bdc0e1082918763008c47064d120630e848083db07b420e4773884a109c4d744bd89d613b425e474b888a24ba38ac44919851b962248bd08dc70d3c20d467b970a19ea370c0d7189d1abe17a82a4862b296c569820b15150a9615283148c93142416646418dc60bd417c86e48c7b030c636452f818a0232128c1a70a5d0936128824d14e918ee0af88d88c6b03cc4bd455f81fa040c017432582fa0c92148c2910abd170e0cf85c2829f00a40a7460187ce29022f6c5370c8115ce0408c4489e3030c35743d7884a0f5a00dc027003512ae29984aa81a305bc06844dd81aa2522084c1c5021112b6175890a87bf140426e414f802a053a00dc01300350e2e5d4838b07bd120e1d18c6288df014c5e64325818a258a074c18501d108761f9821c86370c6c1928528882f105c3d2839b072e22da20bcb6116a20e7445e4313888614cc241426591462ff4590422b84ca081a0ffc449196501663c3878306261e240ff8791086a13d428586230bf6016437081ff0f22142c31185fb062608ac3c4405986261e240ff8791086a01642d2877a8647117c48d41ff90b207fa115c46f034225743a541ff8dc201643bd83130f12069c0ff871504de08aa0ffc1ff0f0d016618987890f0e016421a83230f210166191879106261e243c3845f00b2135c3c7841709e21dfa20bc3230f220c4c3c4878708be13ec5ec43238f0e0c4c3c4845f095a0c8c3bf428b8c760a2a195c417065513c63c6857d0f0507fe1898789086210cc0ff877e88d7029c23141158f0e04543c883130f12113621a860106550c8e42584cd0f19045608a877f08a607fe20d836b0f19045618987870f1210cc5ec8791095a1dec08a86350bf611ac22641158ef60c4c3c48849182227043c782f30ae614041648323022a07fc231871501560fdc137827f15a112b618987890a6a12b431a88490f1e112c4e544ad86261e242198d4c889b216437041fd83fa0752189c63d0f220c4c140877286271c54226863d0f220c4c22e886511021dea226c63d0f220c4c22e84f10a0614043b987870f1e15a426b86330bda11343bf837f0c911136189845d0c7a1e44280878f0ad218cc2f684d701f621043c385030ee613c4226871503e612b43c684cd13b610a45bb49c789f60bd46158d350a61210631e8791062606743bbc4430502302420e463d8626117431e88410eee0bd44e3877a90830c4c22e827d09ae1e3c31e89c70ef615cc14688410f1915262468c1c8627273c29987910f1a13cc29b877b0e2a09bc28686210c4a15242e984e3062630ac26b87730eee1e3c4eac28d1081273e22284830d27106c34984569397140465d49c797661d2a380c4cb0e010b1e26382c6938b135c41349c3879e0d8c1f045a380fa168a30ac47f0c2927063c3877b0eee26f617a8c1093330ee4206494f896a161a1c0c3eb13310a2629b8c9e82f30fb423384250702253c21e417781ce0a22026c179009a05da068c0d10f3f013404a457b8f2a1e7a0a5c03f018a05842bd814a8abf18b466882fd01e2074c1614115822a0a342af49b995720a8c4eb49a1883a0ec4210499b833e118a15dc4ed09d20aea4ccc3470791034e069822719d12656166851b027d264e05482009323070c66f498d83962f8411e4985839e080a1d7c3af097233541c84111869e044212ec0e104b926061d58c688ce30a3c338425d84ba30324bfc0c900dd08561278214909b0f4c426406d819601b21c2c57f0bce0e124bec3a9175125ee0cd811692f3070c66e48dd8302091c2b245c387f2170a3e5c35517051f261a98cda874f0e9c02545c388e2118a2dbc5c30b6d04461d281108f8f10746528cc48f4b2d5c1cc88c68f471f2c46e47998f321e8c17c87c88f330bdc17a87988f371e9417b82f50f351e863d082f90f8d25d60bf8429021d002e005838092e72804435479785ea0bdc3cb479385ee1e4a4b8c0d90097012c03b496b8102020c44b490586da24124b3c081010a149c11e44bb89d613b425d4857850e215a171c28d05c525960428083051a2ed24b1c161035502b605880ad08c50b86042808305ce0b824afc27f04711a6e22d869b08ad25760808cce92ab0b9c4aa821b107d25560178159107912161b8848492a708f4069809492a312440ef8c1c8a5f0bd429788d8821b0394086494f8bba) (ReplayFast.packedGroup 6 0x13b427482bf057a027c46d40998132038a1c2c449083a0e1420d447d86a20c2223bc2ed0cb106be22c83fd127501360d782ed029a013404b889688df011c2c8444f888a3082180c6b70ffd0bfe17f830100d10d8620e841b06c20c22202c4950809101e231819908b5101624983090839100e11b878904750efe473841c873f067c034438586be0c22145c2f916f616fc5e4845d05150cfe07b8c1a862f1e4c3ce879305f21f0a134c63f1a0a075c07b8ccf062e09a200ec2ef003903be6298236800b00140774263800a098a195c00510950c26002855e835300140d442cd800a2fea15ac0050f910976002825c856300144aa42a5800a2262150c00519590a56002883e84e3001423e41e7800a22ea0b3c00511ad04960028294822b001441e40bf800a079a05bc0051a2902d6002856a8167001467240a5800a1baa048c00518ed01c60028c4a80d3001405f4063800a1012017c005005d007e0d389be803b024411e401189a61272003c0e11879001600380050596001c031801c800f00442ce801102ce004427a801d000a007c60d82c501ee001c23b88870d0d019e53988cf041a2ada008c011003901960f980708023019400880050a6e06dc203868880230044162800480cb019422e85ed0009019622780050a6e06dc5f4840701ee17b435a88630c3616cc27b8d0502290046227801080c71144008401f888a0046002806500c606dc0a240058166199c00f8011000a01a405981e9016e0b2405a80a500ce018c13f84cf10e902ce49080b2816f02cc0348505016e132469640b7800a01a405b82c90d3a1b34333826f0a8e13d435c40b780ce01a403282f3128a02cc44984c9051a1a7417a86948167001c35540698166001c05b86ad0cbe1a1c05a80a500ce018c034812504fe21d2092c0070d0e11dc142865f0d3a004400f81d703d218fc2a185b10d5216ec4464069800e1a94002851b000e197c34e80b5014a01a4033806504fe09bc3538543024a1aa20d9c67f136902ce05981b300d2018c22485f4836702cc00284cd059902ce35880b3000a0b34434801c816706cc002812d0166029460d81b8836701940318449020204fc0d9801c84d30bbc048823e8137026c037412583e6262453c842914f902de3248005800a09a405980a500ca018c2248125028a04040dc400584d2113c340827100c60194134844f028a068434e800500ce02dc33c82b905e60a92138c00509ea018c0328269089e05140d0812501ee019c13882b909ea1b942fe82850d1109c634e82f312210016134800500ca018c2248125028a03dc0d086bf000a1a0c34e80b710ae1a3c34c806700ca0ae432282f309021b4205bc69d016a02cc14f82f7061602da010c021134d09a634e8269000a167413886c10c2e001c034806500c60514080843108061a940d3832b12ee10b450b427180ca018c222814484d309c41ad8877016602941344271800e1a9c34e800504e20a840d0806500ce0ae4179859d000e1a9415881250862329a158c007025e24bc35142a180ca018c30b8145088a106408086c1142a069c201427184e2001c35382a1025e10841b686a2854300142ce80070d0e13dc218850b0c3616cc30b80f71a0a11da138c0070d0e1a74032806304e20bcc0a1814508ee03dc0d0857084e3001c352869d05ee02de03280b7133e10a458042698cee06e2002c005123a1984184426584d2295a002c00504ca001c35340b780d2019c03282b0800b09c405a80b306161a7405b80a50a8609fc27082f7000e0012138c2650c5509b6280852084cb099426580b5016e1384052827f04da1a3432e84d70d0a2b62136c69d04ca132c05a80b3061602dc27080a504fe0e5417b800580d2019c0318acb160e2bf444d8a8104de09b4138800484cb0a8405a80b306160992158c68b135d099600382650d0d0a8619f801c84d3129c530426580ce01944a142298cfe26ca0c5c4ed09d6130442784ba824b018c2f4410f888e2dfa077c0ef08dd027e24881c30939027648681651439017602481c3077e01dc05480ab19f201741d78c351081017602483bf00ee01740558c4080bb01240e183bf0f0601dc02e8431015233e413489790835017602e810f00920efc03b81c30f060a7c06d86e1065e244c5b08a2b026632644b0405d821e01241df832f03861e0c03b80a919f209a414f80db0dc2049402e813b146a246464c896880bb01241df8077065e036c4848049077e01dc0548cf903861e0c13486e10182036c14f850509620274087812500f2027c49b8a3901ca0fbc02e82b10315027e03c83bf0dc2070c0248783053e01dc06d80c1065e08a41f7809e845305fc02e80e512b10496035813102660992087c049077e01dc0548cf903861e0c13481250276043c06d89a4824b043c02483bf00ee036c4e6410f80d604940938264813b0efc5c8809d105e012403b80a919f2070c3c1826909620a841148505065e043c1cf42b1856213ba087c28d09dd027602483bf00ee02a467c81c30f0609a414f80db0dc20cbc15a8385013a027e5b88a39123e04cc64c896e813b027c04e829f0852043c2bf85e71a4233745ad4385856a01241df8077015233e40e1878304d20274252829f01b62e4412484c508520e141cb899115c5131615a8049077e070c3c1829f17221b8419788490092))))) (q (q (q (ReplayFast.packedGroup 6 0x15a215cc3db06ae115a157c5330f550a9627c84fb0e710a5622584050836107465286710cc211f449d42918a06261415c428f97520e2c1f0428b83a219fa143cc33066d09de016853a84eb0ecc1dc841a84432cfc2538a98843f186c31285b30b82174c31141fd83e61e2a0fdc4450099044e24a8112830b06143c841f589f60c8a0a5c17d0295075614282870e2d054e008880e829b23a423140f5970a04c4211401b85260e12008c1530022006c24684a1090a03d200dc01106b6004400d814d093e108420d8677035e24ec0998445133204d43b083550c7505360a9801101ff12341b880f586ca3404152401b82a62754008c011057e07d2008c509002207d407a85391702340428480f5002207d40a9801b020223bc206814f0c56167401782a102ce053427781fd017a08840ea84d3055e2c9200dc01b043d03d647881f48037006c07f837106ca17a407a405383f6014a111c649091107d60fa80110ece09d41b5822284eb202c21b87f283eb07d41b580110ece088e25080af0922123c19541f58022143c31285d30c4217e430d85c10b66016440887670fc21be440587f30c460dfc3e7837909160b9c1b883650bfa19fc16d82b083cf167c18040e386121082047c1590bf90046490801080a3014c15d404d8a8e107420d8351035d004607181530a1201342cb836506e2079c0a78d01011e0a94008404d81c607d40288c43009a07f608088ef03f9038e0288153044612343b382770942326c175823d010a12342508505090a038a0fac1f500a1088e02881530a121d9c175827704ea165c2698c9b06e2127447b823d09d2088c0428291054107f6231893083eb17b4336844e81c70d940b384ee80a3054c071848d0ece0bac11f84a11a1201441b282a482270a3c0fe40e383ea0a2c284815309a6165c24e80e309da13a41b881010226343c343428b82a614243b382eb046e0a54175828b047d0b8612382e085170a2c2748010852b134c2cb88f70989038e071849c85170a4417282e3051a1a1c028859683eb0b140a9c1530f6d079e1768b8112ce03fc1b2837101ea086c11b831b052903d609281e7005e106407a40ff894203fc210415380b213dc0a98431070d054e68081f50c56053c15084f70a16186425085fd02a60a2c3e7408f89220a8404784ac86b70dac1ad41f5924207d21adc4c9093d0cae224832a83eb07d41ad83a10f510e1e286861b0b660e1a1d0c4f70a1a186c2d9835b08620df61c3805886b71edc1be81ff05d614242cb83710cfe072c0fa80590e661fcc287861b0b6618fc31085eb0a12165c1ad840d074208441068a89066229ea1bec1f5101a1d3c3b1876109ee0df219eca5b1146084456941f5924207fc22785ed07ee1044070845d036e14dc34782e503ea0cf2347c1ff088a17b422783f70822306c35080a3020603f415087c70bfa128218bc57b062e0dfc3cd468d865e324411c41fb83a607ec077468b843619fa262c4ad098a088a344c8f514a91a1e15084ee815f021404080a3015e257a342c4b11911056e05d815a8d071e5c3d04209817a0822340c8c509cd17be05e85ee8af715ec17c87950f8919fe4a9823687bb14cc29043cb9042117c40e435987960d62043c081010e028c05883dc8cfb310c3bd4679934a2bfc1518a888cdb03841fb84108ccf096468f41db83b6240232fcb6f16b20e74465465d91a228f44918ba513e519661fa84148c072d2c4dc86028c6b18d4590426d8a6a09b22b0c019071d0cee075833a83b7076c2b0464987ee121a322c10b12e518ee5898bd5114118d6450839b162518ae1b88cae8bfb16741a8845a886b08442af41ff886a17f43a581ff0f6d188e472863b182510d60ff87bd0c461ba43d3862b086a1eea315c1a71272143a311c1ff0f6e16942fec1ff0f7d17ee218892e8b5b241465a8c1d01fa040c15045a586da19da0ffc1ff0b4a016427b82850bfa03dc65a87668b4b07fc3b64269810a020467f41ff83fe0164134828509ee10e608285fc84d309a40ff87e909ee016414285fd01ee1c5437f8c1b09ee143431185fb0c322dec40f85ad0b4907fe0ff84f70a1a186c2d98059067e34120ffc80f09ee1f84286861b0b66016468280f704d207fc27b850d0c4617ec37c880d08721692134c4f70c56143430d86250b66174c31a826900b118d647886348b7714242dd463589ee18ac286861916f6203433e880a8c571f840808cb50fd1122e24584a08c530214040823c887318a421c8437100d18a63f684350fdd185e28484d28beb0cbc648823e8bd3134c47b45bb8a722e022d6c5ad0cda20522d6c4370cfa1fea2cec84308b116461378c2a8ae30d8c1ed410581ee32d207fc10501fe0a822b5c20f159500560118014889f14dc227414f8056053a0bdc48f02f50ace15986348abf016c5f244bd819a2372170c0cb0b590ac617082b0852b20ec14a41af92760f4405d8cc5035d0f7620a83dc809b029c02641558a4e08da075c14512f6051c0758144822b13ac68f84bc802b0b9c0158015052a045410c815500d103d617780f4857b0af411b4547927610722a1c4dd084212ee09a841a82f70d8c24d405383a612ea027c04f00a605ea267c0bd072513160548c9a8977080c12c8236896302a405e841286330c6461d44818612306a15fc36b10550af6314823a81c7) (ReplayFast.packedGroup 6 0x2841ca8ba91a210286005814b0232250405089e302c604dc43d8a83008600fa050c0790296002c4a081231316039422a8a8d031a2a24138824103562a14195842d0142030c09b887a835725f40a541a38b3210b42bf85e718e90466544814b07e60ec408c419787aa2a220cac00d074d060e5cc8a8c8297002c20e412f88562ebc1eb411f87a624f208cc3d3018e18544fc409388fe104a036c3d307aa024c54188f90aba156c03c80c50af204644f187cb00d90466005894101ce052a036c455150a01840058941001a2a34195818300da159c47082411316065416640c787e60034063887b07761042063c3f30016250400680c9018e154c2c9811902ba059417d88f882330fcc006841308ca11c40d581831519031e064800b128200d41f9800d00de0e542084093801625041ea834d11f10236072859880db1094216806d151500f61d58a8e801700f4005841a807b002c5458101007a11940068033150a018454484dd11f201e40468a8707ce024c08c887b09e2030c063854d0aa610942148593151a262c1fb8479033a27e4340832513c6020c662806905fe09042568a808233024c0198a851512002c54583b50236068c4c5409380662a14544800b15160e6c068408d951200cc542800b15162e1443d839b15122e1443d810109ba23e40198a8509e2154c2c985d900162a2c01e8465106e10f44c5842502322a3422a89e3064a27e2019c6bb1511002e046803d026621ec04988f900662a2423f847113f22a340058a8707d20d1c08f85f30ac614ba08fc3c9150d002e005811f1751024e006803d020204cc43d80930f3e04bc51f8037151211fc23883d5038227e45468a87046608b4064818307d201fc53b8a75048610d2097c03d001a0404049823503822a22005ca89011a00f423f89f908e22a34099887b01922a141cc803900de002c2a6411f888200f2068cb8510f500fe27880c3190500f6544800d007a047c01f88d308ad00fe0688a83023e2a1c1a3803d001a0e542248a8b02021e7c47c803f06ba175c2ed85dd0aae13c443d83ad02362a143bf898a823f00f4006811e81a300f400680d1023f0fcc20940d1823e0ed443d8395007a00342418a8508322a2c54380d1151a04ae1fb841281a30d242128179018e27e406888f8823f103401ec12f007a2a144388981151d00f6097841b025627e40978a8b07a62a1c1a4803d023621ec1cd817909922a32063c39b032d00f61e98a8707ce0f640f788f9025601840978a8b131610a454789f9131605fc062800d01fa04040a28c5d192228fc53b803d018e15742ac853d0af212f412180e91502047c53a412b825e2a2c20d83d907a623e4543812b023221ec4c58273873610a40cbc94d09e104be097819713f1068e21487f8832f0034099841910f62a0c06481970346196468841a38192065c01c806f0a9e16544c3835d150a0d0c634419780720e541d4806f11662a12084c6bb1509023620c8a8281131544278400d801a2a22036c1271315003606080e101aa037c06d8a7711f227e443d80790066016c0068a91011201b4037863d147e0e540468111117e237c0cb8a851a2213fc24c81090ab6135453a821d04862a1c1f38566832f003454880e114ee036c43d80d511f2022431e88bf00660304037839507b9047e0cb89e282230e741cd8a83151e0444542408d830602345468a8b073a0e6c541831d150903c62ad834c811b060c0c08a8d0b862a02005c00b023e262a006c0db10f6035447c8033018200340468d11011201ba046c08d1516003454180e114ee035447c80ab07522ec45d48343150e0fac1e485f30ac6324a046c0db01aa23e406f89f9001a2a0c43d8033073a25fc044c54f0ab6036c43d80d511f200cc060808c801b038453b824901b621ec02d80d511f200cc03c80df13f2030435d8a8507de142c545839b12fe15342a78555097a15942ad85af150205f40bf89e31316003451f8089034621b4139400d81b6037c0a380f101b6037c05380a3001a0acc15b82b506a60724002450b8d762a141f780e114ee092406d887b00b6035447c807901be27e4060850b0ace156c27f450b81be27e40c18a8d08e211aa27fc41909fb0d344a044f989fe0bdc26b882889db140c44844c9833a0d5a262c5010a3912b60c08564893f0414609421d87a60874206893d05a6346c65f42299686127c45741b3836608a2226c45f0899022e2ea808a873f0fdc1cf44a380fa31fa24fc39b16710cb6280882c854f13f415385bd1791099e24684c70a02205c19680bd04ce2ec42b744958cae26f2248c86f18f1122e06b8b8e890b174c2dc85c50c4511f63ba877887db07840ef802e84af2bb4461820f155107de0de820b0b3609140fb41f9837a166c10581f8847b08f411f825704950f86293827b184e02d411e41db8cbe32340ed43dd896633aa1edcc1d0021002e2ba85dd085a0fb4005859883671dcc0d943a18e1609bc3ab438b817a30e21c3c1cb063e08e21bcc50307b90dae02d8061113d0d6e1f883ef162d0d661fc84e086ab0db4251435199f60a72195ca8507da2a32089c21b02250c8e20d836506110c6e1c48358860313cc5ec428b97560a2a171c44509020d9420d42db98e60fec22b417b82f6124449a417b82f60c2465a42bf8b5a004215cc3cf05710aee22f84691996)) (q (ReplayFast.packedGroup 6 0x32442458183171e010c19b40eb8a6a14940c0841b0932066407585b50a6a1494266872d04da106c5ee8193021a04f4396833905ca068411482f90fa205c439341a1925e1032086c67d0c6903ae29a8525099a14842748bcf01d6139c08682868303064c29a826d179e06043a1402380460b4a0ccc1b7023106060f9800903020bac3b64197871e0e440168208832b10cc0fa41938b6a14d4292826d032613343b541938a6a149413684d10b6a09b44978764831b0f4434d41839922122c1a0418184560c7c19c417d8862060421b817d0862060c400892f0fe5060e5e88ca1101d05f62188bcb01ee079c0c1817d03ae2f440a941838862060640d892f101505f627a817b86a201620bbcc130fa10506137875e81e30a1442e82f71a72082c15340e9925e1eca026c0e9089a2094074804d1a2e200421981f505ea1fa42da876c81d32484026845f01d210cc23485ff0b66127c02c40e9809a03c417a82f9089a117c27d80e90c6214b43ed87af100a0b1c13c40e9809a16cc24f804d01e2113416780e908f903c62fd81f481d31e042da8748809b013407480f0809b05dc0ae804d100205ec21981f505f205043da40f182f605740be87e1009a123426382c701e212720bec10f02f71134409417782ba0b3c0b2c44902c9013622f84fb02ee05ec3f884d70b1a09443fa804d0fad05ee0b8881082ef1bdc379817188660aea026c85908961fdc02640238052008c1b0416597a201320afc92f0021052e249831a828f0b641c341419a020a5202dc0df00b504ae482817a81eb04ec07a4123876e1a3208cc5330223333422882810ca6121c1df8b9d0d01043617584a10bea0cea084c5a5100103e612f80f1898e23fc13340e9834e1252072c2c91089034633181e8818f298456c8b0705c222a2061c38b1901028614c828309dd026e1b685aa8127131c2624091968226dc45a890f167e09cc5a5408991da297203fc6ed111e1b7a038c56b113501b65768aa9139228c459f847b11850186106826480870b945f1404185620d8c15c403f8d260c4a01ec1f3001100ce454820f15b1003e47d88a8801b0bd4183400b89ae1d12004c009001e00f45444009801227e4544800d0016060a006ca89008600cc541804110f600244fc800d073a30dc545400b9512003c0218bb10032002c4a0804110f600244fc803f0e4613c406588f914ee05c463e8650807f00fc54383e900662a0c1a381ac8087003c1fa8a88806700cc0074041801e0654020800b08450106004813713f1003e005841d001227e40918a85001227e44c58043001e10a409b8a8a801f2a1401f8a8706920f9c044803f150e2a144c5806d064e0e541a483e70086002c4a080e500c201fc006810d01d2251c14f89e31502313c51f8041079217c400781bf061a29d2036c03f150e0d241f382c10bbd010e4c58a85007e2a1c005894110f600d4021807100da0c9a038c00b1282262c072803f150e2a141a483e7072a2a240388a8d0b320226160857680e300245cc89f88087010c43d898b150a00244fc842d08522a345458071072a2e64544407195122a1401f8a8700e20f6430088f9011217c2021c00b128221ec4c580e5007e2a1c54283e7001227e45418d110346010c546842903262a2c23a8357151101c600489f908ea00340954043808631d4036c5e30bce12dc2ab809b11c1016e23c88d28013002422e803f08ad002601f8a87151a00241f38a85151201c418e8a8280132a240488a9100da2a2c004811110f6016c5c28a8280b70244548806d151600241ca8397150a0f74547400981222a440048a81030201b45458a8d007e2a1c03f800b12820034050887b006a03244bf805b0a9e091c126855b14ee098c049819911f2278c1138a8902be05dc3178a82814302445488009150201b454681a10016003406380d101420934061826281a301b45468a8900c22a14005831d083d031e546806d0342002c06280cd151223e453b808104ba030e0ce8140814300245408181007e2a1c03f85670ab6024c47c8a8903e22a3a049c00b09f9016e02d80a08123024447c8a8900162504062807115060024540825503022a3401f8a8700fe0c74542806101e2159a048c07115062a340068093072a2a241fb862f09ba0f64048409380122a0412a8181007e2a1c03f800b1282024c43d805b006a0324050c58112fd024e0388a83151a003454483f70c5e13741ec83b501230bbc5c4840e80e301b4005885e801301b40d0800b028e002c4a08a8d001a00245488213012223e4041832901ce278a004c00b128200245418043151a067c0068a8907ee02cc53a81a1049e024c03880830102278c0ba87a311f218e42a24093807e2a1c53a8a8314ee2a3c5fe8a3f19ae16a42f9838080132a240688a8900da2a2c004839b02110026064800b128200d45468a8912fe153c2ad8009192e23e2004c54f0ada15342d085510192002c4a0803500b6067c00683f7016629d4179808109ba02441cf807102ba2a441208a77042a128c10b8cd7001205f407c406d951a003454483f700da10542388a8880db2a241dc8a8e807f052c544897d014223e404989f9001625040b28a8902322a0c021814b018e01b443d8d11007d02860cb8a89012627e4063814a8127052c00680a111f22a241f983d50125028608c814b026e) (ReplayFast.packedGroup 6 0x9c0508129081a03ec26988ff07da038c047807f09ae2dca094cd01029e068433b400d8eda04a422281090252016460c817d101e04ac0ec86c70d9618942e9887117661fa41b08c15001a005c17982b10fa504ae19f853e8253057c40f41278dca1cca084c109024e117c39d4127824e1d0c13e800b05ae27540134127821204a407281270e6e117c18081088253016409387291832186c2d98c0f03ae1b940a9412780b2306430d85b3057e075c14e80f701f232d4392410982121d0c09380978dca142404b41278e22054c0eb8c190c3616cc14e80f718361cba085c4d311fd03e660781d701f20042084c109024e1c1409b81d502521b9408541298d8a05ca084c1ff17660422093c1ff05120422085c71102c61c6a084c0590e7a058c38f40af8db61bbc2c886f0813f33f4057405385ce0a340ef821b106a3344029409b882e0f04072405b8fc61f7404d87dd0fc61f9402d8027012f056c095405b92421f8a013c09702e6009c5c88049026e07fc0f1807705d6342406d805b026204ec20f8499024d016e009849900b604cc2104097812e05cc0138049026e00b419780770156036c1f183d108d6115a04bc173004e012403b80db089e07fa027c28f07ea20ca013c137004e32d40b981d701ee13cc0bd402782fa042c027813702e6009c24c810903fe103404b8b6f027204a41988319146e274457a8b47013e232c23d8ab2813f027c0e5820103c602a417582bc821704dc0b98027093204242068b24821307fc222813702e6009c24c8365009e03941878bb30a6e06dc2f6844f0512306c321822303da340420882e301c22f8c0e183370c8a04745d8865d00da0e6c085886a804f21dc0ff81370a120604247819f05d6126c2698027005a1034072842100b614a409a863b17520e24084419f83022f6c0b941818a1210340b980e5083610840898bab026a071c283863b095e2c9204bc66302e5013e09b8173009e06040ff81b1020225ac477814f07d9013e0ff82ed030205cc09b81b1020211dc02788ef083a025c055840b07a204220c0c5a5026d05ce09b80110a92185c1aa41698cca1b5a09bc1ff0eda04dc0afc44d103504de5d9881e8213115c2398406819b1034327400d983218942e9861916f6186c2e088e505a21abc5758c2b001a062412780cd07e2168a07fc2f70b6216cc5bd85cd11e60d2a07cc15f0c0a32d2078c19f06150396072880101e204dc0b440f181e20396072880281e303c40b4880101fe05ca078c80102d203e40b4804301ca1df407287f90f5a1ff43ec845f01e21cb2072c169021216d407241098e5a068c08480e5094a05a402c86f50fb606043e6828d0e5a182417982dd03a613b2084c1090fe5068e3d7806505ee1f6a072c1a30e5a05a426b830f094a09bc304827b05ee03943a641a38eaa010c0b4418190fa121431b4089811229820b4c801100a306430d85b30fe632d407b8169030106861b283ec83331114497805b002e086c0ef867e831b016460787ce82b70284269407997b6238c03c815b0b3905e60d9816b04422d3a01ec747007a1f020b5c8090f0a05ac2dc8625103224bc218850f0896209a0b5c819196a03dc14e816983ae16b20b1c28509ee187c0eb8439002104de2638501177904be5a684671445049e0be8b6e8227340407140e991e214e2073c1df0225028602c848d0a0a306430d85b307b6075c050401f803e157a02fc01f00bd02de00f8564813b007c0f5408d9616126452c408b89b6080a042c2d901d1016e191841c808f17bc4cd40318c260f4200cc0b9022d004e00980db1649004e197890d00ee012c0238b1112b6004c5978019163202142ae8031165604dc1a68a1c80630d141cb812f02f226ac0908a1c803301dc00c8b831649004e197804b00ee0064023801312b62c44486809d02c604dc09089ed165626ac22a8b1f18de2c641cb84290c39004e03b8019011a004c5d88b18802701dc0258b110062004c00b832f121a0d14592805b143a031405b89ed08aa2c7c1f3808b079102de197890d00ee005c009804712b62c9402d8a1d01ce0ca202dc13706c2016a046c3f7164902162f0857907ae2cac093808d135501f60c1878e80f7098404280b710c101e65ed88e3031900fe2818846803f007c01f850d09e6007a01fc6c90c36161403d8079007e19540b580f7196a1aca01fc5a50d65007e0cc803f0cde00fc32d807d007e068433981690b12174400f41a18da614cc01f828108a219ac32d826f007e1b4c27c86cf012619d203ec1a10c9600fe0d181a1007e195403d807d035605a42c185bf05aa1a5a01fc19903461b4c03d807d0d2e1a7c36182d505ea171435e863709f614c422e8443007d06ae0cc869e8347066434f86d303420b9c2c781a30caa1b0c0d381690b16181c23641a38da60b9c2c786c308be1af20d0c8590da5066636980438896010a0c9c4b51191061e25381f882ef05dc02c4183985e08fa0c0c29d00b10186030800e82e320942d28812827b070c3c4410d88ce29b2075c3a518dd03a60e5831f046d031e0c38bdd0cbd010e16581930a6a14945e780430332031c26687af125e03a40b887b0818f106c02185350a4213a42758525179e2e4c1b387b48087064c26b841b04da14d42928bcf061e060424c804301d607cc032800905e6253c18f80c68087))) (q (q (ReplayFast.packedGroup 6 0xf7c00641df8c1a00320eec54b0019076e021837a83b3163c00641d7895600320eac04318490746155800c839b2f5c00641c9976e00320e3cba10019070e02182f08383149400641bf8a3a00320dcc517001906de299800c8363144c00641af8a2200320d6c503001906ae280800c834b111c00641a380861f7a0d0c0430609067e02181b88333010c13f4195898e00320c9c4cb00190636021827a830f133400641858a360032087c523001903b6290800c81cf010c384406b8a320032002c00d070609dc67e81c90a521444002403780860034076803700d604dc0138453078e0f1402a834f030a149c288827b0dca043c08080fd124a039a0c2c00d00860e2c5d3414180861242076c03701da2bd2039c2c9001900de0068137004e00dc164800d099a009c289812d00e627f40648925030d01ce00684cb004e144c2174037806e01cc00684cb099a06040fe877080e700dc10680ed10f2003427184cb099a01e201bc00d0996133407680370e26130c30784e309ae1d0201bc0370a82153c0394037837a00dc0ee40ed801a043c37280ed041e1cc2076c13701da00340878027124e2acc289892481db00340658137024e08445378a430996074c524824301da00b41af814081db003426580270a26111c1df841b085e073c04583a5053e0ab40c980ed130624ac0c289e0830f0034013811d0996144c223841b085e0e945218aaf1546263c01b84290119022e0e7808a830300341648026828300340358027042229bc521851b0a26132c10181cd013602f419a4137801a25b4013851b0839011e021804680b7010c02d4123804e083409888ca811b01bc2e5808e804f2c940068027099a1c0407d8079164d01ce01b8072804f0034225800d00860234280832d0a42149c091832f004e08f40068043011a0cb428082af164209ec3b4813715a1009e01381e482472c8445080c701c62c2c0848b12811b2c84046812303022282091c043011a0504004818714b2048c14f8391071e02ec2f7802b022e19e20c3c08d072202ac6274141801a0ebc01f819682470cbc484812301b207dc5684123811a158403b408d96422c4c07188a1065e2c8407188a1015e2c2c484804b00862c945858c9115a2315c2688b27011a12640c3800903a6048c0a0800a8303031c5ee8b0a82fb00b40bdc12504360b720b9c41b06ca24bc1df841d03be06bc173868a821331c40844171889600320b1c8590019057e221800c82bb2f7420d415b96d62ddc07188d482b30f3422b40438086003205cc207040a02e4014811682af26b45988427165901960b587b900ca1cd20a9c52b15a9053e428889f001e052e214816a81cb052c07288ad018e2cea072c0af01ca22c20a5cb371156038c59a413b91362c0407180c715fa2f7457d4139913629541088aca826f02141d041338db21cac39e87210c4e1c4a095c131009904a6006851d0a020132085c00d08b624bc10e841a82132ea422b410591462c340728b1481f302e45e3401d8b6a1404294858f04d2145c28a836103a22eac338812302aa0074613860b09cd03ae20181c302a9013e027840c81d32c4c07188a081cf18a4145802e80e70e54039406f872a01ba04bc395012d023e1ca808e81cb0e6407240e387360392063c39d01c902be1cb80e481430dfc072408588660392029c0e700a500c61f9803080ff0d3c075407d969610a44db405180b60bdc38e404d818e0392020c3c3022500f602c85b70fa10036026803d010a00340288041138e09bc03e4051815e01fc050803d00a2328c0748538801b02bc03f80a100a2003407180e985ce0662071c45d08b205240068059007a021402082f5015e02842db810503f502be03f82ef007a03a4294400d801a0f2a050c00d1049025e006843a811f003421f4085801a1faa028c00d0da90136006881c808300343ea403d801a05c4381800d1026013441280410f8201fc1758529170e20843a3803d06420ccc0288827138a03ec04281f314062af40d284d3156a0e541b4867b07562a84442851f155501462be848d0952014201ec00d009a2094409807f05d62e1c410803d091a12a42be881d01ca06541798051856215c41b189c302960354112403d801a01fc1758827010a00f2020c07f009a18b40ab8cd104360bf41758b87058a01040f084a906de3514028404d801a05c400687d50e06023c410804d1039023e5d9807f801a1dba03ec00d0e8d01e626b8822804f0cbc5c8807c802309bc3ae400d801a009c050801102ba01fa008c027012e0034284801119a218b40ac82bf1a02198c0e2802f070a042a008cc190c3616cc006807901c6004203cc00d057e00340478078804f00344908026812f03e404b87e7089a016a04bc50900b2025c07c8539183216ec05786fd043e328c3e840af81f207fc60c86250ba604244df800d012e16ec30c8b7b034e02bc4ea86fa802300440eb818c812f1d9c0ff80970019044e0ed80e481f3003408980f903fe025c3b340f98226306430d85b3001a0a2407c875282272ecc006811303fe04a404b87ce8253306430d85b3001a03e607c8058822700340ff89d500a62594171407f80fe023c00640e38dca009c1b6895101420b6c08983cf18b5023e3728097004d01fe680800d00221d9c0ef82e3001a248400680110ece077c0eb8d010a12) (ReplayFast.packedGroup 6 0x360d580ed0a4e071c1138021009a003401080270f0e0d5c026852700ae0f6411f808b01c6229403f888a81172b3c03f8b1680af1034013400d84ee015c1b9800d03c9008601081ab038e03b40c9852701162b4c0138787081a19ec0278357020a2ca4006807e811700840e3819300b901e606c8b91065e08f2024c8df05b20cf2010c04916520084590406d830e01e2010c46b01f206640568357073e02940ce88b9043e081c01081e68093012402e80270dca086a02ec225004d012607d806d02d6022c22e804900ba0cf4308815080bb01b40b5804903a6022c569801100ba08e40aa8045011e0702024c08b11be0c540248b2b011f2e74590408b88be1cfa036c0fb00d901fe123845f026501b626b8b2c805b0814103802d099d017e0db848680a703e465e404d809a227c0638b08809b02bc071889c807f1e1c1ab841507e6115a018c0d7036e0724076848b189e32a2014c8af1672038c5a14025845a2bfa00ec01d01b61074011c0f70005007600e802d004a005c029812505d2005c012802900be0a840188053003a00b40bd803f024a008c02684ef03620462026c92f0099017e03f84d10061014e018807f09a207a400b802500520a840f1801c809b103404c403f80fe00c400e8025002e13440c6805303d205f2018c03f11ee063403f80ab01521384016838d00460304053808b009a035420681b711d6013420681f1035a03c4100815b040e00c4301806d0122038c1f7886b10b6220c214805e811724bc01fc07f005a044c01180ab014e24f4026808f07a6118c22b401d80fe007405580a909c2013407081eb005a0e340538029007e045c103809f08c605e4116824b04ad007600b802d004a00740b381ad00fe029c014809b040207ac04582c2813701fc04d892f09a1026e00b802d004a00740b381ad015601fc1c68029081a026c343893c811f10240f7401d814e02ac016807f071a008c014809f011e045c231813f013a03dc00e408f811e027c2068029014e008c08b8145027e06e44a885290202070a04fc0a7004600b40f784090f8e1672047c4d100ff00940148017035206ac05580a9005a073c26f81e0804700b40558bb10046037c06b80ab0152137c0148025002e01340d481dc8047008c49781b501be035c04d80ab0b9220c422b40238046134202ac22d0275008e05580a90052009400b81ab035219c468f84df03bd000e0138137025a000c002c1b70c8d000e09b807f00aa00740138005026204d404781290362000c03980b1032a008c01b8769013e328c05f8297034208540e78a93115e083453140b1800a009c09b8131026a01fc02a808f025206c4268810101fa125c1b28529005f00bc277409d834208540d98064805f3404017812502e6070a03fc027097604da00ec01d000a009c09b8131026a023c094841b004e06c409b812d000a04c401b807f10e627dc08680e318e2299203fc137000a021402d80270362000c09680730262027405880e3042201fc57384b9032d02c6433889504160c4443f893f115d027609b8005010a016c08080270362000c096811d00e604c4135866700fe2154433887f034e1b9c36e8d050546319203fc0e3041a27f4551846700fe2ac200ec027000a04dc0988135011e04a40d8800300e6231c00e8b57006e29ac108820d15e6199c55740378932249200ec027026e04d46584003804e001409b8131026a04b4047812903620164080811d00e600740498003092e13bc141829b177e00da00ec1370202009c039812d026a07bc00e403783de173c319803719461c34383816901cd00de152815d03de08b40d080b11362288401b85308007001401381370262023c08e812d0252045401381310136134425284b3097202f445b8a2716b626ec54e817f0192094c26c809d0006007a05ec027026202f4091886710fe23340bf825309b2049c04e892d018a225441c80d30bca2222093c1bb037a0e0c4394123818e00e451a8aaf16e205fc064825309b2007a08ac0270262026c049815c817b215406389cc816306845b0824b1685023e0028137004e01ac0dc81af004e01cc098810301fa04ac4658b6f01c6031c5b28b59069e30d420080b1017a045405f4005800a049a01bc42708ce1cd2002c037026e0604126808f10aa093c0028866811f04740134005834a21fc047800507f607cc1ff8456800b21fc4908027032607340918527000a21ca0f9cbf50835023e46388bd078a10a40c9808f02d617dc0f9857512e9093e0968026849b04dc09880268303009c09b8131006e009c46581b103260604217404380861e92078c04301e104ce0218758803b010c099400d803a0032028c04300a103be02180ee813f010c04f401180860042125c043062d00fe01f800c848f010c1d040938126003208cc11900190446088800c8187010c061424380862652120c04304b508f602183e0846f099c006423580860e2a116c0430e3108a60218c26844f0cb4006422580861e32110c3790019087e148800c843b010c134421b80861a1210bc0430bdd085602186828427010c2bd420980861902101c313001908063bb800c83ff010c3cc41fd80861e6a0fdc043049507e6021875a83ef010c32641f58086171a0f8cbbd001907be329800c83d7010c63041e9808621ba0f3c0430f4d078e330800c83c3)) (q (ReplayFast.packedGroup 6 0x4c48b848901fe11740188d05055203dc0838032802720540b882f7002605c40f4800d08d6033201ac17106c1001e09580068067090c003403181ea001a017c543000d00b608e8006805704c400340278372001a012c1b1000d008e0d7800680430614003401f80d6001a00ec12d000d005600a8006802301cc003400f82e2106c003800f06e20d940088497037206c40b8841d0a5203f4080802e803705c40f782230822340400e84808033001c0b88014801f001c00881b9001e05c4039875103f21da407f837c802b04b420e4011802205c420e841b1a02042400a8019081a003401f4019800e05c420d810301fa04c40398129025606bc0c580be802b001c0b8841d1a0204b40db81ef04460054208801d05c61db200ac171125e1db2009c41d007e008a007c00f002324843b6400f801e11942068003001703dc005400f800e058c232817100e61b94006800f03b6020c5fb8361002e01dc09f80f700062e5c0ac8414801f1b940b8800b01ee042c001400d8dca05c4045400b82e21072003c171000d002629381cb01d609645f080ee800f009c004800703920ecc68340078012001c01383b30835001e0108009005a009c0e0810f0a4e13ac0d6800700160dd4212800d165e0fdc023835700a605340ce804a801b001c010800b084a10a408781ad005a081c05c80f91351002e004800f001600b401383f503e5001e0078007048e2b5a004c00f00120032007c007031900260078007031a00b40048013002a0284008870e802b001c123401380ae2b4a004c007004e063401689290012091c5674009804e00b44948b17162a002421389a317ee1162007c02708f20462003c007035a00240768527043a003c1c28163002e0a2a007c0070dca0022005c6e500250026110805d0019001e0038009006200540058bf70066003c05d83e5046a302408b80f31a460064116889b13d22b2c4ab8245019600d400f818916060fdc012401990da23040c38302801f00cc0058015000e00b400d800f045207d408b802b0726006404780090d1201840fe40198016003c114801509ce07545fb822f00921162007c01b0066002c00a8031000e00b401d886d007223041c98187001e0c0c00c84e0807703ec047400f801201c400781fc803700cc0058bf700620b9c41d801b05bd00ce0058bf7002a085c0f482b3034201ec5da400b802a002c10b81e903420b9c0a08087028a02cc0a18045008605bc11d400b801600b407d400b805a002c01981f280732304436818704ed00ce0058015015602ec0198163009900ce1ff83f50405002e00a8007001200b401d803900660544005814e806700cc05d80ab000e00b4018804b002a0ff40228853009b067c273404585ce0762019c007005a00c402582e71076005401981b701da13ac16e82df043201140318069036a1222022c18f028900ce01c8007005a002401d80150042053c00585c90289002e0058033041e054a01cc007005a00c40258009007600541148235008a02d416e84eb01da06dc0108463029e002c087820d030e022411880388017002c0ab8050808b08a406e84e6807308d411480b505ba13ac14980ed01a208f200ac031005a001c01c8229046a07d406c8241016a011400a804d00960b74275829301da043c11e81870f1d013601c8235005a07ca025c009007607f404d84e48077267c4998afd02962c0200ac0450072036411a8229016a0904003800902362fdc090811702ea1e8c00a82091582284c4ab8907018a00ec2d3404580621b94018803901b2011411a81fb046601240258cf5004d012e0e881d7012901260ec80f8807300c401c83bd004d00e601c80310382149c11f80cf008a1b940b18094807300c437280390382149c684803100ea01240e28384809307042938163057900e601883b7083500c60168039009200340db81c909a200c4088404980f22e444b880ed038213a425084d0807300b401c802709a2012449780c2809300b40138929009a01fc0db803909a22e0426e8499000e21b411f82e70342015201cc1c900fd00b60d581c7032603b40db805d00dd001e00380390396024401681ab044e03b409e8154805b001c01c809103960204102822b05b200b42c380b9002e05540be81c1011e0264025804900da2c0204dc18703fd02660478acf14ae2bf4108889f00db07fc0c3832e8097023c0258099027201b4197409989ae07f2025cb07009626b2047c00b011d00e60038039012308a411a85728073001c04881ad01da149c0878221007203aa048c1ad021e08840e980d303260032003c091035a0884076810f0042149c10e809903a6064c25c800d045208d40fb800701d1026610e823b045208d400380268123072c0a381ab044e03b4293898d01d5023e1168b06810f06440cd8144809b01340824079846a01e2037c1ab038e064c07681b70019015e05780e3004e2b345c2888a809710a41094039830e0032007c0090066003c2538d2880270034567802716320ddc58b804b002612c41ac8b1b04920d6c1de83b306d6227c58480cb08c200e2025c193038d00e601c80b70a9a01ba006c00d00ad004e397826f03450036006804b010e009c0098b9d002e0d82025c04b0117028c00e8360801b003403fc027004224a4206804d06da134458c80e3114d0036006804f004d) (q (ReplayFast.packedGroup 4 0x2c0af8c1b002e007c237801b116a2d2c0718b3e80270014005c00b00b61ee402c800900260192000c00b1242000400a8005102900560d28014800306840058275034a268420d802d003a0ed45a589b7116a288c04b80c902fe17dc04685750001002e0d0800b004e00840d28023005a1072011c6e5034a008c1d583770365008e0d2841b074600c2010c00b034200840b8802280670fdc1ab884d080d008e00481bf035610740ae8022806301f459f40218042106c010802500121a442948d01083a058c18480fd03861a6c0b9811e804f068400c801710ee009c00dc15f004a0ecc348805f11e207b40af80090216006a013c15f1836008e59f802d00f9007e23780e4802f057c35d841a801b057c00a400b803200140d0800b02e2001422c841d029203dc006400b88ba13ec29886310b66002c0bb400d8c9e00f2004c527001208740074009801e00241c2801700121b9429380230cd20a2a004c0110a4e009c011801f001e08740068033080a00c400486e3102d00360068027003e001c20e40318a4e0044007821d004e008c00f8033080a0024260400d8a4e0044007821d004e06dc00f8031044a1034027892f006a21c40068009030610541ec83f9097e0102019c0271242354447f82368027073414282f7003206ac0b881bf0126) (ReplayFast.packedGroup 3 0x80091946003a000c011003200040b18164800305c40048003037e06ac20e80070012000c0df81ab02ba106c0008465034200cc0028213049602145b44005825e2d2a001c41b0006000423281a100121074084802b005200cc294845908ae21340b6400388360094000846504260214680841d0d2203dc0158037045a0c240e780050066000a002c00108be019a000c001042a057c0058005001a006c20d400d800208540058005001a057c02f8017001206fc0d5824b146223c4017820903da24540b089f0801b000449081fe8017000400682148003006400081a10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19145 : (runProg 6 (evenMask 217) (s19145,get4 s19145 0) p19145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z7421 u52 52),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2022 71),Z3760⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6814,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7588 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2500,(R Z4294 u90 90)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z6982 u28 28),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1591,(R Z7737 u28 28),Z1591,Z1591⟩,(R u121 Z3046 121),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7208,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1787,Z3446,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5848 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u117 117),(R Z7456 u40 40),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3862⟩,⟨⟨(R u7 Z317 7),(R (R Z6843 u28 28) u40 40),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,Z7611,Z1355,Z1355⟩,(R (R Z2611 u118 118) u122 122),Z4462⟩,⟨⟨(R u76 Z577 76),Z7031,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1639,(R (R Z7759 u28 28) u40 40),Z1639,Z1639⟩,(R Z3120 u122 122),(R (R Z5096 u50 50) u84 84)⟩,⟨⟨Z758,(R Z7249 u28 28),Z758,Z758⟩,(R (R Z1844 u40 40) u52 52),Z3517,Z5436⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6738 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z7494,Z1129,Z1129⟩,(R u106 Z2279 106),Z3915⟩,⟨⟨Z334,Z6866,Z334,Z334⟩,⟨Z1392,(R Z7643 u28 28),Z1392,Z1392⟩,Z2663,(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R u76 Z595 76),(R Z7097 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1658,(R Z7785 u52 52),Z1658,Z1658⟩,Z3321,(R (R Z5178 u50 50) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7272,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1866,Z3591,(R (R Z5504 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6779,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z7530 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2411 63),(R (R Z4146 u38 38) u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z6896 u40 40),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1497 u125 125),Z7705,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨Z654,(R Z7153 u40 40),Z654,Z654⟩,⟨(R u106 Z1743 106),(R Z7823 u40 40),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z3378,(R (R Z5247 u22 22) u38 38)⟩,⟨⟨Z909,(R Z7315 u40 40),Z909,Z909⟩,(R (R Z1975 u110 110) u118 118),Z3645,(R (R (R Z5604 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5720 u38 38) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z7435,Z969,Z969⟩,Z2071,Z3787⟩,⟨⟨(R Z268 u22 22),(R Z6824 u40 40),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u57 Z1245 57),(R (R Z7592 u28 28) u40 40),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2506 u110 110),(R Z4326 u38 38)⟩,⟨⟨(R Z514 u12 12),(R (R Z6996 u28 28) u40 40),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1603 u127 127),(R Z7741 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z3071,(R (R Z5060 u22 22) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7216,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1803,Z3456,(R (R (R Z5399 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6714,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z7464,Z1107,Z1107⟩,Z2198,Z3868⟩,⟨⟨(R u71 Z321 71),(R Z6847 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z7616 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2634 u52 52),Z4494⟩,⟨⟨(R u76 Z582 76),Z7042,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1643,(R Z7763 u28 28),Z1643,Z1643⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z5109 u50 50) u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z7254 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1849,Z3525,(R Z5445 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z7507 u40 40),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u106 (R u76 Z2283 76) 106),Z3967⟩,⟨⟨(R u7 Z339 7),(R Z6875 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1430 76),Z7672,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2695,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨Z599,Z7103,Z599,Z599⟩,⟨(R u1 Z1672 1),Z7791,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3335,(R (R Z5196 u22 22) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z7276 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1893 u38 38) u45 45),Z3611,(R Z5515 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z7550 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z4182 u84 84)⟩,⟨⟨(R u1 Z398 1),Z6925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),Z7714,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2955 121),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7163 u40 40),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R Z7828 u52 52),Z1750,Z1750⟩,Z3385,(R (R Z5292 u22 22) u50 50)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7353 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1992 7),Z3653,(R (R (R Z5639 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R Z7442 u52 52),Z982,Z982⟩,(R Z2079 u120 120),Z3829⟩,⟨⟨Z293,Z6832,Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z7596 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2542 121),(R Z4386 u107 107)⟩,⟨⟨Z519,(R Z7011 u40 40),Z519,Z519⟩,⟨Z1614,(R (R Z7746 u28 28) u52 52),Z1614,Z1614⟩,Z3104,(R (R (R Z5077 u38 38) u84 84) u90 90)⟩,⟨⟨(R u71 Z739 71),Z7223,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1816 u107 107),Z3471,(R (R (R Z5413 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z35,Z6720,Z35,Z35⟩,⟨Z1114,(R Z7472 u52 52),Z1114,Z1114⟩,Z2242,Z3882⟩,⟨⟨(R u71 Z326 71),Z6852,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,(R Z7624 u40 40),Z1378,Z1378⟩,Z2643,(R (R Z4530 u38 38) u50 50)⟩,⟨⟨(R u76 Z586 76),Z7049,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1650,(R Z7767 u28 28),Z1650,Z1650⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5142 u38 38) u50 50) u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z7260 u40 40),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1855,Z3563,(R (R Z5455 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6754 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z7518,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2287 76),Z4074⟩,⟨⟨(R u71 Z362 71),(R Z6879 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7692 u28 28) u40 40),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2715 u84 84) u120 120),Z4702⟩,⟨⟨(R u109 Z632 109),Z7122,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1692 65),(R Z7798 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3353,(R (R Z5216 u22 22) u50 50)⟩,⟨⟨(R u65 Z854 65),(R (R Z7285 u40 40) u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1920 u117 117),Z3618,(R (R Z5568 u53 53) u117 117)⟩⟩,⟨⟨⟨Z164,Z6800,Z164,Z164⟩,⟨(R u56 Z1202 56),(R Z7560 u40 40),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2485,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨(R u65 Z424 65),Z6942,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1547 u90 90),(R Z7718 u40 40),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z3018,(R (R Z4987 u53 53) u117 117)⟩,⟨⟨Z692,(R Z7168 u52 52),Z692,Z692⟩,⟨(R u106 Z1758 106),(R Z7845 u40 40),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3415,(R (R Z5321 u50 50) u90 90)⟩,⟨⟨Z922,(R Z7381 u52 52),Z922,Z922⟩,(R u7 Z1997 7),Z3665,(R Z5658 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5802 u50 50) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R (R Z7448 u28 28) u40 40),Z1051,Z1051⟩,(R u106 Z2177 106),Z3858⟩,⟨⟨Z298,(R Z6837 u52 52),Z298,Z298⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7603 u52 52),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2602,Z4414⟩,⟨⟨(R u76 Z573 76),(R Z7027 u40 40),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1633,(R (R Z7752 u28 28) u52 52),Z1633,Z1633⟩,Z3116,(R Z5089 u84 84)⟩,⟨⟨(R u71 Z746 71),Z7244,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1822,Z3498,(R Z5425 u50 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6726 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u118 118),(R Z7482 u40 40),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2259,Z3898⟩,⟨⟨(R u71 Z330 71),Z6860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z7628 u52 52),Z1388,Z1388⟩,Z2649,(R (R Z4598 u50 50) u107 107)⟩,⟨⟨(R u76 Z591 76),Z7082,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1654,(R Z7777 u40 40),Z1654,Z1654⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5160 u84 84) u107 107)⟩,⟨⟨Z808,Z7265,Z808,Z808⟩,Z1861,Z3570,(R Z5474 u107 107)⟩⟩,⟨⟨⟨Z88,Z6761,Z88,Z88⟩,⟨(R u71 Z1161 71),(R (R Z7526 u28 28) u40 40),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z4122 u22 22) u84 84)⟩,⟨⟨(R u71 Z366 71),Z6888,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1476,(R Z7696 u28 28),Z1476,Z1476⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z4915 u50 50) u84 84)⟩,⟨⟨(R u109 Z644 109),(R (R Z7132 u28 28) u40 40),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1706 u105 105),(R (R Z7810 u40 40) u52 52),(R Z1706 u105 105),(R Z1706 u105 105)⟩,Z3372,(R Z5240 u22 22)⟩,⟨⟨Z866,(R Z7290 u52 52),Z866,Z866⟩,Z1963,Z3633,Z5593⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6807,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),Z7581,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2489,(R Z4254 u90 90)⟩,⟨⟨(R Z461 u12 12),(R Z6961 u28 28),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u63 Z1566 63),(R Z7728 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨(R Z702 u110 110),Z7195,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1768,Z3425,(R Z5340 u90 90)⟩,⟨⟨Z940,(R Z7413 u28 28),Z940,Z940⟩,(R u71 Z2013 71),Z3729,(R (R (R Z5676 u53 53) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5698 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z7422,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2023 71),Z3762⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6816 u52 52),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z7589 u28 28),Z1235,Z1235⟩,(R Z2501 u110 110),(R Z4306 u90 90)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z6983,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1600,(R Z7738 u28 28),Z1600,Z1600⟩,(R u121 Z3048 121),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z7210 u40 40),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1788,Z3451,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),(R Z7459 u52 52),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3863⟩,⟨⟨(R u71 Z318 71),(R Z6844 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z7613 u40 40),Z1358,Z1358⟩,(R (R Z2612 u118 118) u122 122),(R Z4470 u38 38)⟩,⟨⟨(R u76 Z579 76),(R Z7032 u52 52),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1640,(R (R Z7760 u28 28) u40 40),Z1640,Z1640⟩,(R Z3121 u122 122),(R Z5102 u84 84)⟩,⟨⟨Z761,(R Z7250 u28 28),Z761,Z761⟩,Z1845,Z3519,(R Z5437 u50 50)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z7496 u40 40),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u106 Z2280 106),Z3919⟩,⟨⟨(R u7 Z335 7),(R Z6867 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R (R Z7647 u28 28) u40 40),Z1393,Z1393⟩,Z2664,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨(R u76 Z596 76),Z7099,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R Z7787 u40 40),Z1659,Z1659⟩,Z3324,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z7273 u40 40),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1868,Z3593,Z5509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z7534 u40 40),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z386,(R Z6912 u40 40),Z386,Z386⟩,⟨(R Z1498 u125 125),(R Z7707 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z4952⟩,⟨⟨Z657,Z7154,Z657,Z657⟩,⟨Z1744,(R Z7824 u40 40),Z1744,Z1744⟩,Z3380,(R (R (R Z5259 u22 22) u38 38) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7322 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z1976 u110 110) u118 118),Z3647,(R (R Z5619 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z7437,Z971,Z971⟩,Z2074,Z3789⟩,⟨⟨(R Z269 u38 38),(R Z6829 u28 28),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1248 57),(R Z7593 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2507,(R Z4334 u107 107)⟩,⟨⟨(R Z515 u12 12),(R Z6997 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z7743 u28 28) u40 40),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5064 u22 22) u84 84) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7217 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1813 u107 107),Z3458,(R (R Z5403 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z7469 u40 40),Z1108,Z1108⟩,Z2204,Z3875⟩,⟨⟨(R u71 Z322 71),Z6848,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z7617,Z1369,Z1369⟩,(R Z2635 u52 52),(R (R Z4498 u53 53) u117 117)⟩,⟨⟨(R u76 Z583 76),Z7045,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1644,(R (R Z7764 u28 28) u52 52),Z1644,Z1644⟩,(R u63 Z3231 63),(R (R Z5121 u50 50) u84 84)⟩,⟨⟨(R Z780 u12 12),(R (R Z7255 u28 28) u52 52),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1850,Z3545,Z5447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z7512 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u106 (R u76 Z2284 76) 106),(R Z4055 u22 22)⟩,⟨⟨(R u7 Z340 7),(R (R Z6876 u40 40) u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1439 76),(R Z7688 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2700,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩,⟨⟨(R Z621 u45 45),Z7119,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1674 1),(R Z7792 u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3341,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z7278 u40 40),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1898,Z3613,Z5516⟩⟩,⟨⟨⟨Z141,(R Z6791 u52 52),Z141,Z141⟩,⟨Z1182,(R Z7557 u40 40),Z1182,Z1182⟩,(R (R Z2477 u46 46) u64 64),(R Z4195 u22 22)⟩,⟨⟨(R u65 Z415 65),(R Z6936 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),Z7715,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2957 121),Z4966⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7164 u40 40),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u106 Z1752 106),(R Z7832 u52 52),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z3386,(R (R Z5298 u22 22) u50 50)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7357 u28 28) u40 40),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1993 7),Z3656,(R (R Z5648 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R Z7444 u28 28),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2080 u120 120),Z3830⟩,⟨⟨Z294,Z6833,Z294,Z294⟩,⟨(R u121 Z1279 121),(R Z7600 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2547 121),Z4394⟩,⟨⟨(R u76 Z522 76),(R Z7017 u40 40),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7749 u28 28) u40 40),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3106,(R (R (R Z5082 u50 50) u84 84) u90 90)⟩,⟨⟨(R u71 Z740 71),Z7224,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1817 u107 107),Z3472,Z5419⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6721 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R Z7474 u40 40),Z1116,Z1116⟩,Z2247,Z3883⟩,⟨⟨(R u71 Z327 71),Z6853,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,(R (R Z7625 u40 40) u52 52),Z1379,Z1379⟩,Z2645,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u76 Z587 76),(R Z7058 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1651,(R (R Z7768 u28 28) u52 52),Z1651,Z1651⟩,(R u126 Z3302 126),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117)⟩,⟨⟨(R u76 Z797 76),Z7261,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1856,Z3564,(R Z5457 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z7520 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u76 Z2288 76),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z363 71),(R Z6881 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7693 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R u109 Z635 109),(R Z7123 u40 40),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1695 65),Z7799,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3355,(R (R (R Z5231 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z7286 u40 40),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1951,Z3619,(R (R (R Z5573 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6801 u40 40),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1203 u22 22),Z7561,(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2486,(R Z4227 u22 22)⟩,⟨⟨(R u65 Z427 65),(R Z6954 u40 40),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z7723 u40 40),Z1553,Z1553⟩,(R u63 (R u57 Z3019 57) 63),(R Z4991 u38 38)⟩,⟨⟨Z695,(R Z7170 u52 52),Z695,Z695⟩,⟨Z1761,(R (R Z7848 u40 40) u52 52),Z1761,Z1761⟩,Z3418,(R (R (R Z5323 u53 53) u90 90) u117 117)⟩,⟨⟨Z926,(R Z7393 u52 52),Z926,Z926⟩,(R u71 Z2007 71),Z3670,(R (R (R Z5659 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1054,(R Z7449 u28 28),Z1054,Z1054⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3859⟩,⟨⟨(R u7 Z304 7),(R Z6839 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7605,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2607 u118 118) u122 122),(R Z4434 u107 107)⟩,⟨⟨(R u76 Z574 76),(R Z7028 u40 40),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1634,(R Z7753 u28 28),Z1634,Z1634⟩,Z3117,(R (R Z5091 u38 38) u84 84)⟩,⟨⟨(R u71 Z748 71),Z7245,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1827,Z3500,Z5426⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6731,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),Z7483,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2263 u42 42),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z331 71),(R Z6861 u52 52),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z7630 u52 52),Z1389,Z1389⟩,Z2660,(R Z4602 u107 107)⟩,⟨⟨(R u76 Z592 76),Z7084,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1655,Z7778,Z1655,Z1655⟩,Z3317,(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117)⟩,⟨⟨Z811,(R Z7267 u40 40),Z811,Z811⟩,Z1862,Z3572,(R (R (R Z5477 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6762 u52 52),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7527 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u71 Z367 71),Z6890,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,Z7698,Z1487,Z1487⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4917 u53 53) u84 84) u117 117)⟩,⟨⟨Z646,(R (R Z7135 u28 28) u52 52),Z646,Z646⟩,⟨Z1712,(R Z7811 u40 40),Z1712,Z1712⟩,Z3373,(R (R Z5241 u22 22) u50 50)⟩,⟨⟨(R Z885 u22 22),(R Z7292 u52 52),(R Z885 u22 22),(R Z885 u22 22)⟩,(R (R Z1971 u110 110) u118 118),Z3641,(R (R Z5594 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6808 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7583 u40 40),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2490,(R Z4262 u90 90)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6965,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1574,(R Z7733 u28 28),Z1574,Z1574⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z5025 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z704 u110 110),(R Z7197 u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1770,Z3427,(R (R (R Z5348 u53 53) u90 90) u117 117)⟩,⟨⟨Z954,Z7416,Z954,Z954⟩,(R u71 Z2016 71),Z3732,(R Z5687 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5703 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z7427,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2061,Z3763⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6817,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z7590 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2502 u110 110),Z4318⟩,⟨⟨(R u106 Z484 106),Z6985,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1601 u127 127),(R (R Z7739 u28 28) u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z3059 121),(R (R (R Z5057 u22 22) u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7211,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1790,Z3452,(R (R Z5385 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z7461,Z1103,Z1103⟩,Z2194,Z3864⟩,⟨⟨(R u71 Z319 71),(R Z6845 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1361,Z7614,Z1361,Z1361⟩,Z2613,(R Z4478 u107 107)⟩,⟨⟨(R u76 Z580 76),Z7038,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1641,(R (R (R Z7761 u28 28) u40 40) u52 52),Z1641,Z1641⟩,(R Z3123 u122 122),(R (R Z5104 u38 38) u84 84)⟩,⟨⟨Z773,(R (R Z7252 u28 28) u40 40),Z773,Z773⟩,Z1847,Z3521,Z5438⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6743 u40 40),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z7497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u106 (R u76 Z2281 76) 106),Z3923⟩,⟨⟨(R u7 Z336 7),(R Z6869 u40 40),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),(R (R Z7650 u28 28) u52 52),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2665,Z4666⟩,⟨⟨(R u76 Z597 76),Z7100,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1663 1),(R Z7788 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3326,(R (R (R Z5183 u53 53) u84 84) u117 117)⟩,⟨⟨(R u65 Z843 65),Z7274,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1869,Z3596,(R Z5512 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z7547 u40 40),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2454,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z389 1),Z6913,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z7708,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2946 57),Z4953⟩,⟨⟨Z663,Z7155,Z663,Z663⟩,⟨(R u106 Z1746 106),(R (R Z7825 u40 40) u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3382,(R (R Z5263 u22 22) u38 38)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7328,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1977,Z3649,(R Z5623 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z7439 u40 40),Z973,Z973⟩,(R Z2077 u120 120),Z3823⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6830,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1274 121),(R Z7594 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2535 121),Z4350⟩,⟨⟨(R Z517 u12 12),(R (R Z6999 u28 28) u52 52),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1605 u127 127),(R Z7744 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5066 u22 22) u84 84)⟩,⟨⟨(R u7 Z723 7),Z7220,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1814,Z3469,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6717,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z7470,Z1110,Z1110⟩,Z2207,Z3880⟩,⟨⟨(R u71 Z324 71),Z6849,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R Z7618 u40 40),Z1375,Z1375⟩,(R Z2638 u52 52),Z4506⟩,⟨⟨(R u76 Z584 76),Z7046,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1646,(R Z7765 u28 28),Z1646,Z1646⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5134 u53 53) u84 84) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z7256 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1851,Z3547,Z5449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z7515,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2285,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z6877 u40 40),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7689 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2706,(R Z4686 u50 50)⟩,⟨⟨(R u109 Z629 109),Z7120,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1675 1),(R Z7794 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3351,(R Z5210 u22 22)⟩,⟨⟨(R u65 Z851 65),(R Z7283 u40 40),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u109 Z1899 109),Z3615,(R (R Z5528 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6796 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u56 Z1191 56),(R Z7558 u40 40),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z4202 u22 22)⟩,⟨⟨(R u65 Z418 65),Z6939,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z7716 u52 52),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2962 121),Z4974⟩,⟨⟨Z684,(R (R Z7165 u40 40) u52 52),Z684,Z684⟩,⟨(R u106 Z1755 106),(R Z7843 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z3388,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨Z918,(R (R Z7360 u28 28) u52 52),Z918,Z918⟩,(R u7 Z1995 7),Z3661,(R (R Z5654 u38 38) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5796 u50 50) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z7445 u28 28),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R Z2081 u120 120),Z3833⟩,⟨⟨Z295,(R Z6834 u40 40),Z295,Z295⟩,⟨(R u121 Z1280 121),Z7601,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2548 121),(R Z4398 u50 50)⟩,⟨⟨(R u76 Z525 76),(R Z7020 u52 52),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7750 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3114,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117)⟩,⟨⟨(R u71 Z742 71),Z7241,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1818,Z3489,(R Z5422 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z7479 u40 40),Z1119,Z1119⟩,Z2248,Z3885⟩,⟨⟨(R u71 Z328 71),(R Z6854 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,(R Z7626 u40 40),Z1384,Z1384⟩,Z2646,(R Z4546 u38 38)⟩,⟨⟨(R u76 Z588 76),(R Z7072 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1652,Z7769,Z1652,Z1652⟩,(R u126 Z3303 126),(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u76 Z802 76),Z7262,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1857,Z3566,(R (R Z5458 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6759 u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z7522 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u109 Z2336 109),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u71 Z364 71),(R Z6883 u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7694 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z637,Z7124,Z637,Z637⟩,⟨(R u65 Z1698 65),(R Z7801 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3357,(R Z5235 u22 22)⟩,⟨⟨Z859,Z7287,Z859,Z859⟩,Z1954,Z3620,(R (R Z5582 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z6804 u52 52),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1210,(R Z7568 u28 28),Z1210,Z1210⟩,Z2487,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R Z436 u105 105),Z6955,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u63 Z1557 63),(R (R Z7725 u40 40) u52 52),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u57 Z3021 57),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R Z700 u110 110),Z7184,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1765,(R Z7849 u52 52),Z1765,Z1765⟩,Z3422,(R Z5328 u90 90)⟩,⟨⟨Z928,Z7404,Z928,Z928⟩,(R u71 Z2010 71),Z3716,(R Z5661 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z7451 u28 28) u52 52),Z1070,Z1070⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3860⟩,⟨⟨(R u7 Z314 7),(R Z6840 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7607 u40 40),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4454 u53 53) u117 117)⟩,⟨⟨(R u76 Z575 76),(R (R Z7029 u40 40) u52 52),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1635,(R (R Z7754 u28 28) u40 40),Z1635,Z1635⟩,(R Z3118 u122 122),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨(R u71 Z749 71),Z7247,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1833,Z3501,Z5431⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),(R Z7484 u52 52),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2264 u12 12) u42 42),(R Z3907 u22 22)⟩,⟨⟨(R u71 Z332 71),(R Z6864 u40 40),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R Z7632 u52 52),Z1390,Z1390⟩,Z2661,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R u76 Z593 76),(R Z7090 u40 40),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1656,Z7779,Z1656,Z1656⟩,Z3318,(R (R Z5172 u50 50) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7268,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1863,Z3575,(R (R Z5490 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6768,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z7528 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,(R Z4130 u84 84)⟩,⟨⟨(R u71 Z368 71),(R Z6891 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1495 u125 125),(R Z7700 u40 40),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨Z652,(R Z7147 u40 40),Z652,Z652⟩,⟨(R (R Z1734 u38 38) u42 42),Z7812,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3375,(R Z5242 u22 22)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z7297 u28 28),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,(R Z1972 u110 110),Z3642,(R (R Z5599 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6811,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7584,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2497,(R Z4266 u90 90)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z6966 u40 40),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1580,(R Z7734 u28 28),Z1580,Z1580⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),Z7198,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1771,Z3428,(R Z5358 u90 90)⟩,⟨⟨Z958,(R Z7418 u40 40),Z958,Z958⟩,(R u71 Z2018 71),Z3756,Z5688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5718 u38 38) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z7434 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2067,Z3764⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z7591 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2503 u110 110),Z4322⟩,⟨⟨Z493,(R Z6992 u28 28),Z493,Z493⟩,⟨(R Z1602 u127 127),(R Z7740 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z5058 u22 22) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7212,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1791,Z3454,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5864 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z7463 u40 40),Z1105,Z1105⟩,Z2196,Z3866⟩,⟨⟨(R u71 Z320 71),(R (R Z6846 u28 28) u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z7615,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2632,(R Z4490 u50 50)⟩,⟨⟨(R u76 Z581 76),Z7040,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1642,(R (R Z7762 u28 28) u40 40),Z1642,Z1642⟩,(R u126 Z3203 126),(R (R Z5106 u84 84) u107 107)⟩,⟨⟨Z774,(R Z7253 u28 28),Z774,Z774⟩,Z1848,Z3524,(R (R Z5439 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6744,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z7499 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u106 Z2282 106),(R Z3939 u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z6874 u40 40),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z7668 u40 40),Z1427,Z1427⟩,Z2694,(R (R (R Z4677 u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z598 76),(R Z7102 u40 40),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1666 1),(R (R Z7789 u40 40) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3333,(R (R (R Z5188 u53 53) u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),Z7275,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1870,Z3609,Z5514⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6788 u40 40),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z7548,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2461,(R (R Z4166 u50 50) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6922 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),(R Z7713 u40 40),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4957 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7158 u40 40),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u106 Z1749 106),Z7827,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z3384,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R Z913 u84 84),Z7346,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1990 7),Z3651,(R (R Z5634 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,Z7440,Z976,Z976⟩,Z2078,Z3827⟩,⟨⟨Z290,Z6831,Z290,Z290⟩,⟨(R u121 Z1276 121),(R (R Z7595 u28 28) u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2541 121),Z4362⟩,⟨⟨(R Z518 u12 12),(R Z7007 u52 52),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,(R Z7745 u28 28),Z1606,Z1606⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5068 u22 22) u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z7222 u40 40),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1815 u107 107),Z3470,(R (R (R Z5408 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z7471,Z1113,Z1113⟩,Z2212,Z3881⟩,⟨⟨(R u71 Z325 71),(R Z6851 u40 40),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,(R Z7623 u40 40),Z1376,Z1376⟩,Z2642,(R (R Z4518 u38 38) u107 107)⟩,⟨⟨(R u76 Z585 76),(R Z7048 u40 40),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1649,(R (R Z7766 u28 28) u52 52),Z1649,Z1649⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5141 u38 38) u84 84)⟩,⟨⟨Z787,Z7258,Z787,Z787⟩,Z1854,Z3550,(R (R Z5450 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6753,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z7517 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u76 Z2286 76),Z4062⟩,⟨⟨(R u71 Z361 71),Z6878,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R Z7690 u28 28),Z1447,Z1447⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨Z631,Z7121,Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z7796 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3352,(R (R Z5211 u22 22) u38 38)⟩,⟨⟨(R u65 Z853 65),(R Z7284 u40 40),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u109 Z1902 109),Z3616,(R (R (R Z5538 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6799,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u56 Z1200 56),(R (R Z7559 u40 40) u52 52),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z4203 u22 22)⟩,⟨⟨(R u65 Z421 65),(R Z6941 u40 40),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z7717,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4975 u53 53) u117 117)⟩,⟨⟨Z689,(R Z7166 u40 40),Z689,Z689⟩,⟨Z1757,(R (R Z7844 u40 40) u52 52),Z1757,Z1757⟩,Z3413,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨Z919,(R Z7378 u40 40),Z919,Z919⟩,(R u7 Z1996 7),Z3663,(R Z5656 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z7446 u28 28),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,(R Z2082 u120 120),Z3854⟩,⟨⟨Z296,Z6835,Z296,Z296⟩,⟨(R Z1282 u90 90),Z7602,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2589,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨(R Z545 u107 107),Z7023,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7751 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3115,(R Z5088 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7243 u40 40),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1820,Z3495,Z5424⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u118 118),(R (R Z7481 u40 40) u52 52),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2250,Z3886⟩,⟨⟨(R u71 Z329 71),(R Z6858 u40 40),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z7627,Z1386,Z1386⟩,Z2647,(R Z4594 u107 107)⟩,⟨⟨(R u76 Z590 76),(R Z7077 u40 40),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1653,Z7772,Z1653,Z1653⟩,(R u126 Z3306 126),(R (R (R Z5159 u50 50) u84 84) u107 107)⟩,⟨⟨(R u76 Z803 76),(R Z7263 u52 52),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1860,Z3569,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z7524 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4114⟩,⟨⟨(R u71 Z365 71),Z6884,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1475,(R (R Z7695 u28 28) u52 52),Z1475,Z1475⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4904 u22 22) u84 84)⟩,⟨⟨(R u109 Z641 109),(R Z7128 u28 28),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1701 65),(R Z7808 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3359,(R (R Z5238 u22 22) u107 107)⟩,⟨⟨Z864,(R Z7288 u52 52),Z864,Z864⟩,Z1957,Z3632,(R Z5587 u38 38)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6806,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,(R Z7578 u28 28),Z1222,Z1222⟩,Z2488,(R Z4234 u22 22)⟩,⟨⟨Z440,Z6959,Z440,Z440⟩,⟨(R u63 Z1560 63),Z7727,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z3022 57),(R Z5007 u38 38)⟩,⟨⟨(R Z701 u110 110),(R Z7192 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1767,(R Z7851 u52 52),Z1767,Z1767⟩,Z3424,(R (R (R Z5336 u53 53) u90 90) u117 117)⟩,⟨⟨Z938,(R Z7406 u40 40),Z938,Z938⟩,(R u71 Z2012 71),Z3725,(R (R Z5674 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z7454,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3861⟩,⟨⟨(R u7 Z316 7),(R Z6841 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,Z7608,Z1341,Z1341⟩,(R Z2610 u122 122),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u76 Z576 76),(R Z7030 u40 40),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1637,(R (R Z7757 u28 28) u52 52),Z1637,Z1637⟩,(R Z3119 u122 122),(R Z5095 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7248 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1839 u40 40) u52 52),Z3505,(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),(R Z7491 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R Z2266 u12 12) u42 42),(R Z3911 u90 90)⟩,⟨⟨(R u71 Z333 71),Z6865,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,Z7636,Z1391,Z1391⟩,Z2662,(R Z4614 u107 107)⟩,⟨⟨(R u76 Z594 76),Z7096,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1657,(R Z7780 u52 52),Z1657,Z1657⟩,Z3319,(R Z5173 u84 84)⟩,⟨⟨(R u1 Z817 1),Z7269,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1864,Z3589,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6774 u40 40),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z7529 u28 28) u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2407 63),(R Z4142 u84 84)⟩,⟨⟨(R u71 Z369 71),Z6895,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1496 u125 125),Z7701,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4947 u90 90)⟩,⟨⟨Z653,Z7149,Z653,Z653⟩,⟨(R u106 Z1740 106),(R Z7813 u52 52),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z3376,(R (R (R Z5243 u22 22) u53 53) u117 117)⟩,⟨⟨Z897,Z7300,Z897,Z897⟩,(R (R Z1974 u110 110) u118 118),Z3644,(R Z5601 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6813 u40 40),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7586 u52 52),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2498,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u106 Z473 106),Z6967,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1590,(R (R Z7736 u28 28) u40 40),Z1590,Z1590⟩,(R u57 Z3033 57),(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u7 Z710 7),Z7199,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1773,Z3430,(R (R (R Z5359 u53 53) u90 90) u117 117)⟩,⟨⟨Z961,Z7419,Z961,Z961⟩,(R u71 Z2021 71),Z3759,(R (R Z5689 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19145 ok19145)
