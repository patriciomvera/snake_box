import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 127555161292832) (lf 90117)) (node (lf 125355399856260) (lf 7527172396562072010796) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 8486457149184428113996) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 981870486713860124) (lf 972878685991010346) (lf 112711552835717)) (node (lf 1958055) (lf 12885426228) (lf 1958055) (lf 1958055)) (node (lf 1108004269683425430) (lf 137999045009434) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105589) (lf 7969741112153366380552) (lf 2105589) (lf 2105589))) (node (node (lf 12416458903) (lf 918820093004709916) (lf 1071971067906097220) (lf 12416458903)) (node (lf 35738356244535) (lf 7822338321638029361206) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 138001058545686) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 720652910756888588) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 102261695397928) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 1008908578226700346) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 1130517866820010022) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3441021) (lf 96768029655076) (lf 1597587)) (node (lf 162730472685576) (lf 954857686116761644) (lf 162730472685576) (lf 162730472685576)) (node (lf 123709085556937) (lf 13691076684) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 134705745281094) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 900805692213329948) (lf 972881984928546878) (lf 2214731785)) (node (lf 29140480991253) (lf 1008922871206674484) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 138001058430984) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 1071957875511640072) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 8486511165991677591580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 141300197744801) (lf 119858981978166) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179297) (lf 1130507970409906202) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522857) (lf 936849886958714892) (lf 3522857) (lf 3522857))) (node (node (lf 53330676293649) (lf 1008918473160097832) (lf 53330676293649) (lf 53330676293649)) (node (lf 128107668906121) (lf 8486421113790339317824) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 134705745051690) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473749) (lf 7969759134248457289750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 425991) (lf 8191327236412815376420) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 126455380754476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 126458065109076) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 1130534363252768862) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 8412535038512355262492) (lf 1071975470382039128) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1035953265466703924) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 1130488178260787212) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 7969903241739952013320) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 954857684640038952) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 8265006138411358617658) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1103496268653133856) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7969669061156398088212) (lf 3522869) (lf 3522869))) (node (node (lf 2886000675) (lf 125351439925288) (lf 2886000675) (lf 2886000675)) (node (lf 14631403723) (lf 1008911876761583680) (lf 14631403723) (lf 14631403723)) (node (lf 7315742797) (lf 134704134488144) (lf 7315742797) (lf 7315742797)) (node (lf 3244383) (lf 7969903249436533407766) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13422895236) (lf 125351439925259) (lf 999900283486847014) (lf 13422895236)) (node (lf 103915460010125) (lf 954865381221548084) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109332) (lf 8486529217773582450784) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812360920) (lf 7969669054559328321544) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 954848892909928580) (lf 7527136358968959959068) (lf 972881979022803006) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 837769593363054646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 1130496974890811412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 666609715228344332) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 136347495333928) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 9150503897146556252218) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382426148) (lf 1130512369127571492) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 891809493175287828) (lf 3408193) (lf 3408193))) (node (node (lf 55528894275619) (lf 7527091331768779194412) (lf 55528894275619) (lf 55528894275619)) (node (lf 121510062301387) (lf 112163608428616) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648378493627318350) (lf 134704134553680) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3424615) (lf 1044939577489866778) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 7969849211738563002400) (lf 155655)) (node (lf 56628540153895) (lf 900814490588217388) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 8486484170782192386124) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 114357464334404) (lf 2023669) (lf 2023669))) (node (node (lf 112161729912964) (lf 85769020833820) (lf 7969930282029413957674) (lf 112161729912964)) (node (lf 12886352044) (lf 1008916274136809524) (lf 12886352044) (lf 12886352044)) (node (lf 53332287332425) (lf 138002266234954) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 855780695350951944) (lf 2007277) (lf 2007277))) (node (node (lf 14564139159) (lf 8412670146501176623132) (lf 7969930297422576746566) (lf 14564139159)) (node (lf 1432179320012849182) (lf 9150503894947532996662) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15034212570) (lf 1130517865746268182) (lf 15034212570) (lf 15034212570)) (node (lf 3211553) (lf 7969732107153134878732) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 981890277923356712) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 9150611983537613340730) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 127554489901094) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293515) (lf 7969687076654419230742) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 3383707) (lf 127555161325604) (lf 872488965)) (node (lf 58827831877675) (lf 8486484153190006341676) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097868) (lf 8486484175180238897236) (lf 15034097868) (lf 15034097868)) (node (lf 2007157) (lf 1130522267282505802) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1008892084880834588) (lf 15570698308) (lf 1543675923)) (node (lf 1387172460461588500) (lf 14227767348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777865) (lf 1130512367248523272) (lf 1777865) (lf 1777865)) (node (lf 3260675) (lf 1044939576281907208) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320413320) (lf 8486529180390187106332) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 141300197695665) (lf 9150593966940080570422) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890961617) (lf 1130517866014703642) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260715) (lf 7674701295563557027852) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 13690830888) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 16443179184) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211609) (lf 891809493309505558) (lf 3211609) (lf 3211609)))) (node (node (node (lf 738671712145571973) (lf 12214255627) (lf 101166882275366) (lf 738671712145571973)) (node (lf 97318390292621) (lf 900819985864507444) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8412724223781565628506) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 792710509358055432) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 100066027552796) (lf 111063023042628) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 126450951569460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844703002650) (lf 1130496974353940492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 8781587002582412951560) (lf 3244301) (lf 3244301))) (node (node (lf 119859250954395) (lf 1116987273641295912) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235342531) (lf 9150449853951027707962) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1103503965234642976) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 868392) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1026926275271098432) (lf 44535388921925) (lf 44535388921925)) (node (lf 892973) (lf 118759067967576) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 738675005847797786) (lf 3408225) (lf 3408225)))) (node (node (node (lf 614411) (lf 15301640203) (lf 936839987327434790) (lf 614411)) (node (lf 8707655931444491223180) (lf 1035930175722176564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352199) (lf 1035951066711900256) (lf 14564352199) (lf 14564352199)) (node (lf 2056315) (lf 1044919785072312328) (lf 2056315) (lf 2056315))) (node (node (lf 1252030384766599174) (lf 8486367050803601473564) (lf 7969903271426765963326) (lf 1252030384766599174)) (node (lf 9224227824150620029098) (lf 7527136373262611120182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 138001058529300) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7969660049559096819724) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 918834384642424872) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 8412670162993851039802) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108474425509) (lf 1130496976098770982) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 936849887495585812) (lf 3522881) (lf 3522881))) (node (node (lf 29139809902597) (lf 8486322023603420708908) (lf 29139809902597) (lf 29139809902597)) (node (lf 130305886871693) (lf 8265123239698251857992) (lf 130305886871693) (lf 130305886871693)) (node (lf 24696963180) (lf 138003206307928) (lf 24696963180) (lf 24696963180)) (node (lf 3441003) (lf 7969930273233320935450) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 127554086797344) (lf 286739)) (node (lf 10847144912192706764806) (lf 8265060173910305767468) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412361) (lf 9150593979034708475980) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 16443572292) (lf 2007219) (lf 2007219))) (node (node (lf 139271) (lf 6715389547731715719196) (lf 12349472836) (lf 139271)) (node (lf 3557187603) (lf 13422362676) (lf 3557187603) (lf 3557187603)) (node (lf 1549291054346960968) (lf 1130491476527284232) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1941693) (lf 972874285662797832) (lf 1941693) (lf 1941693))) (node (node (lf 12416360585) (lf 116558702215196) (lf 8781587038866296668234) (lf 12416360585)) (node (lf 105565935583414) (lf 8412670160794827784246) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332689952801) (lf 1130534358420930582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424547) (lf 1044926382410612748) (lf 3424547) (lf 3424547))) (node (node (lf 6375858207) (lf 105560230330408) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035271) (lf 1116994970223198266) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394278) (lf 138001058709546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 792723704437309462) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 125351036780555) (lf 891802890871013412) (lf 1409392645)) (node (lf 12550774955) (lf 1008900881645305900) (lf 12550774955) (lf 12550774955)) (node (lf 5704933443) (lf 8486511196778003169364) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 972891876976427088) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 10469408796) (lf 972888581998313546) (lf 10134659219)) (node (lf 65425170161703) (lf 119853881704500) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 1130522262853320712) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 972852292208853000) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1035913683316555804) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933595545760) (lf 125356540198966) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 1130494776672829472) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 909804095509397516) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454621) (lf 116555346772008) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979607107) (lf 116561118134336) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 16443113540) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359067) (lf 1071953478404653078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 13422362635) (lf 936845490657034278) (lf 581639)) (node (lf 130303739125925) (lf 1008906378532012084) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 123159932829786) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161204) (lf 7969624018563054534664) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182981046450943836164) (lf 7822257242551085383708) (lf 936859785516154954) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 16643981364) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 1130512367516958732) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 105557411659816) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412128323) (lf 8043681238323460374586) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 1130494776941264932) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 7674584206371291693076) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 954857684640104492) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710733) (lf 126456722931776) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 15570698363) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 7969741122048971030554) (lf 3375461) (lf 3375461)))) (node (node (node (lf 42334217805837) (lf 16643981323) (lf 8191291208715307974694) (lf 42334217805837)) (node (lf 1450155) (lf 918839882200645684) (lf 1450155) (lf 1450155)) (node (lf 14967005383) (lf 1035953265735155812) (lf 14967005383) (lf 14967005383)) (node (lf 2056411) (lf 7969714090555602108424) (lf 2056411) (lf 2056411))) (node (node (lf 1237139) (lf 7822320292945868685340) (lf 936857579513495620) (lf 1237139)) (node (lf 12953559227) (lf 105565330604086) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 1130488178931875862) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7969669056758351577100) (lf 3326231) (lf 3326231))) (node (node (lf 121506572181645) (lf 12214255656) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512067) (lf 116560715481146) (lf 13490512067) (lf 13490512067)) (node (lf 1099005867797004452) (lf 134702523793446) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227973) (lf 8781505944386189901844) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 7084387488397454164012) (lf 55528894341157) (lf 55528894341157)) (node (lf 990906280989769868) (lf 9150593976835685220424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958547) (lf 138001460527166) (lf 958547) (lf 958547)) (node (lf 3309935) (lf 792723705108398112) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 828753601907441700) (lf 1204357)) (node (lf 15503646887) (lf 9150503889449974857772) (lf 15503646887) (lf 15503646887)) (node (lf 6510223437) (lf 125358016593996) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 9961593097067841011718) (lf 9150359765465805717532) (lf 15570763952) (lf 9961593097067841011718)) (node (lf 12282388627) (lf 1026932871938015284) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 134701986676744) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 891813890416492552) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942537) (lf 981870487788011548) (lf 1071984268622544976) (lf 14563942537)) (node (lf 21475368992) (lf 116560447045686) (lf 21475368992) (lf 21475368992)) (node (lf 1585320401457250336) (lf 1130496975293464602) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 972874285931233292) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293663) (lf 954873077803057192) (lf 53330676293663) (lf 53330676293663)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 792724803948953622) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 1071946878650187812) (lf 4630683653)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 1026937270387376212) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 7527091322972686172188) (lf 127557308907600) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1035951066443415604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 1130534357481406472) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 7674737322161552801800) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 10469851164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 1130507970812559392) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391797) (lf 1071984264059142156) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 14630469672) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288167125515646877738) (lf 108863463317574) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 8191210135125922136086) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 14630469643) (lf 891813892429758502) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1116992771199516724) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 126458467762266) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303956185305) (lf 792716006916276232) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408787) (lf 837755299711893532) (lf 1071971072872398928) (lf 14295408787)) (node (lf 136352328261814) (lf 7822257256844736544822) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 134705744805900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 119852807651368) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 9150485882748046737466) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 138001058660388) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 7674593213570546450452) (lf 3277119) (lf 3277119))) (node (node (lf 8338730055520019054755) (lf 94565113954348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 7822338331533634011208) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 138001461477438) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 972878684917268506) (lf 3506533) (lf 3506533)))) (node (node (node (lf 81000834017453136398098442) (lf 837755296490520604) (lf 936845490925469738) (lf 81000834017453136398098442)) (node (lf 1400999) (lf 1026926274868150324) (lf 1400999) (lf 1400999)) (node (lf 16577519767) (lf 136354743648356) (lf 16577519767) (lf 16577519767)) (node (lf 2105595) (lf 792724803009429512) (lf 2105595) (lf 2105595))) (node (node (lf 10134659209) (lf 8486403079600620503068) (lf 972888576092618820) (lf 10134659209)) (node (lf 12953559197) (lf 8265042165009354391606) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 828747003226963980) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 981886979388424232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 981886980462428218) (lf 1646665) (lf 1646665)) (node (lf 65428391780423) (lf 134701315031078) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211591) (lf 127553281490964) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472298815628) (lf 126457259802696) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974899) (lf 1130522266477199422) (lf 974899) (lf 974899)) (node (lf 3441009) (lf 101166882226208) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 1071953479075741728) (lf 155653)) (node (lf 125355869642884) (lf 7822320301741961707564) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 954875278302806092) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 134703462531140) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 1008892084880736284) (lf 936842186350690346) (lf 112711552966797)) (node (lf 1958079) (lf 918844280247222324) (lf 1958079) (lf 1958079)) (node (lf 1108007568620961942) (lf 134701181263908) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2105581) (lf 765686708007419912) (lf 2105581) (lf 2105581))) (node (node (lf 14563942551) (lf 9150503880653881835548) (lf 127557845057604) (lf 14563942551)) (node (lf 35738356244511) (lf 8265060179407863906358) (lf 35738356244511) (lf 35738356244511)) (node (lf 1576312652513787934) (lf 1130507970141470742) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490077) (lf 7969714092754625363980) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 1116994970222805032) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 9150593969139103825978) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 1130522264866586662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 1044949472692011028) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 3473789) (lf 891809494249029668) (lf 1597603)) (node (lf 162730472669192) (lf 9150539918246993887276) (lf 162730472669192) (lf 162730472669192)) (node (lf 123159329734856) (lf 136353133035596) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859763) (lf 138004280164422) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 918820090991247388) (lf 127556100948030) (lf 5435957257)) (node (lf 1387172460461703204) (lf 1026937269984591924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711950553) (lf 1130507969201946632) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 855758700554993672) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429716) (lf 1008892085552283676) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171377) (lf 8412724203990356328502) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 137999044608026) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 972878683977744396) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808796176) (lf 1026932871938015272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972891882211819656) (lf 918839884214009920) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355080093924) (lf 138004279935018) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490133) (lf 101166882144278) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 425995) (lf 1044953871812329508) (lf 10000375941)) (node (lf 1351139264859242508) (lf 1116987273641803820) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728707) (lf 1117009263874359380) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 134706148212846) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 8486322014807327686684) (lf 130857454403694) (lf 1220629)) (node (lf 101717107859607) (lf 125351439925300) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1130491476795719692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7969930263337716285448) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 1008900880973791272) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570617411) (lf 8412580091001303466042) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 1130517866417356832) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7674539170375017906196) (lf 3359031) (lf 3359031))) (node (node (lf 3422871587) (lf 1117018059967332392) (lf 3422871587) (lf 3422871587)) (node (lf 119860459299010) (lf 9150593972437638709312) (lf 119860459299010) (lf 119860459299010)) (node (lf 7315742765) (lf 114361021456464) (lf 7315742765) (lf 7315742765)) (node (lf 3277151) (lf 7969930271034297679894) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 1117018059967332359) (lf 127555698212902) (lf 106507)) (node (lf 130303739076749) (lf 981886979388424244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 1026943867457142880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445854497302812360888) (lf 6125012661583527231496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 127556100063294) (lf 1237015)) (node (lf 105015911276715) (lf 9150422830154240180278) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956382669815962) (lf 134701986775060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 7305577262904345001996) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 426024) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681115943859833552900) (lf 112162668904506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134604253569890156580) (lf 1130514568150859812) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 936845489449074708) (lf 3440961) (lf 3440961))) (node (node (lf 29140078370853) (lf 7822239236948668891180) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 8265096218100487585864) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958118) (lf 138002669437008) (lf 1958118) (lf 1958118)) (node (lf 3457383) (lf 936833390257668122) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 1044939577892519968) (lf 155659)) (node (lf 10846928731713944436742) (lf 9150485875051465343020) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449731143) (lf 981896876067078220) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 138002668585028) (lf 2056437) (lf 2056437))) (node (node (lf 112161730035853) (lf 1116978477548240924) (lf 8191327239711350259754) (lf 112161730035853)) (node (lf 1466419) (lf 1026930672914726964) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 16443572347) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 96766150606856) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 8486457122796149047324) (lf 1044949476047454278) (lf 10805747849)) (node (lf 106115691405495) (lf 112162400469046) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130525562327777302) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 828753600296828940) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 125356808634426) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 138004279902246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 8191048005539336503318) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 85764591550471) (lf 936849888569327652) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 981879283881033772) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15034097864) (lf 981901274113589332) (lf 15034097864) (lf 15034097864)) (node (lf 991349) (lf 1130525565817438282) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 972886382975057990) (lf 1812111379)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 2040025) (lf 1130514566271811592) (lf 2040025) (lf 2040025)) (node (lf 3318163) (lf 891787497708224520) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1026906484061798428) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 123157516910646) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 1130525562596212762) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 7969849200743446724620) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516209168) (lf 981901273039798312) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 58829174317131) (lf 8412670166292385923136) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084363) (lf 12349472891) (lf 61030211084363) (lf 61030211084363)) (node (lf 3227993) (lf 936845489583292438) (lf 3227993) (lf 3227993)))) (node (node (node (lf 73735) (lf 12482723851) (lf 855780697364217894) (lf 73735)) (node (lf 130304007577771) (lf 918834384642424884) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 8486511200076538052698) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 630578719186059272) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 7084387479601361141788) (lf 114361557975108) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 15435874356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844702937114) (lf 138000521592844) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260685) (lf 1044953869933281288) (lf 3260685) (lf 3260685))) (node (node (lf 981886983818403986) (lf 11543085096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 105565599039546) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130525562998865952) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 7674566191972782178324) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 9150611986836148224064) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 138003206242392) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 7969732114849716273178) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 15435874311) (lf 972868784883269670) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1116994970222805044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967054535) (lf 126458870415456) (lf 14967054535) (lf 14967054535)) (node (lf 1007723) (lf 6125039683181291503624) (lf 1007723) (lf 1007723))) (node (node (lf 1252030385236402182) (lf 864776897476165660) (lf 7969930293024530235454) (lf 1252030385236402182)) (node (lf 9224227824150620029082) (lf 7822284278442500816950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1130514567077117972) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 954863182198259752) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 8486457139288823463994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 96768164323366) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 819749697295401004) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301325) (lf 981894677043822664) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317522370640) (lf 138003608961118) (lf 202317522370640) (lf 202317522370640)) (node (lf 3457387) (lf 1044949473094664218) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 7969885240535582031904) (lf 548883)) (node (lf 10847144912192639614982) (lf 8412634126500250615852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223439) (lf 123158993305676) (lf 6510223439) (lf 6510223439)) (node (lf 2056439) (lf 16846225476) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 7084324429206577840156) (lf 108864000622662) (lf 253969)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486494280) (lf 1103472077786349576) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1810621) (lf 127555161096200) (lf 1810621) (lf 1810621))) (node (node (lf 14563844233) (lf 8265123215508996046876) (lf 1071984268219891786) (lf 14563844233)) (node (lf 1581121) (lf 8486457137089800208438) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 1130491477735243802) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 7969759128750899150860) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1116998268757737512) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 12483117114) (lf 114912455614601) (lf 114912455614601)) (node (lf 8781695141208057757862) (lf 1130507971483648042) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 7674584207470803320854) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 327691) (lf 909817289648930852) (lf 2483134469)) (node (lf 102815948431523) (lf 9150593961442522431532) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933395) (lf 1008922871877861460) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 1103503968455868496) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 127556906254410) (lf 10403094675)) (node (lf 65425170161687) (lf 1117012562409111604) (lf 65425170161687) (lf 65425170161687)) (node (lf 136903762026697) (lf 1130525561388253192) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 999873890375729160) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 9150620974244193681436) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595480224) (lf 126456051843126) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005191888) (lf 1130496975696117792) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 127552744620044) (lf 3457325) (lf 3457325))) (node (node (lf 15101075617) (lf 14227767336) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 8265123235300205346880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 11812167748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 936849887629803542) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 13690830859) (lf 127555161341990) (lf 1122313)) (node (lf 103915460059277) (lf 1026920777309929524) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308436063486623812) (lf 1026940568922259546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988264583256) (lf 792714907404632072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981059645083369476) (lf 8043618171436002656284) (lf 972891881070067792) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 7084387493895012302902) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 5903624713299868942348) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 109955995041832) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 8265042167208377647162) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 96768030105636) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 792724803814735892) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 1008900880973856812) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162629) (lf 1116998268758081600) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 16846225584) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 7674611231267590848538) (lf 3391845) (lf 3391845)))) (node (node (node (lf 80999653353768227677749252) (lf 774704900767809564) (lf 1044949473899970598) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 954868679756480564) (lf 1450151) (lf 1450151)) (node (lf 14161600663) (lf 126459138850916) (lf 14161600663) (lf 14161600663)) (node (lf 2056379) (lf 1044923083607244808) (lf 2056379) (lf 2056379))) (node (node (lf 1499287) (lf 8043681221830785957916) (lf 972886377069330500) (lf 1499287)) (node (lf 12685107373) (lf 7527172402059630149686) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 1130491477466808342) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 1044917586317459468) (lf 3162395) (lf 3162395))) (node (node (lf 6936696433977169445004) (lf 864793387331960872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503794375) (lf 8265123232001670463546) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 101166210834470) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260741) (lf 909808493555908628) (lf 3260741) (lf 3260741))) (node (node (lf 55528357404677) (lf 8043618180232095678508) (lf 55528357404677) (lf 55528357404677)) (node (lf 1062963875027697804) (lf 123158724870216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007735) (lf 1130512370872401982) (lf 1007735) (lf 1007735)) (node (lf 3342703) (lf 828753601639006240) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 7674593222366639472676) (lf 1335429)) (node (lf 126456052375714) (lf 112161729380396) (lf 126456052375714) (lf 126456052375714)) (node (lf 6510223433) (lf 1035940071595622476) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 819740897712701468) (lf 130854233178222) (lf 1140957193)) (node (lf 12550824099) (lf 112157300195380) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 96766151057416) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 936849886690279432) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139169) (lf 9150566931048665137180) (lf 14564139169) (lf 14564139169)) (node (lf 106115691421857) (lf 8265123229802647207990) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401054597152) (lf 138000521707546) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 127555161128972) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732817) (lf 1026930672914726952) (lf 35736342732817) (lf 35736342732817)) (node (lf 128107668971721) (lf 109964048269376) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835916005) (lf 1130517867088445482) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375445) (lf 828753600967917590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 125351036878859) (lf 7969903257133114802212) (lf 4630814725)) (node (lf 1351104630041640972) (lf 9150611975841031946284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1103503968992739416) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 7822239228152575868956) (lf 1071971072335528016) (lf 12013723795)) (node (lf 105015777091763) (lf 123152416636980) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 1103463281961631756) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 136349911810076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 7527136375461634375738) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397715736690848) (lf 134700912377888) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424565) (lf 792716007721582612) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 1026943867054456872) (lf 2885984291) (lf 2885984291)) (node (lf 119860459299010) (lf 119859653066816) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941613) (lf 138001998282822) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 1044939577221431318) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 909828290939273254) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 12214255668) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237781) (lf 1117012562409242714) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956185273) (lf 675614715459846152) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 9150422815860589019164) (lf 127557845844056) (lf 10537312389)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1130534357749841932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 792714907673067532) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635340) (lf 123151745187880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128261) (lf 109963645616186) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1103486373316771876) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7674611227969055965204) (lf 3309887) (lf 3309887))) (node (node (lf 1351717) (lf 1116987273641361452) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 8486421118188385828936) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449960551) (lf 16443179076) (lf 7449960551) (lf 7449960551)) (node (lf 3539301) (lf 855768596159643674) (lf 3539301) (lf 3539301)))) (node (node (node (lf 81000834017453136196747268) (lf 864776894657396764) (lf 972874287944499242) (lf 81000834017453136196747268)) (node (lf 1564843) (lf 1035933474257109044) (lf 1564843) (lf 1564843)) (node (lf 1108007568621060294) (lf 15435907174) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056429) (lf 828753600028393480) (lf 2056429) (lf 2056429))) (node (node (lf 12416376981) (lf 9150485866255372320796) (lf 972891874627551300) (lf 12416376981)) (node (lf 12684992669) (lf 900819988146356278) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034767) (lf 1130496975025029142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 7969687071156861091852) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 1008908577555300392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 9150566947541339553850) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 137999849914406) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7674737328758622568468) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 864785693569187884) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1117002666804592712) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 1130525565012131902) (lf 1007715) (lf 1007715)) (node (lf 3457393) (lf 96767761219616) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 972878685319921696) (lf 286725)) (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 138001997414468) (lf 679987) (lf 679987))) (node (node (lf 94568470126724) (lf 1026906483658653724) (lf 972870983906525226) (lf 94568470126724)) (node (lf 1071961176731369638) (lf 954873077803057204) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1108007568218308758) (lf 137999850315814) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 7969759126551875895304) (lf 2105565) (lf 2105565))) (node (node (lf 12416376969) (lf 112160655638556) (lf 1071975465952673860) (lf 12416376969)) (node (lf 35738356211743) (lf 8412634131997808754742) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312102422429726) (lf 1130512368188047382) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522845) (lf 828752500785184780) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 12482723880) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 123157785346106) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 1130525563401519142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 8781587009179482718228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106663500726404) (lf 3506557) (lf 936845490522816548) (lf 106663500726404)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 8265123246295321624660) (lf 123159329734856) (lf 123159329734856)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 954848888547082268) (lf 114361021104196) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1035944469373550644) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843417) (lf 134699301765128) (lf 1843417) (lf 1843417)) (node (lf 3227907) (lf 7674701293364533772296) (lf 3227907) (lf 3227907))) (node (node (lf 972878684649324680) (lf 9150593952646429409308) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557105825) (lf 8486511180285328752694) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 1130512368456482842) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 1071957875780075532) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 112157300195368) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1044953874296258696) (lf 9150503900445091135552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108541542600) (lf 1130534359763107882) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539285) (lf 855780696290476054) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 837769590141796359) (lf 828755801064947750) (lf 11074117765)) (node (lf 97318390292645) (lf 11543593004) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 14227947604) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 138004683096174) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 819740901202378780) (lf 936853188446388286) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1103472078054785036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 8191291192222633558024) (lf 3178765) (lf 3178765))) (node (node (lf 102265051635858) (lf 1026915279751708712) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 8486367067296275890234) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 972865488294707232) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7969687075554907602964) (lf 3424567) (lf 3424567))) (node (node (lf 6644097059) (lf 15301640232) (lf 6644097059) (lf 6644097059)) (node (lf 14631395522) (lf 123158187999296) (lf 14631395522) (lf 14631395522)) (node (lf 893029) (lf 138002669371472) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 1117018059967332363) (lf 1071957877524906022) (lf 221195)) (node (lf 6936768500368374268044) (lf 1008908577555300404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269854716052) (lf 9150612004428334268512) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445854497302812229816) (lf 7674539163777948139528) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256632915856606773254) (lf 8265006121918684200988) (lf 7969885257028256448574) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 138000521658388) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 7453151215494289850380) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 837769590141796392) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 8043735281518988918842) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 1103496268921569316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 972874286468104212) (lf 3473729) (lf 3473729))) (node (node (lf 24741763391493) (lf 8264961094718503436332) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912724082829) (lf 9150539933640156676168) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 134704671424600) (lf 7449976913) (lf 7449976913)) (node (lf 3359083) (lf 127553684144154) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 936836688792551456) (lf 286731)) (node (lf 10847144904496058220550) (lf 109962706092076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449862223) (lf 119860458373196) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138003205521476) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453707908) (lf 10469310492) (lf 1044953872214982698) (lf 918828892453707908)) (node (lf 3691421747) (lf 109958276907060) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130485978969063432) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 891809492369981448) (lf 2007229) (lf 2007229))) (node (node (lf 12416458901) (lf 954848890023739420) (lf 1044953874094030918) (lf 12416458901)) (node (lf 12953575611) (lf 8043735279319965663286) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018385) (lf 134705744887830) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7674593209172499939340) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 1026926274868150312) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 1035930175990972474) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 1130534359494672422) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 792721505414021142) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 85764591550475) (lf 972878685588357156) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 119858310889516) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728595) (lf 119860995244116) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 138004280197194) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 1035913683047710748) (lf 1071965574777389126) (lf 1812127763)) (node (lf 34638307680295) (lf 1026940568519524404) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493385) (lf 936823497538797576) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 909801896486141960) (lf 3350935) (lf 3350935))) (node (node (lf 50029859676187) (lf 9150611967044938924060) (lf 50029859676187) (lf 50029859676187)) (node (lf 7121298999747529801888) (lf 1026920777712959542) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345441489) (lf 1130534358689366042) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326251) (lf 1044939576550342668) (lf 3326251) (lf 3326251))) (node (node (lf 12953329821) (lf 1008922871206674472) (lf 12953329821) (lf 12953329821)) (node (lf 58829979623499) (lf 954868681233039424) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 16845832368) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277145) (lf 972874286602321942) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 12885426187) (lf 96768163872806) (lf 188423)) (node (lf 103915460059301) (lf 954863182198259764) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972369429) (lf 1008926170412744794) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 7379535384781250838556) (lf 936857586492899398) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 136347495776308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388194831515674) (lf 134702523580428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 8781623031379431981064) (lf 3293453) (lf 3293453))) (node (node (lf 119859250946194) (lf 100059182432296) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235375299) (lf 7527172404258653405242) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 134705744969760) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 7969714097152671875092) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 864785690750517292) (lf 12013838499) (lf 12013838499)) (node (lf 59928551710789) (lf 125357211287616) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 138003608895582) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740152582149) (lf 15435874315) (lf 7674755353052736733222) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 12482723892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967054487) (lf 15033253984) (lf 14967054487) (lf 14967054487)) (node (lf 1007707) (lf 720650711733633032) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856606773254) (lf 9150449837458353291292) (lf 8191327250706466537534) (lf 10256632915856606773254)) (node (lf 9224227824150619963546) (lf 8265006136212335362102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 936830094608564244) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 1044916486805815308) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682637) (lf 1008906378532012072) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106405347334) (lf 954865382698156090) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099008067021611234) (lf 138000521805862) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178821) (lf 7674701299961603538964) (lf 3178821) (lf 3178821))) (node (node (lf 55528088969221) (lf 9150404810258172526636) (lf 55528088969221) (lf 55528088969221)) (node (lf 130306155323533) (lf 119860189937736) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696946768) (lf 16443572408) (lf 24696946768) (lf 24696946768)) (node (lf 3506539) (lf 8191327230915257237530) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 7969903254934091546656) (lf 548899)) (node (lf 12282290339) (lf 8486421102795223040044) (lf 12282290339) (lf 12282290339)) (node (lf 53331750395977) (lf 1026932872340865100) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 134706147213380) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 8412490002516081475612) (lf 114361558761552) (lf 647185)) (node (lf 12550856883) (lf 981896874993221684) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297288) (lf 1130494775062216712) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9445858999802391134396) (lf 1071953477465128968) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14564139157) (lf 8412697168098940895260) (lf 1044953874765119568) (lf 14564139157)) (node (lf 21475369022) (lf 954863183674900534) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 1130493676758532122) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 1044928581433901068) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749213) (lf 12885426216) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107668906183) (lf 136351925076026) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076843046387410583718) (lf 138000118349866) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 7969732112650693017622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1026915279751708679) (lf 936838887815807012) (lf 4630618117)) (node (lf 102266125508770) (lf 123156845821996) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107586627) (lf 9150593983432754987092) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 1130525566220091472) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 972891880533196880) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 14630469684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 134705744773128) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 127552476184584) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933327044768) (lf 12214681654) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8302034753247350751392) (lf 138000521756704) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 7969930265536739541004) (lf 3522861) (lf 3522861))) (node (node (lf 123158188531868) (lf 1008926169741606952) (lf 123158188531868) (lf 123158188531868)) (node (lf 99740291179273090748661770) (lf 8412697187890150195264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 16845766724) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 972878684648833046) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 14227767303) (lf 855785095410728998) (lf 40134926016521)) (node (lf 130303739125901) (lf 1035927976698888244) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623764) (lf 125358956118106) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 206716307144792) (lf 7674512142180183867400) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10182981059645553156100) (lf 8264979100320919928860) (lf 999913478834339920) (lf 10182981059645553156100)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1130517865075179532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 112155286732840) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 8412616119798322495546) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 138000521789476) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 828753600833699860) (lf 3162431) (lf 3162431))) (node (node (lf 12013887651) (lf 1026915279751774252) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 12885770304) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 138004682637422) (lf 15906480301) (lf 15906480301)) (node (lf 3424613) (lf 972874286870757402) (lf 3424613) (lf 3424613)))) (node (node (node (lf 81000833945388945089052676) (lf 85765396955164) (lf 1044953871946547238) (lf 81000833945388945089052676)) (node (lf 1564849) (lf 981890277923356724) (lf 1564849) (lf 1564849)) (node (lf 16577716423) (lf 1117018059967381604) (lf 16577716423) (lf 16577716423)) (node (lf 1007725) (lf 792723703497785352) (lf 1007725) (lf 1007725))) (node (node (lf 12282159251) (lf 8265042150715703230492) (lf 127556636950596) (lf 12282159251)) (node (lf 12685107357) (lf 7822320307239519846454) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1103472078725873686) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 6051225687487578062860) (lf 3195163) (lf 3195163))) (node (node (lf 8117288054694580748428) (lf 900822184887795752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503777987) (lf 8412697184591615311930) (lf 15503777987) (lf 15503777987)) (node (lf 1099008067021611172) (lf 138001058676774) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3342661) (lf 936830091722784788) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275589) (lf 837764095804915756) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898132620) (lf 9150611991234194735176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947)) (node (lf 3375473) (lf 7674593220167616217120) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 765702101170208804) (lf 1597573)) (node (lf 22542605918217) (lf 8265096202707324796972) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416017) (lf 126457528238156) (lf 5436416017) (lf 5436416017)) (node (lf 2056403) (lf 1130522267014070342) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 837755296490618908) (lf 104465416355902) (lf 2214731789)) (node (lf 12550824083) (lf 1117004865827602484) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 138000521560072) (lf 16711885013) (lf 16711885013)) (node (lf 141303889002688) (lf 972878683709308936) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14564139145) (lf 119857237147676) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 8412697182392592056374) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 134702523695130) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 101164465553420) (lf 3408169) (lf 3408169))) (node (node (lf 53328528777233) (lf 13422362664) (lf 53328528777233) (lf 53328528777233)) (node (lf 119311039013001) (lf 7822338327135587500096) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108608659657) (lf 1130522265135022122) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 7674593214670058078230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 136347495333895) (lf 7969930278730879074340) (lf 9463472261)) (node (lf 1351139264859291684) (lf 125355869110316) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14295916739) (lf 125358553464916) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1130525566756962392) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 8043600157037493141532) (lf 999917876343980120) (lf 12013756563)) (node (lf 101717107957927) (lf 1117015860944044084) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 1130484879725854732) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 1044943974328483848) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 94561490010152) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 7822284280641524072506) (lf 5033730115) (lf 5033730115)) (node (lf 9445746396616225063072) (lf 1130512368859136032) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473717) (lf 7010438369321756573716) (lf 3473717) (lf 3473717))) (node (node (lf 3422855203) (lf 15033172008) (lf 3422855203) (lf 3422855203)) (node (lf 119860459299010) (lf 8412724209487914467392) (lf 119860459299010) (lf 119860459299010)) (node (lf 893035) (lf 138002266718282) (lf 893035) (lf 893035)) (node (lf 3162463) (lf 936831191234412566) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205152082650513412) (lf 15033171979) (lf 936849888703545382) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 864793387331960884) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269854716114) (lf 14630600794) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303956054201) (lf 7305586267904576503816) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295474325) (lf 102265050841116) (lf 1071975470918910040) (lf 14295474325)) (node (lf 34638576050203) (lf 8264979114614571089974) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 1130488178797658132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 828743704692031500) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 125351036878888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 8043699252721969889338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 1130507971080994852) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 101166882127892) (lf 3350935) (lf 3350935))) (node (node (lf 29139809902627) (lf 11543150636) (lf 29139809902627) (lf 29139809902627)) (node (lf 12249124496039062568972) (lf 918844282260521032) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960527) (lf 134703463465030) (lf 7449960527) (lf 7449960527)) (node (lf 3359079) (lf 7969849208440028119066) (lf 3359079) (lf 3359079)))) (node (node (node (lf 95118293049477) (lf 900805692213231644) (lf 127555161374762) (lf 95118293049477)) (node (lf 1958059) (lf 105560230330420) (lf 1958059) (lf 1958059)) (node (lf 999917878626533526) (lf 136354877866086) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2056413) (lf 747672309497905160) (lf 2056413) (lf 2056413))) (node (node (lf 14563860629) (lf 109961632350236) (lf 999913472794427460) (lf 14563860629)) (node (lf 864795044787617948) (lf 9150485880549023481910) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034719) (lf 134701986791446) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 1044919785340747788) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 1026922976333217832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 119859250413626) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 1130512369261789222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 7674755343157132083220) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 13422641224) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 134705745215550) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 936845490254381088) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 7674701306558673305632) (lf 548869)) (node (lf 56627600613411) (lf 8265042159511796252716) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731147) (lf 116561923440716) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 138002265882692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112160656171140) (lf 1035913683047612444) (lf 7969903260431649685546) (lf 112160656171140)) (node (lf 12953460909) (lf 981894675969933364) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 16442679364) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 101166882029576) (lf 2105533) (lf 2105533))) (node (node (lf 14563860617) (lf 8265096193911231774748) (lf 130857453862980) (lf 14563860617)) (node (lf 1432179870104240158) (lf 918834386655871030) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101321435) (lf 1130514567211335702) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 7674584201973245181964) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1026922976736215098) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 134705745018918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 7010456384819777716246) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 3539325) (lf 972874287541846052) (lf 1089541)) (node (lf 58826892337187) (lf 8265123224305089069100) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027423944) (lf 8412697198885266473044) (lf 14027423944) (lf 14027423944)) (node (lf 9224480056518695862450) (lf 1130517869235929162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 981870486713958428) (lf 118759067680836) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1117009263874179124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 137997836648456) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 7969849198544423469064) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320429704) (lf 123155772080156) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115288670369) (lf 1008906379203444790) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490593) (lf 1130514567479771162) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 7453340366678639755276) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225564) (lf 1117004865827602472) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1044953874766045320) (lf 112163071557696) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136355080093896) (lf 12349472885) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178841) (lf 96767090130966) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 12214255623) (lf 7674611237864660615206) (lf 11074183301)) (node (lf 103915728511147) (lf 136350985551916) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 136353669906516) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 5460866824533992112136) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122323) (lf 9150404801462079504412) (lf 972881985465417790) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002698) (lf 1130494775330652172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 1044949471886704648) (lf 3195149) (lf 3195149))) (node (node (lf 119857237680274) (lf 94565113888808) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161600707) (lf 864793390150582330) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 1103500666699710496) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 8781343814799604269076) (lf 3522871) (lf 3522871))) (node (node (lf 87650737709102135901454371) (lf 15435874344) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1679437) (lf 8486529200181396406336) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 134704671359064) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 7969714100451206758426) (lf 3342687) (lf 3342687)))) (node (node (node (lf 352267) (lf 15301640199) (lf 7674701309857208188966) (lf 352267)) (node (lf 8707709976289488486564) (lf 1026922976333217844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967054547) (lf 125359358771296) (lf 14967054547) (lf 14967054547)) (node (lf 9187586568371679461560) (lf 7969687068957837836296) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1252017190627065862) (lf 8412580074508629049372) (lf 7674755366246876266558) (lf 1252017190627065862)) (node (lf 102816351084699) (lf 7379562420672666271798) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 134702523645972) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7674512144379207122956) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 900819985864507432) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 134705745002532) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 127555161194516) (lf 3506497) (lf 3506497))) (node (node (lf 55528357437477) (lf 8412535047308448284716) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 116561655005256) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317522370640) (lf 118759604838488) (lf 202317522370640) (lf 202317522370640)) (node (lf 3391851) (lf 7969903251635556663322) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 972865486348386336) (lf 548875)) (node (lf 88859811120682653817520134) (lf 7822338316140471222316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1008918473831350348) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 138003608223812) (lf 2007251) (lf 2007251))) (node (node (lf 139275) (lf 774704901304713244) (lf 8781623050071129653290) (lf 139275)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 936845488643768328) (lf 1941725) (lf 1941725))) (node (node (lf 14563942549) (lf 9150539909450900865052) (lf 7969930299621600002122) (lf 14563942549)) (node (lf 12819325111) (lf 8265096208204882935862) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 138004279771158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 7969741114352389636108) (lf 3326241) (lf 3326241))) (node (node (lf 6375596055) (lf 1035933474257109032) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013063) (lf 126456320278586) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870068535266394310) (lf 138000521838634) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 7969714098252183502870) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 127555698196516) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 8412724198492798189612) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1130534361910591562) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 1116978477548339228) (lf 936859784979284042) (lf 5570224147)) (node (lf 34638307581975) (lf 1035947767908483124) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 1130517864806744072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 936823494653018120) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 125354795368476) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595545776) (lf 9150611981338590085174) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709622460577) (lf 1103472079396962336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391789) (lf 891789696731480076) (lf 3391789) (lf 3391789))) (node (node (lf 15100813469) (lf 1026937269984591912) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 9150539929242110165056) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 138001461411902) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342681) (lf 127555161210902) (lf 3342681) (lf 3342681)))) (node (node (node (lf 319495) (lf 954873077803057159) (lf 891809494383247398) (lf 319495)) (node (lf 95119232770189) (lf 981884780365135924) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 9150593986731289870426) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 7674476113383164837896) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836931262867980292) (lf 7527109337371195686940) (lf 972886383511928902) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 868404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 1130507969470382092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 102258474123304) (lf 1286173) (lf 1286173)) (node (lf 1017928978064261315) (lf 7822320309438543102010) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504023779) (lf 1130534359092019232) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 792723704303091732) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 918828887084269612) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1035933474525855808) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 16443572400) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 7674593216869081333786) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957888517) (lf 868363) (lf 7969930279830390702118) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 900825483422728244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564253847) (lf 136354475212896) (lf 14564253847) (lf 14564253847)) (node (lf 1007675) (lf 7674566185375712411656) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 105563585773596) (lf 1044953873557159998) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 8412580088802280210486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 1130534358286712852) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 103914386137229) (lf 1116992771199516712) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 9150539925943575281722) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229092) (lf 101166210785318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 7969849205141493235732) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 100067101294636) (lf 29140078338053) (lf 29140078338053)) (node (lf 1062970472298815690) (lf 1008916274808094792) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 958563) (lf 138004682702958) (lf 958563) (lf 958563)) (node (lf 3285391) (lf 1044953871141240858) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 792724804888477732) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 918828889097732140) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448841) (lf 9150611993433217990732) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 138004682096708) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 774704904928591900) (lf 118759605272664) (lf 647199)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481672) (lf 1130496974085505032) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17249018081) (lf 101164197117960) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458889) (lf 8486484144393913319452) (lf 8781623070961850581072) (lf 12416458889)) (node (lf 175926223028256) (lf 9150539923744552026166) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315872) (lf 1130494776270176282) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 101166882062348) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793629) (lf 918844280247222312) (lf 53328528793629) (lf 53328528793629)) (node (lf 119310502125705) (lf 7527172407557188288576) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 1130512369530224682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 8781388851895389683734) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 127554355232804) (lf 2483200005)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 123159530176596) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 134705745363024) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 7379517370382741323804) (lf 999913478297469008) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1026943867054456884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 138004279656456) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 1071931485487398920) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602263833815416992) (lf 136351656640566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191840) (lf 134702523744288) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375413) (lf 1044953870201716748) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 119853881704488) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 981890278997311552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 134703463399494) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 7969849206241004863510) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 14227767307) (lf 101166210383910) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 100062672109620) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308434414017740820) (lf 1035947768177016922) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456441) (lf 7969660047360073564168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 8412553052910864777244) (lf 127557308973136) (lf 10537312403)) (node (lf 16711688377) (lf 7527109351664846848054) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 1130525561656688652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 116553870114856) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 8486403096093294919738) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7010510426915794632724) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 1035922479140732972) (lf 15235113123) (lf 15235113123)) (node (lf 59928551661581) (lf 136352327729216) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307430383788) (lf 134702926594110) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457381) (lf 936849887898239002) (lf 3457381) (lf 3457381)))) (node (node (node (lf 81000834017446539126980612) (lf 819740897712603164) (lf 1071984265803972646) (lf 81000834017446539126980612)) (node (lf 1958065) (lf 1008911876090232884) (lf 1958065) (lf 1958065)) (node (lf 14966907031) (lf 15301689444) (lf 14966907031) (lf 14966907031)) (node (lf 208915397509228) (lf 7674584199774221926408) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10805764245) (lf 8412616103305648078876) (lf 936859778536783940) (lf 10805764245)) (node (lf 12953559213) (lf 8043681236124437119030) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 1130493676490096662) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939732) (lf 954865381221548072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 126457260597442) (lf 8486484160886587736122) (lf 126457260597442) (lf 126457260597442)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 972858889278619668) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464460) (lf 125357748158536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 1130517868430622782) (lf 974931) (lf 974931)) (node (lf 3408241) (lf 7969759139746015428640) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 101166882258980) (lf 1335443)) (node (lf 162730472685604) (lf 8412670155297269645356) (lf 162730472685604) (lf 162730472685604)) (node (lf 101553310987325458780586000) (lf 1117004865827848268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 1130525565549002822) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 864776894657495068) (lf 891817191635730494) (lf 5435957261)) (node (lf 837769598262853778) (lf 13690830900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777877) (lf 134702523547656) (lf 1777877) (lf 1777877)) (node (lf 3162371) (lf 127555697967112) (lf 3162371) (lf 3162371))) (node (node (lf 828750302433935496) (lf 8412724189696705167388) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389089) (lf 981884781439172662) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 138001058578458) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457321) (lf 909828289194442764) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 954875276826345512) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035209) (lf 8265060184905422045248) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1130525563669954602) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 792727002972241942) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 136347495333899) (lf 1044949473765752868) (lf 10000343173)) (node (lf 1351139264859291660) (lf 1035922479409578028) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1130534362850115672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 8264961085922410414108) (lf 127557845778520) (lf 14161240211)) (node (lf 105015777091751) (lf 15033172020) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1130485979237498892) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 864785690750451752) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570601027) (lf 8043645209526441345082) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 1130514567882424352) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7674521155976508391444) (lf 3506485) (lf 3506485))) (node (node (lf 6644080675) (lf 1035953265466703912) (lf 6644080675) (lf 6644080675)) (node (lf 13691871426) (lf 8486511185782886891584) (lf 13691871426) (lf 13691871426)) (node (lf 7315742821) (lf 114361021407312) (lf 7315742821) (lf 7315742821)) (node (lf 3211615) (lf 127553415708694) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13490004101) (lf 125351439925255) (lf 972878685722574886) (lf 13490004101)) (node (lf 130304007577741) (lf 900822184887795764) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 136354072559706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 7674521149379438624776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295408773) (lf 7379562406379015110684) (lf 936853181466968126) (lf 14295408773)) (node (lf 11585104751532957909018) (lf 8412553067204515938358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029609626) (lf 1130491477332590612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305586188) (lf 126450682724392) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681079912863791333380) (lf 918836585679126586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 134701180813348) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 96766955913236) (lf 3375425) (lf 3375425))) (node (node (lf 29140078338083) (lf 7379517379178834346028) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124497688531337228) (lf 9150503904843137646664) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927759) (lf 138002266783818) (lf 7449927759) (lf 7449927759)) (node (lf 3408231) (lf 8191210137324945391642) (lf 3408231) (lf 3408231)))) (node (node (node (lf 112710479093893) (lf 954848888546983964) (lf 936849888971980842) (lf 112710479093893)) (node (lf 1564839) (lf 1116998268757737524) (lf 1564839) (lf 1564839)) (node (lf 1108007568621060246) (lf 16643981418) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056381) (lf 7674593206973476683784) (lf 2056381) (lf 2056381))) (node (node (lf 10805764233) (lf 8412634117704157593628) (lf 127557308121156) (lf 10805764233)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 138000521674774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 828750301761896460) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 1035930175722176552) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 8412724206189379584058) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 1130514568285077542) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 7969903248337021779988) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 136352864600136) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 138004280098878) (lf 1007667) (lf 1007667)) (node (lf 3539313) (lf 972874287273410592) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p38280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd435b82af04e6345a94ac67f0cf203ec07b83308d671acc3d1517fa2fe145a35bc6b722a14a4e24f845e8d6f1adc59a52918ce219cc0a681490cfe19f400f8019016607ec12c817c8f67207c3d9528f8722109a35bc2930cd24a3c63f862b0c7a1ada947d28f17aa0b5c6ec82751b594a3e334929105264a3a948c66914ae0a3c947c75f05bd46868d08748a51b06b40a4528b85a20b22406c80f10191b6636c8098a5130b44198479d903e1e72943c631051e0a9293fc31324fe4542942c67324fe2d1a941cd171a42187c309867319e20b3c157927f15c14a0618e8d1ea4ff2cd41808bd48ebf0c543af8748a4fb15dc2f1527b851e0a8a93ccdf5080e380293bc673046a49d600f91b2a4e702cc0a652718ce219cc059816502951b7e36f88190d7549be68c85b31a4d49b62179138a29b4534647526b816646ca66fccdf24d632f40a88cc0a4d7055c0a98cdc99bf337c68981551985494e3189252a4d319cc16b82d50621494e1479252a4934924678817f19e5499e116809923ce1c92391c8170e45499601e8060a4c719c46cc91771b2d498633883c1249e0f1c0148074a4bf07042bd8212a4bb201c38b525b8e161af640386bca4b319c465591771951495e02680e6a4ab19c4203840b1afe45dc6be520d809a4832929c2a323260b7a928c8290e91388e2bd8e22a49f19c48bb83c119a20f9470d524d8c620a8c8d28650a497045c64b52498302061c68952479afe15ec70c46c790321b1a922cd812446331a921c6711a2e349c2bd91771a4944e63038677227220028e7ce1b08ee38d23e8c5610c0e473c3e852418bb6317291fc045010948f638a923b90321c9291cc17f02a6026403a92378da2205c3625235807a0212919c673171d48c633f867d01fe482e07c81768e2719fc33e803d007e05ea356c40708163862355c78101321ab436d46a18e261c6c35086ab0d721dfc90546a78d4e48be36a8098a417482c02d522d81320dac36a922b900e1dea914c04f00a235f2913c1c1041948966dd92218af64882911c671239548861a0836ea43b19cc155921d0621487e8fa8d34a43b0c7c6d6521b8ce2101c20592199b7a45dc6dd5217a2ee387a90ac05700060392909c04122a9483e9078098a423201c375520f8dd6201c36a520d81321b5435386eb01d9482e003836aa41301940338d18a40f346c0c38cfea40b205c37341ed83d627720f2c1e503da07a44ea51df809a477a901c04d005a028402b91c38132470c35c46f98fde1be2900c105090147fe13a91faa3fb09d46ea51fb84f6099a8ead1d50e2547e60c380e4a3ef09fc16551f582c6478a8f9c59d040147c640b8712a3df206437a51ed84f609aa8a7c3c70ce245dc1f28e251c2e38e402883fd06760dec8f48e410a12142c8a751eb902e1dda8f4c3fd00a2062c04c86d50d4e1dec1b451e790321b4a8f2c7070349478e33986710291478613a8336a3bf02b48eec0990daa1a9c37580e6a3b71bb43f78718a3b3039402b91d78dce475640b86b8a3a71c248e8c8190dbd473e4148800a39b029471c51cb87ca0f028e4c6ab0e351f9e40f87e6a38f1c6c04c86ab0db1080e3398671238907f60fe801b0405471605c814ca387205c36851c1808602128dfc671081210148dece2522ee38ba3fdc5e90d631ac43fd51bb8cf6186c30580410ae546e600e802303f5206e40d8676a36f19f430e860b08b946d620783eea36719cc338814ca3630d9c24047478c6e13cc22e46b58d6a1d1a35bc2df0e921adc4048650a327464c3a451af8c6e127433251ad83a2074c31346b38d66204a8d5c0f3059546a631d864ea34f04c40ac51a590161ce640f87388d5f203435787630629465e33b8519232e20728d1d15f00491d7e35b875ea3431adc3af8316a33f0c5c15b919d8ebe1d0e4148742a337082483751998f3a465e40f87c8a32b18dc21c849f09ea037422f519390521cda8c8c2a522c319dc8b0873a900b2014303479f901e1e7a3d8c7b110521bf28c7c7b90f9e1d428c6c79b231720a43d85189836214f28c3c701230b203c39d518385f21a528c0c5d107dd10de217843706ba005c3b688170d3d45fe406880f0f9545f60e681cb22e945ee175827b22e945e61a283bca2ef0d141e242ef8ce60bcc17751758ce60bba8b9c6430ccd1d5640b8754a2e30bdc34a516f8c8e0dda8b6c77d22d71fbc376516986ee161e2c085870c4d459e2e291658c5a159c8b1c6770faa45864078820a2bf07340e7862688fb191c1bb847ca2bb190c330515b89de0fd28acc6150c4211fa8abc6410ccd1ef640b87bc969313bc1fc49fd93fa0bcc5a45155873e01828a9c525085545463398b92a29f0da420f8777102e1e42241c4830c2e11f2298c6790cfa14f2291c5310a561a5228ec5230a3a1a528a6ccab098632ca8a5c5250a1145261c98376a28f0e4c21551458cee0c5440e881f0ec1450e27b82fb0d29450627b8694a27f19b41d685c1227b131c89dc6770f6244e6414881aa26f18ac3288561226b202c3e9c81f0fa544ce33685cf226308f4897c6770e661ff4411512d8c3a183c2ea912b89de1a52894c66d075a1332893c0b7017e05da892c62b091e1952329c62b0c7a194a21fc43d087e0092891c5c90bd944862e383d8a23f172411e511d8412087a327c62b0c9d446e20b841b1821) (ReplayFast.packedGroup 6 0x4912700c6130c36166433993210daa201c3bd91bf00964b247124235a3fa380203cc07904f209cc6c74079a57a19c41e280230ce647a4138823500f24bfe05192dfa62e488c6e24079846e4c3c3098671257a45dc30d8599078246fc0c5812b0cfe19f4339861d1baa4b7c9118079090a11ec08180fd02f2337c46e407980ca012c04c86d1102e1b1433883c1078e04c403c8ccaa5bf19f433d867307f2020c991931ca3d34af433883c506724c3c9708da523d24b7c04d92fea64704c4990cb930bb62e3a98fc02900ed4c7649c930b8bb624d296fd30f237e01940c5804b01321b54403877b0da2205c36286130ce24af48bb861b0b3219cc9708d690af62e3c098930b25fe00a496f8074a57b130c95e930d1be94af626192bd263309cc6de52bda61e130c717931d1b320b748df818b00ca012c6bf84c10132028469f92bd055e4c6497652bd85fe187c309867315ca0b3c08082c68983130c6bf867305ba2e4c2d885ad191213040c586690dae1fbc3ac92bd06114c76261931b84e236f298cc1011bbd4b66713867d0cf219cc29c92d91a7d4c5635e8726a61f4c3c13b8dcca61f4c3c13b84c303160194338931122ee488c1e28339262e178c2bb8dbb0d4f012c20486a726294c5e04d8ccaa62b012c3bd931386d60dfc6da531184ee36f2987c277098619c46de9177078a0ce46e291e91b754c3613a8dbca617012c1c1836ca613004c1b451e980ca028c1c191e8a60f02b496e53058a5e10aa981ccd7244638d2980ccdb244638e2961cdfb1bee333c26192c2a5ff367c6648d9b0986488c6cc52fd9c4a34f4356840102a6493a97dc00700b14be66818d0725ef4b2c1db52f58dae1fbc3e186d310321e146cb92631a66367c1d983c70a02142c288850f1b3636741c78424a5e719c4339929585ba2df2670c6711a6633846cf8501033e4a545dd46db8db60262978c2dd25df19cc96652ed9a16130c68352eb9c82130c8de52e99a22101c68352e7900e1bac96e52e5a4c6101c6d251bd8ce246f2971c6711be637ec8bb84c31be94b8693184c31b3d4b7e1e383c099c334cc0a88ce0a5bb012c07352db8162038296cc51117094b5e08f926fa4de34b21dbc5b3076d4b561b392d38c26187424252d18d7a1e52967c15311994b362d98b92a5970b74009801502760ec411752c986d20dfc70b52c7a2ee38aa356c6ad1c4a100c71752c58da20262961d2231be94b066e985831b75485e90b8e2aa57f19c46cc84c318b147662bd91d8a57b0ac41569138a38f471c10652bb8b6631726accd9125163562401c81f1006181a95ac6710ce64ad41808b7ca57319c45dd52b7815a039a90ac04b043a00b402b4b1f8bba2c7a8ecc37f06d51b0602586c10f8a1c6c1058011000a4762360c04b0d821bbc90a51bf881a46fa95ac67116414ace02580eaa56336bc1578cfea50302b40c3806705ba0abc09a9281255f484437b51e7802e02648f386a28e571f1439552ada55a34b2945c1cb25154ab616e8da48ee3201c3b852ab84e235a23c0c75d0f011bee3ad87c50df548de91b8098a553072c0fd52a78da60262952cd8f05ba36ba949c6b706314a2e339824504694a16025809b00e60164941c6bd0d914a0605680e4a47f0b741154d5580ce08aa6a8d1b3016605f208fcacf19ba047c8fa86731726354410182b31aaa291433f861f0c2619a433d925305fe0b3c13c827304d535568d98019003e080c30f8613046e07ec6aa827504e60b3a6a8ccdd1392076c08f91f50e922b3c0f18a448e9319fc33d873b84de09c4136471f8e76203c3b18318823f27241598cdd00a6047c3398b93159e080c30f86131aa20b3c102828f0c621d24151873d0ffa1c7c10f47498cd227241598cdd00a6047c3398b93159e0b5463f82030c3e184c6a882cf051e19fc33d81db03c6291491f88290e920b84112926b84e6099a91fc6310e6e202415286550186121c0904d518cd20bfc15f9253043a09d46b6411f840649ac08f474b903e1d2a689c04b014206040d180e519ef48443854cdd9a36344c9408d130566187c309928b1a2633dc94a8cdc9a3f1e643ae86ce9a2709d467b8cdd0566187c3098273058e03ec94146cd8e561f143664cf78566347c1688d13020233dc94182731a35344e68d867f0cfa030c0bb893919be343c68a8cf704e60acc68f82d11392345c941821d020a323a687c259247d33de13a8d1a99e306b40bb4c85836614f235bc80d0ec50ace33f8d13032619f467882b302ee24e466e860b0c3a2b3c065929318890ace4e486b719e2344c59a8203056619e433f927f250a0bfc0c98333236600641398cf9041231ec9488cf7159e08740f58c8d18ee343c2ce8060856719e433f927f250a0bfc0c9833306620abc1598273032619fc33e86710ce605240be8669190a0b5c567929118fe35440f18a45010630842e392a38ca24a8633b880b103e207294fc73d253b1ff438f4d138d6e49fc94282ff0cfe19e459a929d0666344c1018cf3055e09cc698529d99e21adc93f9285253a33a41938ce4a53b1adc93f92850ce219cc94686b719e249fc9428d1f0cfa182c30e81ad1272046c567845f2537032c62252998c261874242810308f54a5e00c803d02fa052a678d26b0d6e49fc94282ff0cfe19e4678832f021a0cca678c6b705fe49fc942929519e2)) (q (ReplayFast.packedGroup 6 0x473c1dd840b0c26186c2cc8065229e48ca1ddc40b06ce19c436886d5102e201c3c8877b083e0da41b683c706720eec92351cf87060d0c13b8235081619c403c85090a160194025834106d21ddc3bd8817100e1e4436a841f075a45448a7c13301312d5e36a88070ef60e0c025834106d11a9e8f49232868701e4338861f0c2619cc17f83430142026c05192b7229e0b743538273249e2d5c8a58d3f1a7a34c423b8277059e33cc6a782af0b662b825abc2ff09f2187c30986731c4e473c6898d81059e0abc13b8ae10b6638e2353c0790686028404d80a3257a4adc8a782dd00a619c430d86130ce60d9c284827304ee1a9c98085992446350c6c085210af638341d18b56a57b19c466a914b19851a9e1b386710c36184c33982770b321a9c8a58d3f1a9e34c42d992448d4f389c71c85b30d4d4ade3388d35229637128a7c6711912452c1388d32991309c46cd46ab84e23692353c3670c36184c33992bd1b010d0e35382dd06861aac644914ea4c3100414091bca29f19c403c9177229e09dc6dd514f8ce245dc1d4812b0cfe19f433991bd0802493c70d806b22964bf40bc88dc99131aac03c83430d4e0b7420583fd191219c428483c105ba09dc6e29223229610848a74e0d870a0dfc706514f8cfe19f409581790ce636d46658d3506fe4b3a644c67100f214241e08065025619fc33e86731c2e453c9808e3906fe452c2108d4f02f24b3a355c67100f20d0c28483c5067245dc0c480650096026436a88070ef61bac3558c89256209cc6dd4e0b8712107a644c3430ce201e41e291770a120f041e383390d4e01940c4804b01321b4440b87910daa201c3bd86ab1c0a00bc36988190d461b1428581c10eb2005c682812f08da498470e838d083d1aae02586ab06d20e141bf8e0d0a3e382a1a1c6a705ba01e41a192b71912386423b93191a0e0bfc30f86130ce635fc16792c3855e2b92644c0790d4e0d0c95b82dd080e0ebc644828104e63752644c6730ce2142417f861f0c264b0c13b86ad1912363423b82af059e2b82961c2ff0cfe187c30986790ce636ec23b82cf24fe2d1c0d98332a56f0d9c20193110d590d0e353818900f2019402580990daa201c375834325864bc470c8477256e341a961c34300ca062402580990daa201c375807925920a0496152c980964adc64452c380f201940c4804b01321b5440386eb25621d64644827724434b042f14d13a39e3422644ce2508ee34423acc18900ca1d621a1c6a700ca062402580990daa201c3bd86d310320b7403c84f90ce219a468992f1191214246c2834306d136161c283831c52147c71343438e4a019400a8343045e16b489e4d139b0a344c1408e2e9a271a9c03281890096026436a88070ef61b4c40c87250dea01e433892cb050214241b483850706344a6c2cd851b7a1a9c03281890096026436a88070ef61b4c40c87250dea089417f92cb050a49f41b74d859b0a09dc7174d858d4e01940c4804b01321b54403877b0da6206439286f500f219c496586ab0a1209dc71c83690a3e35ee1c28e3e9a2738e428f8e3e8d57012c91046a7831201e403286710d4e45dc3558d1304fa09c46dd840b1ba9344e1d492630816369413b8d8e8d5719c41e2833922ee012c355827904fa09c404c86d5100e1dec6ea8dbb00960da41b7837f0af635ea355c671078a0ce41d4804b24c61aac6c246a79c1e344c353840b080e4c6c97246a7831201e4032804b01321b54403877b0dd61a9c13c8d992586365c23b92b719f54b0e13c83411b0b012c338850906d20e141c18d84a4430e0c1b446a79a2601e46ce82710d4e01e40c480650096026436a88070dd64884958c04b1afa11dc95b8cf8a443012c04c86d5100e1bac17f8dbb1c3f11dc02592b101d633fa353c1891b7a019402580990daa201c3bd867106821a9c2848369070a0e0c6c1cd830a3e3602353c3410096026436a88070ef61a9a6cec0650312012c04c86d5100e1dec6cc8d691c3e365c23b8d9c9c3f012c9104d1380f2383c17f86710c3e184c3398da51c5e09e46c68e1f0d5a0fec1d784771c720b3c688914b24fe02b41578d4f15c204c46894e1f9b4a09e46c6818900ca012c04c86d5100e1dec70f8e2508ee1d646884e1f8ce20d0470f8385070638fc71c851f0a11387e02583689c1f09dc700c27d1b1d1b0615786c09b3b1d6467d4d859b36147c6ce4759815a0abc9064079a61e01e43ac8d851c0237ea6c2ce0f00ca06246c24e0f8136028c9814d859b9a19c48bb8e0f1c82387c205804b01321b54403877b04e6390470f840b009636142bd836c9c1f19c48bb8e1f06fe383a3acd30f00f239047158dcd04ea37ec1388758a57b1664922c57b1719380613a8dcc8eb34bc46cf46a78af60dba03cc079261e4af435387591c02476613f8dae9c0309cc35347598316019416e827325fe19c41e28339004609cc8bb91bf0096026436a86d7100e1fbc3bd8759061247647008dbaa3b30aac2bb821a9c03012c98946a780f24af49878e010d4e026c05192c304ea4b7a353d30f257a01e470082350ce20f1419c9177237e062c032804b01321b54403877b23b209d46dd86a723d315ec6b651d9a61e08d402592e31aee47646f84e018ce20f1419c861322ee186c2cc91bf03160194025867305ba380404c809b0146493c9808b8f0af6) (q (ReplayFast.packedGroup 6 0xd9c2bd859918ae2ddc5ab82250b6608a46de8a29244609aa682c78505fe176490e4785877601e4032804b1b5e062458f8dd501321b4c36a86d71032201c3f786f50e4a1e1437587c31a0a36ec1db8d1304f24bdc6c74d139b5e062403c8d6d1c3e14146e64d0587762c7c03c8d611a792c7e1dd80790ce219cc13e8d0482770eec09d83fd07f60eda353c2dd055e2b6a1dbc671243104ee09d83bb0d4e2c7c8fe8dbb00ca04ac02583b70132062c90384771b990ede36988190f0a0edc5abc27b1b1d0ede33891771b7a01e403283b7067a36d258fc3bb027601e4032804b1b5e36ec689818904f202646b686d5100e1bac70f8dcd031201940258b1e8d4f04ec1dd922082770eec03c86710c36184c1b3813b0d4e09fc8fe859916ae35b2353c3bb00f21a9c6b0c2791a251a9e1dd813b00ca012c3538099031236ba353c6d5100e1dec3534d3d86ce184c30d85990ce235b45ab8dd482770a0c1dd813b0312453a09dc3831a7a019402583bb01321b54403877b0da6206437a822500f24a9409d4d3d87763802689c6710ce634169528b7c99a34bcc6d743bb84e60eea58fc0990dae1fbc3e18d048da306240c58dfa877709d41dd80790ce209dc11a85011be645dc6fa82712579140611a8d951aed0eee28080790ce2187c309818907761b4428482770a163344479917708ee0b3c97492b51a2649541578b1e9a2719c471c92c922961b9c6a7881725bd23ce338850900f204ac33f867d0d5a386c1e092232296147c21081791c0a4bf470e838b11e53346338850900f204ac339836708161ab471c83c10a3e10841388e0d255a2d42368c67104ee46fc720840b080e4b1c96543bb83121404032804b1b0a09dc04c86d5100e1dec37583bb1b064ac46c2850103120194025807904ee026436a88070ef61bac1dd8d830da2205c38386b90ce2142428584f90c3e184c3ac8d132296334423b82cf19e64ad40d44cd19a7a069490a814f02a635846878cd0877719c4284804b1c724b2428f8d7b077536160c480650096026436b87ef0f8601e43388673252a47640c48d0580f214125abc57b18b114066828b571aee140403c8065009609dc11a8d851b2b19c430d861306ce15ec2cc8c589afb1de46acc8190f092d5e5ab8d0587fa10041fd827723792d5e0c4850100f20194025867104ee026436986d51032201c37a87250f0a1dec37586a716ae4b24958917708ee1d6497c82711b392d5e338827700ca062402580990daa201c3bd86a70da620643c287250dea1b4440b87910d7214242858d7d1c4a1d64682846d1c3a0e3420f83c716ae0f0470c4b5780f201945ab83b704e2365a353c04b07060eea09dd3090275140603c8065009619c43538d590a0237ec6f9818b22ee37d413b823501321b4c40c87851be249226acc67107fe0fec90b45018d4e01e4338867304ee4b2c2808b7d05ba4aaa280c67100ca0624025809900f219cc6ca838d1ab24a5436b87ef0f861b4c40c8785031201e403285009ab30de403281890096026436b87ef0f861b4c40c86f500f20ce4009801506ee04ec2bb82dd238e1d6410e85051ab238f40848d0a9b2b1b4c40c86f50da2205c35c818900f201940258df91b2a0b7409d800300b1365636988190f0a01e4032827124c60ecc1e48d94a59719c430d86131c4a16649208c58a57b4aec6c95249876e0d0a6f8c67122ee37d419e8df08a0347642808415076609c493151d984e2367a6fcc6d1102e1ae402592fa96af0624032804b000e4b2c02d8d97043a4a2c6b046a780ca012c1fe838304ee2d5c6fd818b0d4d2d5e13b838307fa019402581890d4f026436a88070ef60eee1b3836906da0ce41a091cf248e38ba1a1c2711b2508be02591d880f301e41a1822f0142028c3538275256d08be117827f045e0eec1a186711be645dc14092791bf108be5ab83bb0ce201e4095822f257a37148a58dbb08ee492490d92cea5bf1c1c0d452cf80ca012c04c86d5100e1bac9838cfea57b09d411785d907760d0c3388df31bf245dc93c422f868608d4141822ea43b0a0c11a422f80f20d0c338850916ae0eec28580651aee37cc353917708ee09f40bf8df51a06364c6fc83af015a070496e86e70dda205c3f787070e520694098822e96af103c1dd867100f214241a1867d0cf22d5c11a84011bf209d46dd847708d614f4032812b240e33fc056921d241937e61dd8079068601940258d859be611dc68180ad030e47725abc2771bf10eee03c86710a120d0c032804b07763614140823504fe102c5ab86a7070a05fc927c0990da21b5440b88070d721dec8ecc059000e0da26c2c3bb1b0a0d0c03c80650096476411a840b1b061dec40386d5013205fc95b51e98af648ca353c6710d4d47666c28df98686453a5abcdf70a3e37e2353cdf7229634e21ddcd85068647641c183fd1b0a19c403c85090a160d0c032804b229e08d4353813301322d5c1dd46a78c260d9c30d85990d4d453e1418dae9b0b09cc1a1807900ca012c13b82350816453c6c1877b100e1b5404c817f1b0a09d469c4d858ce2452c13a8df69b07102c1b386710a12012c6c183390682473c9238d8506d9473e33883c49b07102c338850900960da41b783850af6360a8a7c34304ee08d48a7857b04ea35da8a7c04b00f219c4284850b06860d9c13b82350706) (ReplayFast.packedGroup 6 0x8d42d98501072648c4932891902a6333a280cdfb1a7219f433886790a7237dc2888c4c898311dc1b3834324120b7428092f11afe34fc689804f237e4bcc96c84c107260264932809d19a5140623b836725d64bca158c2ad01fe184c30d8599055a19fc33e8673056237d46bb8df3046a14042bd85b3171a04c490589308563184c30d859905ba0ac46bf8e1923d238ba158c2dd0c26186c2cc867d0ce219e433986690a1211b429e82b11c8a16cc5c68e231b1519a616e8673259a390426192f2868749bc66e42b1873e16948dd8060855b01e4338861b0c2619cc64a8ca3195632e416e85b316f2453423b8599248a32a208fc0791922029465740e780f2325c07f8d9904ee36942038d69009e01e464b8d19241219fc33e86710c36184c69980e7013202740528cc91b3600f4932839f0726164471192bf1b3e1424210920b010d039e6d284071ad2013c36a88070ef6039c23b8d97068225e41b740e78dae1fbc3e186d310321bd46d284071ad2367c2618ce1026e365400992f480f319c433980790cd20ab4158407981ce09ec1568079023e0d0c3bb46ad8fde1b8a1a1c28301cd0ab613a80e781ce0ab46d740e7855a0d0c0734669829a0ede01083c4868701e48e780212366346a073c079023e039c1a182791a52080c66880e7068609e469486710ce6053405980a7055a19a410186e70096014c3568e191a0e366403383b7013249848df8e27145238aa356c0e7068609e469486710ce6053405980a7055a19a4101804b00a601a43c280990d5a101420383fb1c8238e4514d14b08d604823c2c079023e09e43c243b7a5ce1b521a1c2ad0562080c1a182ad0dce0edc07382ad0562341403486710ce6053405386690406012c04c86d5100e1bac0258cff0fa3315c6b647858daa201c37592dd0eff322468847779b7a363c2d98dd48dcf0ab415886710c26080c1b3861d0dce1c6e66085088dcf0ab45f582b08687063467f40e78bc6039c15692c08277063436040e785020d9c1a1820302760ab4334827d01ce36f209dc0790ce2184c30e818d030604ec67985090d57148424046698142487c98b40e78682100c03486710ce6053405382030096026436986d51032201c35186eb1b1e19a40738cf88cd319c4339814d0166029c02581c1002e00ac6724343855a0ac603c8d1a855b01e408f86710ce609dc1568d21046a053401082b10b660f146fa42b186860ab613980790ce219cc15682b122ee0f14692802102990ac6156827700f2047c02586710ce634ac10191e3029a053c05380b304e20ac435586690b6635fc70c8d0719d611ac157802b1c5203a437388170dba03442288e068cd3080c6cc8cfb031a19a2355cd1119de38940c6802b08d6335471f86e7102e1b7406884511c2d0ac613886710ce60534053820300f2047c025813b056219a49318d7f1a0e070415780e50dda1fbc38c85db042519a63388673029a029c1018079023e012c03484070b6635a467d82af01ca1bb43f786d70132028404d8d3323ea3322158c079027619c4339814d014e080c0258da51c82335403391bf0dda1fbc36b8a2901310ab613b8079009619c435583a907820f141e38021067246cc6918d2d1a2e490c017837f08160dbc3bb87790efe205c40c87c50eda1a8c38d835f06ba09c403c811f0b7e150c640804b0cd2482468c81c1244e497c00b821d05620ab421987d08d5719c4355850906ce09dc309861d0f0a080c660c4a509011e161b386ad00f2012c6968d171a4e34a42bd834125160dbc68a877f037208743e2871b04191aae30982770c360d9c2cc8079009619c409d878507520f1401083392366348c696924306fe102c1b5886d0ef6201c36a809901361aac9118cc08f0b184c13b83670c3a1e146954a298142026c5144d2b84e234a603c92d69a17019c90648f38c26186c1b3859912f223ca66ac04b1a22315c6c64cd1831a34446838c898b6633ea62bc2af01c92fae10192d49453353c8fa8cda92f336942bd8d6891e735a467d82af16651e1610184848d5701e4050809b0146350c66a91f51a510eee8f586b8827706340c88d0b040634aa03cc67100f204ec05183bb0d564c5c6e29223261a0a0c8fe8a291b7609ec6c785b3136e01544798bea8d5709d41ddc0790d56334413986ab00f204ec04d80a307761e143388979199e08d49118df50b662ddc4db86ab077608d403c813b0136028c3c28ccf244637d42d9867100aa2fac1c88dfe96ef35dc11a86710c36184c2cc8df30af6315a3ffc7ff163f1dac3b4831892f32ddc355c0790276028c1dd87850ce21aac6c782791a7a36ec4dc813b00f219c402a88f317d91aae139813b2556028c1dd86ab00f21e143388d95259609c44dc813b00f219c402a8bed0722368a3c2c6710ce637146fb929519110eee03c86710ce60eec13b8e011b5e0b743c28dbb12f204ec03c86710ce601545a888f38722374a3c2c27706ce04ec0508d3501464adc94c43bb8276028c13b8dc482770eec3c28d05050601e433886731ac24a543c28b1f237e04ec3389279046a37ec8bb840b11e535ee95a92b89ac31e141dd8e0f1a09344e33892169a0b486c6ea4b7780f24bca5abc3c7084d1e1609d83bb00f219c46e287851a0a375451483b704f64aec6c74a2984fe35b46ea867f0ce2186c309867b0ce6)))) (q (q (ReplayFast.packedGroup 6 0x1b456b8061009a026413c82030256184c30e8ce505021ddc15982ab01ca1bb424087ef07261b5c35346d5813213040364343813236bc04c8dbd00da0264101861f0c260b3c33c867f066619a408e8ad70c1601841a1839f0cc20b621a1c203068613040c686a704060d0c3388673029a029c36a46a780d21a9a36ac18d0daa201c37587d08983080c67f40e58152039204cc27304e201b404c82030c3e184c1678079098219c4339814d014e006400f91e323ea04ac15982030cfa182c30d86130cf627cc5148061035a1c9413b8b5d073e0e4c2b683f70b221dfc100871b0e92358c7178cd3248e08e44f44b5d868619f433d83f50e3636647178d071c4e334c033818d01ca100404f920e8eb31d646bd47258e4a3402514c079194127ce08b80791956325c2d982771971026603680991bea09c409582030c3e184c16782b31b2616cc13b82348da727cc6bd41339b2216cc6f7409984e201b4101861f0c260b3c0998ad700c209dc09582b30cfe186c33c861d0da60cc451481d901320e4c1ce8123069e02cc0124ad7807e2d7204cc2030cfe19ec144826d24e200f40918061097a0262514c6710ce649cc56b46d38266044408e86d314522d7633f867d0ce219cc94b4a298406184c30e806111e70e4c240477f91e6365a38dcd7b0efe0eb45148b0a8da704cc08e8111040604ac159860b0c2619e430e92910da600f438d82d90cc22cee07684808e37044410182d701311b4e33f867d0e35026601e8b3b1c5a1dfc0c68da30b6633bc36980a901312cee305861b0c2619ec07685990ae6168a56bc67f0cfa0a2412c871b82fa478a04cc34300d21dfc38d80990daa201c37580e514530abc6b485b31b1927ce1d68d010e4a2c2a3acc3ad16151c961578d74868701340278cf8826704ac1598079195609dc65c85b304e2325a036c13300da09e414083428983130465146e7872e163a099c1331b5e04cc6de806d02661b9c3ac872492f303e42404785839208023bdc0ef01811d6616e92ef1ba91c9613c8d8e8e370fec2038e388dcf0a0403646d3a39a353a368c3730901131604c86d70fde1f0c27f413384e601b6099806d1a3504ce099806d1b5d0ec60208060826701b4099822b1b590ebe2629138845701e408b8c9c826701b46de806d026608aa156c0ad18ad08ae33c867f066601e433e8671193a35b469a8d051baa08ac6e682ad007a1424252853d0336184c30e848100f232740828dac855b013c0c480651996027404c86d5100e1dec3ac8cff08ee4892115c61f0c261c6a099c27d0265066e1c98060826701b46de806d0266066c11582ad0dce19c48a584c3022e37aa156c671229601b403c82ad229a0404368422b8ce2452c6cf84c30da201e4925419b80da35b40368133009e1e1433c867f066619c428489791b1e0b7428f8079193a34d46e589f3075e08ac1d8819b1b5a4a040828cfe876319cc5a383ad167610846da85e316720df496043af8c3e184c3398403075e36ec5a38477059e49fa115c079193a070416e804f0312019404c87590da633fc40c8725045608dc1d849f38c3e184c6bd80f3059d25e633f867d02f2363c16e86731a6a332c0a988dc908b1b5c04c47858cf219fc03683330cd2187c3098dcd0e37130c3688d7b0deb04141674133826601b46b6413380da19a409981171b591b9e08b86d18cfe187c3098679058e0cbc6bd413380da19a433e86710cf204cc36885090dc7129429e46d1809e06240328d8f05ba070435386d310321bd4392822b046e48d41d8814f027204d405692ec8d4f37141fd8099014a34d21d8d231246904ce33c867f00da0ccc33e86710c3e184c33d83f502f20ec4284853d08da0b3c09943b18cfe19ec135867d0ce219e433985391b1e0b741d884c311a62d745b98b3f13e601c40cf8cc28cd301e464e4501823211fa260c1171bb10ac625c853c826719fc33e867b0ce60fd40bc84c105ba04cc28082af1b0234c41588cc68a0319cc6798d09056232fa260cd9b1a6635a46648cfb0796054c15788b8876319cc66b8d4b1c6a0ac60a983cb119d04ce338867315c22b6c1d68ad680db09c403640ed87320182073d23700ed01b630d86130ce601b413b83430312061c3688df51aee364c11a8d0308ee16cc2cc8df316ee15ec0998b8c80db482403c867f0cfa19c433c867b01ce09dc1a182b10cd201b46518df5046a16cc6ec811701da1424235853d0726018401f8041007a1c4c66f826d1aba333c11c889681db01e465183670ce24b8c280839300c200fc01e871319be2462036c61f0c260b3c33982dd00da35fc9618d0680db187c30982cf00da130415792f11a2101b616e86710ce6211456d8ae1075e1dfc2d983b1015a36340e0875901da1bb437587ef100e1aa439486f7002e08ac09a802700da08dc0a7808519b519a607392d30ce2184c30e871a89834bc46c642b184ee0d0c30f861301ce0b3c03c8671192e364c6cc8d6919f63694157840705620d9c26087590cd2452c1c98d33013a499466446698ce211ac2848079192e19f433c867b1b3614f404f8cc907de00f40d78086898319c49708b208563186c3098d970b3225e459942ad8c3e184c16780790ce219cc64a8c8d1946453435340e781ce09dc1a182ad01fe039c13b8343056211dc1b382ad0ce213046fa8d3925c6) (q (ReplayFast.packedGroup 6 0x3646405864e9b1f203422a85f70c9d363620c85c707b5362e2a98551004936160a08d83888213726c0c2f30d2935fe35b83169af7037422f4d77819605726b4c7eb0e21358e33b85f30c9d35863c687b69abb0a3c1704d4f80d2019c69f4d4ba542193a6a1c06500c6067c0ad4d3f8a8616e269ec42f099934e603484070f0534ce00c81fa9a631a4434983ee9a5713a42704d2985ba0c22691cb490781348602382009a2b34840c38d149a4334847c3818f1fbd34860c6818903223e2a68ac18b03123ee21ddc36b0776016a689c031009a027468980e5240a1b12689c15700e53446278817c9a1300bc1bf836b1a0f0eec02c4d03807a021a680c0b9028933fe2ea83f68a7712e429ac53b0d0a14d267dc0731986069267cc44109ca141c26d4827816605840a2452380820e84030432b8736209a192c4f50d2905b61a483470c4d05ae0b6816b06560c9434a416b82d6148c1448083085133ce21c845c991f097c6474cef885e131a105c1b9242a47541054ceb87fe1e0a191c3230d293396014838907aa338602c8cdfa50601d266ed19d0629336e90291e499af14940da4cd585ba062409a4cd18936333e21c87469997144c20f4cc986760da2663c1a500ea330e363870899831b8436446cd8052026c3664cbf87aa01d265cc6b9240a09a265bc2a319671ce4658c761062932be28981a49957495c8ed8212995345ac00b426384c6098434a43eb82e20fac0434ca78ede0f1c1af4ca38f064792650c51f0855327622880d0992f45f40fd4c95a4ae4abc09b4c9186760daa647c3ed011109a60c380ad24ad0996134869104c932362e287ce8f231e4420f4c89a2c61592640c0730d921af402b46cd80e61b341164c57a422495a5f5c6770ed20c5a5c6c81d0f9a14525bcc39907612dde3c7881c905310bc1a98452904f197c2d342cd8c960b3a162c2c50c320b32073c06301cd10de04e9238886b10d421b46a180a21a82412c181240511f623e847e90470d148b4482180ce48fa40fc0a31c1520662068504902f018c942480f8c664572403c63322e52016339917a81cb0604072480183024b723fec063263d1fce337925280b7012c02d40578096015a02ec04b00b9016602580588b7319ac2dc45b78cd616da2dac66b0b69132e33684ca898f19b426345638c5a158a2b2c62d0ac904d603281348417013c105407780c601da03dc06300f508b6033822c826f019409b436b80a20daa039c06300e50ed603483b486d301441b4436f80a20dba1b6c05106d904e60328138841f013c1074213809e084a106c04f04190846027821081d3013407440eb809a03aa1d9c069076501d603180748fe3106489042a78c620a9a152c63105490aa631882a888b318bc22c44578c5e115a22ac62f08a90a8e31882a28ca318ac32844cd8cda1332264c66d09910b8633782e085bf19bc16f46558c561952229c62f08a5159e31685668abf18b42af45618c5a15821a1c63306851fbe4078804838f203c0e347e1901e1f823a2c80f0e891f5640787d48f9f207c400472f903e1cba37fc81f0dfd1a9640386a48f57201c3d546e1900e1b823c1c81725891a7e40b869e8ed7205c3c147698ed61da23a9c76b0ea51d063b587408e6b1dac39a47218ed61c82382c76b0e091f363e787cc8f731f3c3dc47a38f9e1e8a3c7c7cf0f1d1c0e3e787028fd71ff43f547e38ffa1f8a3c6c7fd0f191f5e3fe87d68c0f20a430347e590521f923eec8290fb91d763ae87f28f8f1d743e347af8eba1eba3ccc75d0f311dd63ae87748f8b1f143f847c38fde1f0a3d6c7ef0f591c363f7870c8d472064351476f90321dba33bc8270ced207641286769003207433b4711904619da354c8210ced181e4008606838f1c440e340178d52005a352c6a5002d1a8e35180168d3f1a7c00b4b5d815a01348fc46d382fe1b4a56bc63124f527ce32191ae93d318cc8ab456f8c6a15ba175c67305d51986319866088bf18dc22f44dd8ce2137226fc67109bd138633884e089b719c426d456d8c6a15b22bac6350ae915c631a85708ae718d42b944658c6e1192230c63708c1117631b845c88c718dc23146638c66198a333c6330ccd1996319866485db19cc17642e98ce60ba2271c67109c51f461d481328eff01e492c477780f232e23adc07919651d6603c8cb08eaf01e4657474980f232aa399c07919511c9603c8ca68e3701e464b471780f23252379c07919211bb603c8c8c8dd701e464746e780f2328a36bc079196d1b562e886948da70194055815102691a9e34e86948a031cf40bac7fd0e6505ce0ba869302e50d0e253915c855b1c9c40386eb0312013c15643358f8a1d6a196c717100e1d5a159c3350d0e0cb2115ccdd0ce231748a88131127104ce13a806c8133205c379406d8456377c353806d040608ac095861f0c260b24159809904f20a04099409980da04ac30f8613040608ac16482b30cf2026433f832f068619a433891f50cfa19ec30e87250eb20fd48a58500868708ac6ec806d013208ac51483430256187c309820305920acc33c867f065e1b4c8d98ad70406186c309801f0166086c091828100c20e84373434380da2b5c11582030cfa19c433d8673029a02cc0918061073a0fba115c09904560d0c353c0991b5d0d0e04c8dbd01320d0c3348111023a026433486d5031a) (ReplayFast.packedGroup 6 0x4e5e0f181e7115521ce439888503e221d22c7c6470b1d4e562e5855ea72713dc0be539182c6021a9c7c163028d4e362178452a6db00c49b6538b8186377a9c4c6af0ca938b6716851aa70f135c0a3452d8a5214b434a51bf9aaa1cac8df5385a2da0dba9c1c15702a23bea9c0c3190a361f343b3537f83024df60549256a6f7063c92b53798d6e19529bbc5cf0f9d4dd62e28676a6e7055c04e8074a6e300c40aa80d0a6df1b8437b536d82ae331a9b5c031013a33029b4c62108c54d9e21c8462a6cb153c2b6536390221952194c4ff0f8e1bc2191c32906451ace3598654a6c31d04154535fa4ae1bc43e38502a34b19448d282a4a21b43d41c5910ca6bb0dfc1c29102a6b749ec2b35359870643ea105c21d04154d5e1c0837d1d5d4d5675e837d1d694d4e21c8e0aa6a3471c93c534f8fa21d229a6cebf079e393a9a5c141052a0baa9a4d283250d4d1e10e902aa68b0de42d453438bf20a920e2c1c50386181a9a0c77d245645ac917800b24ad4cfe2a185bf0ac14cf62a7856ea677188430a8480a67316a42d3854f0ae54cde26b8508886f019421b45978e720aa22c9c5970c2a164a99ac4f308c933060ab8cc0a66710e42798462a663175404183f8a65f0d041d951df830e477a996c80b26571ce4151532983e217342b34cc180ea330406843bb802a00141dd531385ea4c4a993c02f00b20d7c3b786baa64b1ae48f58368a647174c34a532188a617146f84cb7851a32da98fc7610631342619d8d08a63b383c98dd27b05454c662208508a62f1dbc1ae4e1785f6385a989c4eb028205da988c73905494c3e2758694a61b48949435309843a407a983c54f0b2908be35f877d070608ba981d1490c9605b2350c6a10419467e0c38189233d46768ce8316a603188431281d8a5ff0a5417982eaa5fb0cec1be8368a5f70fec1e483b306ba4be63b88786a5ef02ac0aa813689ab13540a6514185ea450297ac443069a189a979c4d722f14bc60c380ad02a2325270ccd7f0ca916d638887eb0b691ede3f587b68f630bc470c415b8f62056a977c43925db192c31352df8b964b7a8b8c69b22e14bae30182a6a5d30d5c973c5430abd4b96079864b25224b82971c5f70bf248c229cc4f10a714b8622084db1bf2121296fc3550abd4b7696e87d70ac217d43018651234a0a9a96ec73d10220a9c96cc5f90ca14b5e14191fca5ab17140f582a70e7a1cfc3eb87a30ac2180422a52d38b8a12241ab8dea889f18042278564a59f1fdc2f652cd8d221a3c0bc92cb82ee010c04452b18a9e4ac2964c7110f1a0f7a5bbc64b08f51fc65bb87f0a58f176c2a285b4a58b0bec2ea808304d54b0e0ed925f8c62497a960ce7b20ae0dfc82c52bfa08a416c2d99064a57b1f543fc52bb8a9e0dcc2ca52b983b618c495a52b781860a9a95ac6a9230a0a8a28cc4f90a314ac62ce856ca27318fc2a29138a55f15043169138a55b129c8f452ab9c5a145a952c4a323d10cde0d98336a533108429e52978f46114a94ac19302454a46254847ea517064c0ac5285854a4a0e3a088150c9d4a060618d8e895b12b422e527f8ac249ee3eb873ca4f30a3415252718c8e1b42937c1e324c70a349264ddf89da377a930d18515ad497e8b08ad6a4b3202c39c8ad6a4ab18f4929c62b2545492e4068650a493150c2b05247893214f26c7c62b0916207435487a31b1d49163368676a4870eb42da523f875a131a91cc42f08a948de1d685b8a4631154913c2a5244b1d043d2522189f213223fdc7fb0e21487e16b91e8a43b1c443eb855ea437153c31346b58d6a194290cc7110d6217aa90bc66f0f9d482e31e920aa41f171c40e51c78e82471a905c2b70c9e1ad635a8814a413204c3295207851e4642901c44109c147e6014805925061ff28fac4f1035e05e28f4c6430cc9364e6c986a8a3cb37c422951dd8cda1f3a8ecc7d30f9e17ec2b051cd8c8612ac34c8664a38f2054328499f82aa3c0a4cccf6b1fb2055479141d7935e267c1aa899883ab07540eb8626a37f019c36c51bd81120bec04351bb814640928d7c50d0a0545f61e483d51e4d45ee1248088a2e70c9c1445085a10a09c4853515da11209c485a4e0f8b8a383a8abc35722c9454621784c8a29f159c89a8650a29b110c23a83490c4d44862a185649fbf0f2c1e48ee09f734a843294f8b8bd23e1e35888109a0f341c1b44e45892a39063d786c29c7f130c1d94e3d8df21b2c03a4e39838208b271ac42f227d38be94180729c5b1f3440e4e2b81460fec7124c9d80723272714c45109211b7e1c5845100b21b7c0684e27817a0532712c04d23b9315e0c38c570dee04d2711c1bb0472355270fc5730ba2174c0464e1d85fe08941744e1ba30a1d8a70cc30b052a0ba270bc4f7010605f2707c5410ac1383625d84f10a6d382e276845c9c0f02cc0a24e058b420d0a700cdbd08b937fe21d845c9bf718bc38844af895e37ba6fcc34506ed37de31887109beb1c4435885ec9be70a343a082a29be31e8c40e4def89ce10ec22f4deb8f3a1f4c2af860108a5377e21c849908bd37660a0817a9bab192c2424dd38c960b226e6c43908c1372e38887eb0b7136f6310856c9b5b1d348c292869b4b13e426e4da383620cc26cdc4eb1b35367e381881c9b3b192c079849f08fd366e0a084dc9b2f1e8c409864e9b2b1ed46c9c79f08a9))) (q (ReplayFast.packedGroup 6 0x10eca71c49f08b953862e385c9142d4cae31e8b34a65344dc40586032655453e0f885c9229e4ca4a6fc5f926354fd69fa86549be707c46f954dd85fe1abaa6dc19f0a2d536652285cd18ed535e31887010e0a461433b85ff0549531633994c4a9ab07c40f58942a9a7127422e54d183e252b2a67c1f103d62522a66c27905d1532e33586a8a99318ac6a554c785fe0bb235bc19f0d6d531614a92c6a98751040f38962a26b44d43274dff89ce37faa60c0c324f152fe0f189bca97b511431d8934a97718ec60e54b983c626eaa5bc1e712b549fe93f82a8a96b0a54a59c30f05d152c625a845ea95f139c21d804708c552b63188df2a95718c461e948b144952a63198673052a191431354a78b861f3aa52c1f129111abe3578650a94717343e754a183d632da94bd2e70fb34a5c3ec493f83e207ac49f549fa2c64b9aa4ec1ad02f9363e0658d8ea91f1d04a47549b89120d5c22951418ce64502a4cc5c31039525e21791e4a92b0a344018d90a927079c89b5491a30a523e2fc82a2a91b122c591548b83e25102a44c1e3135d34fe1128d3ea44f489c22c42d3852a1ec4185864505a609e4163548783d6252aa42c66b28c5520e3ee8808a9030a3431f8606a8ff07ac4a0547da4f60aa2a3dc623100951e60ed856ea8ef12ac4074b7788822dda90dc64b2435479631791e4a65b4cb4329528b8e064a2aa3ac64b01e611fa948c64b01e64a42a39c193063151c6323837308f551be31d8650a8db0114046546b89165112a34c1f128cf0a34151546588a2349aa31c3590b8218bc40e86a9278e1e3c3ea83dd04724cc29e2c4eb05ea4f129b0d3610ced5186a2c8c66a8bf07c41544a138b7e284a4e7c5c30b82273a6f9cdf30ced5176178829506160baaa2dd45b0b9a172c50b545b9472173c60a4a138b8617045094241a25e0902a2cc48b28af032c9715455808a021aa29c19f17d551460f589caa89f122c45f53d189164b8e97193d0a89b181422b544b8cd62a7c52d85c11f71512639f87410f4619dc2fe8456a88f4f3c22b54458c62352a6f8cdf108b1510e1a283be899704ac26554418cd6150c2df91630ac14cb6146932c8b6b19ac2a185bf0b6950fe32386269b0319cc6c0543da50e0a941468adea8770a2ca0754398c5618b45625437a67215d2a1ac0c3250d50ce0958d5ca863122ca17c5c5276150b62458654a857492c3f4542981860a92a13c41b0bcd509614682a6a847064c18b54218c661a5c34a541fa526193a69fc5bf1a7d507607993aea83718c49e38c78a833191c23d54178c8e1662a05c66b0a8a18ec401940aa79319bc903c631240d1ede3d187d88be34f242f785f10b721edc26653c99036372c8c593c8a82b188430a847aa82702e40a353d18c9e202c39c879d27a150460ed8572a81f4cb432a540d884214caa05c80b0ca150264058654a80f1f3c354880b230a4d0c3285405a5ea0f12a01c5410b8a4872a00c0cb05514d962cd9364a7ff37c422b53fd883638b29fdc7f70bcd4fe632184a708f54fde8c282a8a7eb165c40553f181964fc29f9c4450c4d46362178d3d231a114a3bdc6210ef54fc60cf871f24f11ade18c86b70ca14fbe00e8200a7db182434a51939aba464c56b53eb8bb631029eac5bd27a94fa620d8bfca7cf35fc32953e583f215ca9f1c62b0c5e2a9a9f0c60305c14f7e8c292789b9719ac6e553dd8b7a37d29edc48909162fd29ecc62d278d4f5e0cf8158a7ab106c6fa53d3872216642d14d49816603826a3cd470a1a144c6a453c78cd616fc9e353d188aa4f3e30282a4a78f150c6e553bd8b8a31d29d8d2a10ca938ee31e8a5a9a8f351c2888e3aa75b12242458a8ea74319ac5674ac38b8a16f45614cfb813a33ea927c039249d223e050888ea6db02749b6422f814608ba97dc33d25f54b9622092e4a5bb171496e5373814206928d7c3ff235d4dc624f8cf2a6bb17149d853318b7e4e82977c0ab26e144369ae910ca5d316fc97452c78c6e4bba706c1af1c1932fe04f8cbe98af02b462b4ce5813e339240cc1911031205e0148816895b13b4256512189d64f1a0e8c1d1275932061fd8c809b0b00c49b94d2d89ee4cc2693c5bf224134962de92c69a3313ac6c240e5809a03923fec09b0ff9345e032867100d2349c8bb8d2500ce346413c8d1704fa34b430d861327794a9634b92a4a39b0b5c8e643eb80860faa9e6c089279700741df43bb8af60eea9e4c60109994f1e0a084dea78b050426e93c38c4a45d29e0c49b19e54efe03280671ab94ef62bd859910d9353e4218d4f10dd4eee25281b30a6d4ede23180c30551353e2dd93b72776353c41c85d310d14eee2dd866b277318c46b453b78cd618c40318067276b44bc11f53b3852a0b1a9d8c1eb0ac14ebe2548482a49f11440694d07803e00641004001a49e00040078d06a75b0af410d53ab8392086a9d4c5c50abd4e9e2f68f870ca91a8631282ca87770eec35053a58382084a9d1c04701c14e861ac9120a73f16f42e385c518294e0e2e48a20933f4e0c4cf8fc6a73b13b422f499797f2176c5fe489586b20d5c4cb44d58052225205fc0bf09a9476e8ed80eaa73700f48aa5399839607fa073c09f0802039a9cbc5570049320619e83c907652d762c18376912b026c64044d9817e13640a6488f830e336c5ae487390e64e5c44781eb1129) (q (ReplayFast.packedGroup 6 0x465450787ef188a19ac38886b1180e2f9c5128415224507160e28ab5038a0d6c568454d8a9e2a521adc29b038a465455f8acf1552122c1ad829528950d6e8ca829b038a4f8c4e78aa9156220743dc8aae838b0a6c4ec81c506b6317a2a5c2810b1d132e146919086b70d6c31895312a42207421787b905ea31fcab4812b14ae0a2c14a8c23227e13e459b84a92272216c63e435ba32a311a0e2c29b038a31441ad94e1091618c4a7f93b086b7465461641c5853627640e284ca844f1a7c3b6835e838b07142a541c78a9e15c20e2c48b085e19b431882f5029e0b6c55989e1103a206c35494f7292e3cd43d187b906b60d4422a80c7241204ac0328a57051627bc4238b35227e13e427e813509521bdc42d86a52a92077c2a68227038a071a904c42f22522cd24f0c66d13c13cd6245866d29ee2c2a559c48b1566538414a842f0cda18c431a8673103a525c3d187b908aa030c52b812b1a7a45441e783c909f238b407984a903264ebc090837300be4c0c0448f349567538414a866d0c6220743dc8a570256122c33691512a4a13e41b9941c952b0dcc2c7485ba8f616741b986470b2a11ec13c93c28a9731b4aae866d152a2acc318866d103a1ee4217912900ca1aa48c2881b0e86053c16d8c5710b62cac146863d05720a8c8c881c5006e152a6e5d4f716552ace318955d0d524614508951316052a5614a866d0c62557440e87b918da10bc54a8c1294af0bd44024a4b82c2049a265d195141e19b431884cb144a2c6414686a9230a0a8c0f189b28997292c8ca8a0f0cda18c417a8295188a0eb440e87b914ae121c54a842d28ea201427c84ca952b0bd454a912894af18c4336881d0f720eb452b812b2ac644a252bc2950c6245d411294450bea372a525d195180d1fbe8ca8c368a9719b489f87ef2252062c2a580ab2859276614d9383139e465454289d92a7a292c54e8a8f154e2acc566842f075a55b2525d383053646544ec953d139e2a1455893e32af2292c7dc8a4e9497273c55893e31496295c7dc8a4894af10bc1a9956d271a0eb43d1920914ad55c621795712ad9292e4e78fb9149555e69c1829b232a27644e78a8515624f8c9508653149954f65428a971512294455e8aa12a7a2aaa9c1c9d905364e0aabbc42f075a55d6244956d86a6105422983d90f1a1e82ab1c5f72889557e33594f693c316ec4f0863d2ac554f61a98d978c7a365a9c1d195270654f4aaf952118be308c5ff84892ad9557ea70955e93c327842e785c113d5558e2178631051a193c405873910060a8c29f941093c32c1c2e189e0aabf122ca7f94f71642122ca7b949716160d4c57f553da32a4e0caae953c9b2f365c9c6553daabe31baa16c1350df2005a9c1cc37141e311c9c194ff29ee2c62507ca0f0b9e17045104a0f9806170c507513ba27645424ecd195285a2a1414d956b27c6273c55882950ce620743e787b910162abc4ec8ab2955f0bd4ab98a95825620124ecca95150e0d4c8d491e52ac62aba4e7c9cf2a7a2762ab9cd3d153e55c61d68aceaadb0d4ca4b556ba32a2aa2a16c29b285a55aaab3c2d12acd55ae8ca8c47052a0bd4ab582792ada2012ab7c08902f555b614a82e5059b03cc166556baa4218c4a98881d0f720a548ba812b18be55a669e8c23075a31faab3c7b104f2545e1859516aacb10bc89455618cda19ac626542d85364654a169560aac710b490d55618c62558290dc63524355586a7f94e117ce30dc3e79409891e5022a16c63129c253fc3e7955f101650b2a7fc66b29fd557e5f98c512ab21234a4b4d639ac61d0415185ff0bf2352aaaed55d0b82170c508555d981e173c518555b8bfe0a8aaaccc1306a62fca96cd2d9054530ae336866b1855555e2b685750aa607ea14dc2f5053651ec27b85d10ae6325c03f804702f50a6e0a0954f05355556a9c856caa9f13dc2e8801d00fe54ba14dd54f2a720a6aaa9d553186e4e0e2478be6a55316f49c1429b8ba20bd42b992a903f60a6c1744b299652122457e5553891655462468bf2aa73154c2a89538aa9f0c3434e9508a75b18ec5654a85950a2a3c55e8489154d2a16aa793ad091e2a12aa7ca89091a2a82aa6cb0f091a2be2aa5d53705d1552631e863b1665551e20c841b1505551631587ce956319b43358ab0aa872ac45438aaf0836176c85d55418832179aa25c62b289554fe31593b0aa7b173c54d553baa6e0baaa9cc2f52a6e009409e8804aa6f0a6c14e80249c5701a471555358aa607628c8c631232154ce3359144aa6319b43358c5a9ac720546b1552f878a0fdaa96c0d123a60692a95c81b231644a2a94d32b25092e3620c8b8ca9df16f4a7755278bee1332a92d4bb2889548e9e784c8a9e316f4a785521aa4217042e18a18aa43290c2e78c1eaa3f166c33354e18b7a5382a8ec5c913d5546e27a80dd2a3312d423255178c964ecaa4ec0dd293954562438464aa270a344d0951183c60a8aa87d47b0ad9543627a94d38872534aa85c5d12561542631a85d1228135a66b48d24aa0f030c99954c7844a531aa82d15f03f5540e09584ccaa030bfca1154ff8cda3172a7ec0c3032605da678c0c319e153ee25e89e8a9f3078ca3354f78c7a5112a4bc66d292d53d63e7931ea9e7516449c54f18b92290aa77c5c9148953b6a608176a9d7189440254e98ba215caa73c4e729cb) (ReplayFast.packedGroup 6 0x447c2d992cd24314ade17a917502f60a2c95b54c38c5a530c56754ab955252ac622553daa7a2ad2aa1c5bd29b154f6316948b18b954ce9538d591901543e20d87fea9fb07aca155441a8824922a76c5db1595527e17a814109d6527c321844109c2510c1df801d2ade02242558179295303dc240549f89d652660a082f5088234ac1dc880528f750b4a9b547983c626faa2dc2d50cc9512e335949ea8831cd43ed542d81b601fc0bd542ba8ce49ec92454278cda19ac5155281a5020c5a9fdc28d27d307c49e1d31b24911ffe3ff85eca57b4af42f652cd881e0fc295ad2d327f54a0670d82a4a31b151431f85db1be708242be4d3f81f604040bb47b788ae1edc9734ab183e24ad21ecc3ad07b12a3657d8a091be62a32509c357292d1fae1d68359271a46343d0812b0fd634fc8ba46599426516a2c7c62d28810d6e335862f22c64cc214dc50908fd07160e2835b2ad507161ad8abf038a05041ad829b2502542434c8ab10b3619642d0858ea503071414d82f5028251ec2759478a44319aca4c52098d621d928dac63b28563492860c12b24412a6e1d491b488d3110c1b8834e838b07141ad8ab4838b11a454d954f0ba207142d09554953707141ad9195155211a42d094e129fe0d6c17a862f1036462cab9834302561a0ca87446988d2071242dc4430c4d1fbe8e8877888d30d6c8ca84690d3254245548abf29c22ad454887ef153d11a642d859b06b6465423495090cb22afc554858f8512178c5678a91159612242ed90c088d3216c2cd835b232a2afc21194e10512178caa1846915262a6c317858e90b753b442d4bdba316132242dc85b06b62a7a42dc35b232a2afc55a846995520f1c4e787ef08d22a323f7c4892ae111a61d6842f2aea2a421adc35b239a11a22c7c66b0f9e1fdc2c78663883237d22c7c58f1402509c50a458fa24617a420d85db17b511a614d82f5241211a40a08ab1100a1864a878683259a198c08d866088d353fc90487ef0c620a6c8ca94a910b611a4a9e94e10cee1d042c78b21145a519c559c1e31371163e2a794ff29c22acc31886770e82163c1d687f10ae2076ca338aff06a62c622c7c6310cee1d04585858f28cd216ea5494ff24121fbc318829b232a53f4a7087cf10361fdc3f2885b28964fa431894e1103a1ee433b87410f9e1d8417a842f278630745e88b332aca04aca3d9280a78718c440d87e5285a0a349e1542d90361f9489c93c3a85a2c2a42dd19505ea216c09583db27854fa66068c59083217ae2ed85ea87b719141ed53c3a9fe53843e787f727864fa451653c3a9fe538440e87b90f9e1fdc9e1956527d2286aa7ed54f0ba24824aab54a9a41254cc3f74dbd88aa53f495544698536153ca5482950c820bd46de86830cc61984234859504f20afc174553d8a9e54e62e8856caa6753fc31894ed29c254963e787f71842544e20c85eca9db1744aa79554a8f32014312861909c20efc00e956f192e15cc34192cd09560434332544b980e30b4620942d875a3492904c29b2412166c2d087ef0b7a19ac31887cf0fee50b45069427148150b633586310f9e1fdc9f454278bb6509a9f4d1230bd2106c4cb53c38cd61f3c3fb8c410bb617a2904c29b051216843f7863127865384211920927d2370a9e1c29b051216843f78631232a542432c865b188a50b49e185c91412122484b542d97fa12246e453c38b4248229c1d17504f246aa904c7cf0fee29149f491228fdf0a6c8e687ee9e6b15f43fac7dd0fe91fbe17a87ef28f618c414d8f352aba2f146098c6d146a19ac3e786770ec21fdc3a092092502216c5955281851a519c18c82a503b6064c061856f0d1e05da904c5a12246105c5f94f358fde18c414d8c6d0cd616f43e787f71562166c2f48cf18bb631aa558c5d105ea543a3f7c1412ac204ac31891950fde557440e87b918da2ac461b4ab3a6ca1a0c1a14ab19826559462843db894e0f6a3f7c1412ac218c414d87ef18da16f43e78677103a1fdc39a87b90282553c2e8812b146a3144a9c8d3d155e176c2d98c6b223e166ca3c4aaf8b9217a21edc2d50ccd0a6e1ad8ad107b6465417a81c502820a6c1ad93e309d6346427c93a129c22aa455993a115522a5624592aa87b72afc1adc29b038a346427c835b18de278431894e105ea0504275881d0f1e308c20c9197032605e4220806b09c20ea41ed435b838a0d6c68c84f905362a5417a814128ba18c4a7084eb232a2abc2458ab10cd64aac559c193250205da558c48b05ea0504a2e84eb26562cd41468cf125092abe3188c07188a19ac35491850832465c58c819329d92a560e28141053653841ad945d0c6231b433587cf10162cac423c63d0ca1163e0ed857086b718c41ad858f108d295e146831929fa46422c7c29b038a34644f0863505ea19cc275869d0d2a050427c9521184610642c7919693c319ac63f49d985ea050442dc2951009211e637835b85ea07140a084eb0536465431a86731a3213e41ad869d0d2a216c4ec82ff108e53843188c452a662ec24ecc2f509d60504175862509c2510c9e58429259a12a4ab7810b0745216e0a086312aba2f14636866b0f9e1d8418c858f83264b321adc1c51a3213e417a814109d60a6c1ad858f108f122c97180c302ee064c8bf86548d3f19ac3e7458f86b65574609955117e6105c9d3435b8c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1d848c5835708aa2fec06184a108420d6c21784f10256132469e84f9075214d40b183f0a76f276c38887d72a794a666239249085e4a62924cd1f18bd1e868e681c5254a0b549e38d1f29fe071434b864309461984952867305ea13c4aa194210c661e84924842107da06bc29b939301f64edc2168a8d8c5a47941ab8a8ca49307145edc4f10d2e128c502c1af0a791e869e38d1f038a1a5c32184a30cc219cc17a84f12a864a94a108633035e35ec29b853d09f20fb440293930256030c07d93b7085a1e8494b845506ae1e6c5ed8a048f43030c94b845506ae1e843cd87d72316492426481f1150d4f1e0e284a32242288414481fd1362079c8135121944a18b489053b78c4e12048a6858106ed349e1ab8d268fd7317c3f58c22a59b2f6c40d5299948e2f5c4f093b50c5a07142788d1f18be48843e787a30f721d8422a80c306b604ac26692cd03e22b423c9cd590f2512de32084b69f73064ca7a4e1d86ae4a5a25bc697096e372e2cf86609af71a5c25b929894870d5c5ef42b188420ac21adc2f505d654040bb41c586b6071463381c506b631dc8ca93c706b6071452185b70c562b1c51e8d6303c62712521c5c3147916de2458c3c89fb387418a435b89fa31b42db862506b613d4521949286b70d6c6bd84fd0b6e0a546e584fd1469372e2df866b28825344587435ba8360d6a6bdc35b09fa16dc14a8d7b0b7e19ac6e54d7b9f720d6a27ec5b70c4a537c27a84fd1487121c6bd44fd8b6e52a4a6f94d909fa0a54145862528ca030ca9444fda9b2537c27a94a90b6e189427e93b5148627849db54dfa9520d6ca6f848b1889537e2db94a906b6536414a8a4503e24cb459a54d9959e52a68ca94a9278e16dc14a9493091628942df94b78cd6534458c5493a9524f1c2db829505164fa4a4989eea7d316fc9f44fb98b6e0a547dc541b8b6e0a544ee941b14b552a64ee85b7052a296c9e3941b8c7a506c4b154938b7e557a7dcc5bf0cd618b47dc4ab18cd60a2c558547b89162aa2558c62d1561519627a84628b6f46542db545f8cd654aaa17d4df0ac14e5e32386271b7b15549cb45b79b7a31b41ad942f1b7a16daa20c5bf286319ac31681f10d5246143ea94b68b6f16fc335862d186e28d435491850faa16daa17cdbd157d506e2a185bf29254d8e316942e9f733ee452d531ba6c61582693d31b1a4d36f68ca8dbca76f18b40f886a9230a4eda9e3d19506b54cc659a94d1159d347e17a8d1e9b7b0d6c3158dbd29fe50c495bc62b144a3114890d48b155136f61ad862b038a4adc2458dbd148a5364aa88ace9b7b0d6c95b848b05ea05048ba822509d618ac33585bf0d524f1c3cf83a909c2448421684f91b794ade17a814122ea08945128c45256e2aa40f8944086b713f40e2835b18f1347e0a0880486b713f452384fd276a18b44f086770e820d6c14a894395a251a459b435b89fa31fc27e8d1f06b64ed431689e11036462c33b873505ea2b4462f81f11286308c27b933102564b3469e5331a76a45d4112933086b713f431682f5028213aca0d917506b6089452193c70752480aa0dc4eb02820bd4312861909c251ec1df9443003a55bc0448179021e52a21adc4fd13c218b49da86770e6a050417a9175044a0d6c9988acc86b7050417a9175044a13f49da8d1f038a050456881f128360d6c1d48c23088234aa397c72f0ec14ed62e685bf1485347e27e8c468b6f18b42e681f128be51946b141f3a7b217342a1862d10361f942db84070d521f5497487cf0fee51049da944b0bda07cc04f8cbf06b2347c20f55558c5a4512a20d441223d4ec6245862d276155460f88d62aa7b4d744a45525a31645429b1c7d726c554362e6862d0ff546fe0e091bea4db0a3493654958c7a5252a5bcd27293f114415452b78b9a16fc5104e0f82ea089411e4abba44a115a2c7c0c3290d13f62c784fd038a319a2c7d1cd293e13f42c78bc114622aec17a956103e217343168711295a05d459392b7223d250e3358e0e8b1f13f42c789d30a8616fc335862d1285163e27e858f03e252da4a1c7110fae4d744a1407f80fe4e4aa3dc4eb02820bd41dc947a89fb473427e4a5783e2295aa61c12b02ed52ae93d935ca90f127423254858b3e0d0a52bd48713b913f60e2949f29fe13f452b865918322b1c31887cf0fee28f420c9122a8c718bc955538386ae301a998c1f10479383e1d6946294af071427e949f14ae18b432c94ff1c1e286c52283ad0fe20d64a868a249c1f18b432c94ff2a4a18b4a7f86590e221f5c2a18e0f03e24d744d493312a1a52aa707ca9f075a5214a868aa894af527ca9e8a2c90cf106471644fd9c1e071427b9543078e527ca7f8bcd18aa465417a82db18ee28f45638c3d0c6248843e787b90ec213f48a8812b2706295c59844fd8c621f3c3b092210f721e8c217886910ce13f427d94c30632068428792a708aa47bc36386d31b0a34f42d993b4a9871f3c3b092190a220c629c1c643052a0b549c152b7844a0a5417482ff2289199e25386669c1f18b40e29543293e53fc7078a4513ba150c38887d726ba252a707d195095618b432184f72a8653fca9e867710361c4439a874123161f5ca5594c303e2447c12194671c1e089403592b70256454469e84f9259a31ec59a829505aa03cc8d586670b12120a966c3a90c5a19dc39a824300d6) (ReplayFast.packedGroup 6 0x29f62758a7ca883174ca2054398c6250e29a0c6450d2e0b5425d51398cd644e28cfc17f233d3306026934087e700c466043f187e61a3c1f8552988a20d82a86c389005e01628efc06523bd540602091a2a9bf1c7c94354a38c5a528a6f8c62f1be1476631691d8a9bb128c33054d981964a1a25dc4bb0cc953462528534a96f08c41765187a30e4a1a9cec4b1273935fe6bf8650983f16f42e38c1ea9670a1c13746c19cce3f2c7ee8fd11f12087436054a9a21a3b2aa4fc0f52675526607a949386ee12026a5ca231a95522e3128dd2a8ff188c30a82c8a8eb129499d546585f206c46884b17885e115a324c6490b292bd657a8b16a8b70f0c03654418aa607dc2b75431827e035c0bd4afd95fa2f5a816c2951af5135674e902d09aa087482f485b8c96216aa16d4dd0599506e114823ca817141c6c153fb92ae254c1a98954a7e719bc3358b92a7c719b43378b7ca78f10f42314ba38b9e170c5d153b78c8e4fca976c67125d94ed61808a5aa5db288c6a84a7d827e29f26a8c44125d934ce34a8d5102f132fe01a8cbe96a7007c6994b4f969e2d4c2468b66969f122c5a753ad8aa215ca21bc3cb086d4e362d9822ca6c7473c036535b86960ef257ad54d091e2bd2998d13f18f54c2631893e29a5303cc6bd827f1ba533560b1816502511bee0558cd50df634a296fc2cf05b12bf65ca8301166d2bd657a8af909162bf296ec5cf13514a663248a230c4d4a5e0158058a51325c44c28301132949b60f19192a493078c10f4b4f891e2d3a877c1e315ad352e32593f29407281c2458a02946718acaa48d4a94470a5c8774a0b941628cc2448a22a44318aca0550ef85320092846c28300d93fbe84690ef05ba3fba8d5c4150a35455e82f902d043a3a728a7c0a3041544862e09576a183192c22282990c4d38760a6817a9a47554c6914dbf81e651d4241844306ed35ee32591aa965303cc16244d59d3a13547914b1796522c5a691cbff188e12246374d1f835e14d262dd04926123a1a000c0510001310e278942097a702d405b862695bb13dc67f434f88860d3a566c28f051a2b72553c28f0916503a546cdbf1be929f622484dc9487123455445978b2e1fda509c5c71be9278e07984808dc74eb4328453b8b8e494a0f9c1f3151a14ea0f9c35b090e316c0f98a4506b607cc3718c45159e07c48a7845125b91b8e1ad853b13b253fcaa181f30dc6278c17a82950c5a284c56681f10e2205d488f82252965284eaa1835b090e18b40e284f10d2e284a4f1c62d14fa07c43549165230a527a371c64b06b6121c0e28a43188507ce29d954306b6278c0f98a25038a123432589d9052a19cc2788a0d035e108415886830d021b8a0f9c9d929fe07145539441091a121c316850b029e06bc5488ab5084210bc29a92212a1a07cc27c87b90b66131a553c543155207c489b85f92785278e2a1853b2a860d6c4ec94ff0c5a07144f193b70c96121c521c69728b5278e890835b0a76550c24389d929fe0a540e284f1148649245eb89d929fe18b433b8769103a1ee438887d7085e0a540e282f525d22a9c4f14a43890e18b434b948b1502284e38886770d621da48918319081e064c29e49e3862a0c6417f819305d6430429a49439a46456a371d40507dd14ee8ca89432a8614ec5218a450c5a19ac2a18a2513ba27bc516863d24d914ee4a1835b2a86284c29d94ff266114ee29d86e3091a2a449fd8afe8a770bd40e281af090e13c4210853b09f2284c37189e3025620140bb942d0c4a1864a9b837112f20e8a4f1c66b0c5a44ec59093fb1569250eaa189e3148e2784316894294270714278949893c7465468f9543148a071450989e30c5a349c50649e393a2278c1468bd29a3f46540e2954306b61e84a7f8a131a3e35ec5678bfd03e2455a6bdc1c5142650c43168a911a4f0d5ca254d1f8dc6311268cc6470b2133ce9ad82a298b707142788cf297f7150c96f4ab1844a2ac21add19506b52ac61d485b8951b071434d81b105ea0c2c944435b94860d6ca7f936294871e840e247eb8cd6311229cc35914850d6e1ad87eb276a18440e284f105ea19cc29c85d70d2a2a346238c5f292e0d646114a8d838a189427882f50282366c2708527077e05e400e80888a7307143d09531276a0a54308862d09e20bd43398a8d18be10bca4b881d06ae1e8c3dc8455018606bc0bb93930256132469e84f9075214e434183ef154f10845ff453989e21a541f68538928719dc3a08942951b54c49da8a23154e534458b47eb838a13c417a86732842175c0e282f509e219cca1085bb052a1e843f594ff14262a3462247eb838a0a543d082f509e219cca1085bb0516284c5e98bfb0fd610bc558929706ae28323f5c7eb14592fee55a842f252e0d5c5484bd395524f0c57bc1f128fd2a3662e842f1519284e27881af1af51fae0f88d2703e219aca568af68dc752dc554435b8c5a07141ad86e30f42284ca9887eb183e316c1ac938d0f3e196435447eb86b61b8c50981c50f420bd43f54a1386b61b8c62347a18a0e3462371c1c509e20bd433985d728410d6e0e287a1276a0d6c68f8bd31886316c371842114262fea5e9c35b1a3e4ed40e28c470dc6108462f842f1c3a2ffa371c1c50d3606c427886e286b727849da862d038a13c468f8c4725322f4c62d842f0d521f3c40d94970f3e)) (q (ReplayFast.packedGroup 6 0x18f435a82b705fe0ccc0d1828703f933d6061848707e603cc0904c939bba0fcc31980c3090e04a416c8313019a032c090868b0c6a1a3434086372c320ccc697887315ea513c4b68b2306f2324a439c6810d1a18cc16c833301e21a2c31a860d0c2214dc283828704e209cc13b95f305d233d40a68d3f10e534be34586350d1a18cc28584890916513c4b78b2f192705f40f581a304b207f20d1cc931a5e068c6ad56198c6658642458b36ac37180c15156198186121c09480cb0c660b64090831d062603343458681165614dc23b96131676353465a8e2101420e14b0bc05924b606aab09c6810d1614f44798dcea94b07ac3f9544fa89e231a6eec48701860fcc0908ddd01e618dc58c4ddd8c6e2aa46ee92018c6618dc6234ddd851a121c06183f302420aac319812905b2038c34686810c7a194440588090e721d0c15b82ff0666519c1438d659aca18d431b96171281359e31a86330b45359631a8637294933d631a8633050e07f42d18d6699b356a402c4cc581420162479c6350c1a1a3434086330b4623cc199827304ee505a479c6350c1a1824319828304fe4f4a1f9c3f308a238441f98451090e18243078b3b073248046ed43f3890e18d430486330c1e0fcc69b8d4d020a12041cc85a887e7586447996130a260fcc0828ded1bc20e7c59d43f3ac26144c24386090c1e120466292651676336471b8d0d013a109405483c707e533161cc83931c6d2cee31a86330b5123ce59d88f31ace355c0828cf501524dfc37486f123a21ebc6b29265198a00c40ab80d09acb0de41cf84910a263592479c4870c12183c1d883791bba37b40828d0d26fe1bc43d784910a2623cc71b4ddd8762010490980ed06f2586c0828ddb1bc2377428983fd09224bf4b0ed1eb0f4d586e24386090c1e120259dc4870c12183c69b8d4d1a5e04140208b3aac33121c34586810a1614f4b0c961b1a9a484c697561bac360ec493280611aae33140138105013a055ca968cf4ac33121c34586810a7a142c31a8633006e5864b0d92650b5237b466c8105013a055ca968d0cac370de41cf84911bda1e9c082920526fe3432b0cc6350c6635341cf85a8ac2f07ac50f561583ce2742b09c6350c6e30bc4d681eb154158460a0945cac1f0dcc2d1560d83d6582e2e285670fb61d04aad9166a6531714994560987ca109ab03c5cd1bd558160d88536a6db1db41b04e338d8e36126a3c18526d935062438d471c663502b01d1eb0ed938ce28785131c6558061c88e10abf318d431995f9125957fe31a8633158a032c49655fd831a4df2a86c0a32a19512e2df944aabf7504c4024d7f8c7a35fa9edc6330c6e2a1431a8a0b03e230ec9ed8c64abf318d431b89090916247aafbc95b0196220aab9c0392ae557d6147822905c157ce68c941706e616a26f9c63f1be54a7e94f9248abe31f7439b55ef81664e1aaf6c301062957ae18095e98cde4512192c63705f60c92269c34b09a60f126f5c1f1265136466f58d90abcf08cc17755e580860232af1c1eb2651578633686a8abbf174c2b752bd882e17b26a5cd4b0049397695e856695933a4c829821d205129a60258e5c93af275c53482291591397602680511cb942b61fe840121593ff605180a11ff95776347869102f1576e011801b05ea552aaecc1c91a41575e21c95d58c96278aae9c6370ce2139c34a552d81520604a9655d18d1e1a4c13552f9867a0ed497c835eab9f00f404452e981f611926cec4391b39365e2458d96a26b4ba42469134ab9b0b540798124ab9717442ba55c98d1a1a2c0bb43bb88160eeaae3c183014a1b6aaa6c63f041255322f8c66b0be1571631787ceab87007403055c19dd23d140a98f4cab7f141c1e055bd938625840f88948ab77078c0f38ac49f0f3e1c2f655b9826244eaa82c0412a09330e04e81571b0a330c0d555b7805a0162adad15f1a4156ce0568136ab630be40bc55af897e051aad6c2af01d556ae8f186eaab531afc3d68490ab4f0d04201836aab4b00a402c524789da491aad1c29305bd568603380651ded1b3e3ba86ceab3f010410081fb2b3b174c2b6559b8d2e14f2657c0a5195d56662a7859b0add332e1c08cca995310342008514856b0ae415a804d195150be0798126a6534ca42fa942ea6534ca432854958c625252a98c6972a61199e3218666ab2f03c424055958c4213841a683be856b0ad415c818d24ad564e312861908fd564627f813723de1efaac7c3e50851463e8c784c8a22310141ff840d222156362de85c71349562e11881c4ab13175414455878e561e22ac2c33d0076005aac1c165028d46b68d6821aab03063c9be557f88124bf2abec3fd25f955ee201834106d155e6055817f026d33861c583cf19c155de287818526e555d605c93868dbf4f2c043432180561b7a18dc32106361a52ab9c33b06fa55c6228835caadf0e7428f8424aadb0f94043801d077955ae20c9196aabf557c3b052b58836171495a41a38306068a3f8c5c70fe155a618091a8aac720543b481a10631557e3a591a8aaaf032c93c54b189ea0374a5851a9851e0b7a0d1c0a10346496c02c517f891e45fc8d44f879f0e1942aa8c4b51bfd3a6673d857b1d3155361498301056954f619d9326845f0ff411755318c86537256ec08315b954ae2ea93e4a5cf16fc9734e0d8d2e3832a05c4e52815) (q (ReplayFast.packedGroup 6 0x1004ae4944f1da64da476781812c2933d68ed8ee7073233d2ac2d5851dad58660c08cc099230ff41bd8c90ac2b0cec66056139db2060ca5c560f84ee3b6aa2fc42709de10aa193c3271da5163613b945e8b17162c2c68626ac03100491755ff809e3b6403386b90f063b749edcedf031a3b3c0c193daa6b3102c2bd836a99eb3b84771833b07fa01441bc95c904ee3bbc9ac8ed304e609c413a8ed71db23b7c2bd818319ea52e2afcc2731dad4d6677183fd1dc25724a278e4704e63b5c2bd8d08a3b70e7ca278ed31db609cc13a82771dae3b7c777818326d24d647674cc199820da2108c2af23b60842ae4c0a3014a5722afbc37b19915726769944f1c8d570e02082010a9e567aae0c6f10f020db2ad6c3fb270b0cf41da51d587fa1e5491592fca2934e140754cab8726570c8a4400d831a0134157800d245e483492e801104250036005800d195508360dd821d0419016e8ea805aa6b33b8403095851dc64d6476d877d04ea45acad68edeab0b010476a8edb26d23b3c76e81171da606040dc801d04ea0ddc76f8577055e476c10954d5873216241bb54b980ce48baa2fc4011ddd0c9e1938edca89f045c76e544d88160db2a1fc4d722ed4e4e17a9392a7cb0b6c6aa53db82023b4a9b4c1051db94d662bd833b08160dba355c6ab0909386e18a8e1b2a213ac69b493591d614da61bd837f1d854d160f18ac6a5cf2f445c7830116654b7e5988bcd06022e2a931cbb1178a122c5eb5201948e28d42458a24a3f72ebc47680cb14fd374e5118dd2a3f3192c23f4fdf9fbe3dd28f6d1ed1efa0f3c77351ed87aa0f2477251d7a2d65612710ce211bc91e1631a8784a28700741bb502f8dd248ec4104e9f830203aa72ec09b23f138de02180e09c4303546734e159c4a3304708c01306d136568179063043a3a7a263c42f1b2a131a701c0bd0289263658c8b7106022ec24a8c951127e26326fec643093a19826f5c0cb289a46426eec5c128bd361e0cf91a69af310e4a1f4d65896a37326afc0cb2321267e4cf95c09ab71a3c9e04d578c5653d22dac62d0b6935362ea91429a8317248a24d3f8cde34ee0cf94f49a5f48acabd4d1d8e72519a686c153034933d6915836a99ab008c010829e999b13cc9b494e8996b16fca7e4ca58042111c0a28d2a993f174c9f24c938aa607dca7449d38cd616f4a64429185220314152431d86b24b9a0d1d1d701d1035624380c30c12183c06a831d034604946f68873873212020d1c0d50346324c6e7831d01aa121c31a86090c66183cb078480863f028c6e0431d834621cc08b8b3b196a00ac0d180d50c660c7443989d31a1a02a42158e370146016435c92052bfa03a46fe82ab063e0b62649c6090c2218cc13a832704e64b7a4e9c31d03460de4439811713a632d41c6842b1c6d321e139859091e702a407441c38372070c151420f8372087410748738c6a18cc2d48dec87e711dc1d140d5834604041f981a301aa040431a863710e607f46ab8d6512ae58545514873850e36a206ac1a3020203fc64f8ded10e623cc4e98c871bc2028c06a8dda990f068c0808ded063a18d430686090c6636a413b827327a610aa06ac14f0346040407f8c9f0056121c1908059002602ac35d86bf1a3a1dbc8e887ad19aa0d741b080d5092633342e58deb102d274e31a8633268923ce0d1810107e521ce0d1831d03690fce2288dda863b18d431b83f3187a0c741f9887326520fcc90048738c6a18dc43981eb187921ce31b89b287e70c740d181af0c6a032c1f986b5925e07ac44643f3834606bc18e80cb08a218d4b05892e877718f4931431d877618cc5688637063a18dc5548609090e183c240848d1522321c1b986e3101618d43148ac30f9d0eee0d181010c6e376c18ec4511551068e24380c30d161a0431983f3025204846ee8451063a068c29b80f305b211dc35a868b0d0214f41bc961304e623cc13b8d4d196a38846c38e4301420eea0d1c48701860fcc09080f31bba068c18e88730c66076c24380c307e604a434686810d120b6414391fb066521ce31a863310e6122c562896103ce276a439c63512b62adc0f389d2863b377422880c3090e0fcc090863501e60c744394a2f8b8a397218ecddd08a2121c06183f3024204a434586810c660b6418e8537050e11dcb0986b59676384218ec3f30346377418e8487018618cc09482d908a21a3434086890d6a0a1c8f683328d6b053c6af8d0f1b610c762288633063a22a424588ae863b030c345868d192605f20d1cddd08a2121c06183f3024204a4345868d019633d40d1817d2b921ad418e8a2f1927357c12c8db0945f18d4439c1fd1abd0c7624381210d1a18cc09482d90d020c741998287145e09cc13b8872945f11dc517431d83b618cc16c84870c121a34344860f063a324c23d91fb145f18d4517848b1a8258049ed4a2fa9aa52e45174c9388ee09fc14188739a7635e470a8ca51c0602841c283bb843a0eea35ac0b90c660b6434586810a6e21cc283830d0299068e67a8c93090e030c1f981210c6604a416c8ddd01961a2c34081a31a5e123435a853710e611dc18e961311f91ad606586b52bf207acafb4d2f819618cc15b95fe8d6b18cc285848b2bf20ade0f5888a8347032c0d186331275068e24380c302420a34319812905b20c4c06680cb01c618d43468681091a) (ReplayFast.packedGroup 6 0x4f4e9e985a8a8930bdca5953c38b7e4f0a6b1c6311ac54ec633693b0a85718bca2446fb83121bea9abc5bf285535463388d50856313bc15852f786524df28d1c1fd0402072cae850f3a5ee4dbc97750f1808e468a686c09d1a193aee277853d0d060fba191c0b302ce0c8a75cc4d707891a8630b86a09d633ae4758838526ad3ae675d90f107160e1c75c50f1a1e20e347554ebb9d7643cab27c4ef0ba210841f7564d8b422714316964b8bb659262de866b0ff536461ac848b1b21591e33884eb0d4d59160cf9380ac87103c2f65141838a17548a0564190161d2cad14b5d872a2d72aa0c0df08c147862e3954083b3085c0ec4da38d360be48f08da2a59b04c49664f8b9f1619428c4c4f12311530e06194c2ac7f0dcc323843908f558162789604a81b12e4a06563d89624d4a414c48d105158ee2ea8d80ac73172435453238c6a4c8a884c4a509053aee75d9108a9f7167ca7d5637884e14cab1ac27f299911660658458ac67032c0ac56318ac249ec153562f98be04c449d562d98fa176c63f562b89d217441dc83f6ac53191c2405627844a09c48ae85251ffd58965d880cb11dd588e2e288e6853f01c48978242817702ec14f526780ce499ab09cb532745335666a816c854f0a3c15353cf8e824f3aa3ec1eb28fa4d72164d1f70591583e82282dd20a9219e2e38866a49315049244d938c5e364a975d60f2c2628949758a0d0b4228f2975c48725d6487e34c921ea5d70a244a592eb13b9588620c8a12ac3f067c3ff56199bea1f3c289931ea5d7156c0f5916703fa354a8b3c1eb0b8a18bc38886a922ce1f5c8c2845125d64d72b0ac1eb2bf11f863f08df2ac27142c900560f89122892367c03506ba1b3c03a55f98c621c4433b87d70e8257e2affc5cd03e21f4c39c95f9ac361582ae4cbaf2b130b5425591e8ab0b51dc16c53d583020692679c28f19e5349e2df8d26934719ac9ea499b8c6a54ac97648959d5e0f2c75641d7912a268c0eb889506a6266a44ac89503ad439e1ea83cf21cd560e24887a70f5647ac3858369012e02540d255778812143c1b4961d092153563bc86bb06d2025402c54ab86022e6a969c4050a1e13fa92dc38b2aee496c66251d3995e474c64e52b581560c8271fc4051c7d32a60bc804302ed1ede023804502f50ab60e082ad1041157e35485fb0abd10ce1ac87b683eb1224318841b06ae171496992b522ca479471687c9195207840fa8431086606840cc91e6a93f172c2e08c769b3f367c8d3544f8166051a9edc043010d49fe0f5927ea6d3121ca9f46d189521b422b1c1eb0ac60aa271ec035013a054c71e8136a68718c48a2525da93e362a924c359272946be2fd9136a2931a141fc513b85f605da777c9b903d652ac1514563a4f6158a776c44306ea1202775c04700820492773cc511dc32ad44dc8ee1090e3b9c9a98c2c9dcf18ec62c863d164217e431c85f5091a2fb41b980f328ea3b9c38e8ee918aa16749838ee5040a49245164ee98b8a578a773c7d30e724d74a888c55145a3b962ce959c9dc326e431d8c590c7a2c842fc85f50caa202c3e9873926ba544462a8a2d0a9e174c7708c2d2686030c065891d01e612940d7812105f6344495892649dc3377ca6280c3250e2df276fd39f17d53b762f9953e9db70e542c48df89db310845a44ed78b8a319a76ac6930661368e34d82f91b453aee75883891d753b4e2ea84268483173c0388240847708ec768c50105453b3e2e985729c8f4584a7c4c95815a325267ac1eb137933ae2ea81c4997b19b465dc62f2275206605995828f8b0be419946db87ca4f322c6c0a519d5133e1f885d522ee13a41fc43278a22140a191c4cf028d083676d95f9041a3b9c76d858d1db60c9c9b48ed9041a3b9cae48cf51c8e012c1918067245e49749d286db0f8e3b7476982751dbe0abc767810908ee3ba48d78eea86473b7465d8eda841b3b6c7768ed304e63b5c19182711db207041c8842b28be583c777928f064e0a24ac48275046e3b7c10687150e3248ec3e1938d10423b947688eef22ee50fc25f88191dd508361448cf51c8e32f410693a51daa0aac12b8edd28420b62191ceed1da60e44b078eef04e23b64a2f928f078e0c9c19183e31dca3b8420385b3067a0ed43c487c50bc13b8e213945f085617548b84ed3abf23b8c67a8e471dc20dfc7718ee10676583c777840b064e33d4723804b06d648ac13a91491dbe3b4c13880a12c254526771960f1dde102c19382751dba3b7c0808ee11d9e0cec157818d229132ee13a93da864732f465d83231db90c9e1398ed70aee3bb419382771dde15ec771944f1bf25354773928f0512517c67f54d584e23bb413b8eef04e63b5c2bd8ee30aee513c6fc8ee519ea391c76c8ee10b66103c203802f071247b497c855b0b49513e1bc8eed04ee3bbc1c88ee104e233d4723802f1dce57241398ed7080209d4aff8058864f09cc76b85771dda33d472382771dde09d4138857b1dc63b8401783270b4a37e4a278ee7251e517c2e883f6a89f33d47238389132d0c9e7768cf51c8e0de41c88ee72b921004aff8cc5064d016e107802d00b533d667a8eeca287450c030536984e23b6a8edc3fd03020e048ed800f1c2933d667a8edaa3b70e04b0c4cf584ee3bbc76e8ee119ea018408e801d23b63b8ca6a9584a3b7476c7738ee9070e)))) (q (q (ReplayFast.packedGroup 6 0x23863188d3f2c2a319a459c93918da34fc5c94823958e18b453688b10ad334fc55f41a395023814ac48af127e626545e694fd03d6497c5a340058d0e22ccac488230a0e0beca7385c7000a238461141998b7a300a002c2fb0d260bcc65281991046141c45994e705ee1a3434882371db62bac2d185e30ad215cc4f183f904a6097404084a90a0e06d41bc82ab14d2362c23b8399014e00147c990031d2a3ec405081a32b6d3e4e7c985e520f13e4e0dd85ad045a1c9c90880e90bca3eaa002ce751ffa00140748f970bca3e4a002c6e922d648ec35f8059000a00bc81c901d0b5a08b24f1c64b08820e6c1c889e28ad31a3417982fb116632940fc856925d92bae34682f705e60beca7388b31046141c0cc8edb0d2632942e384410cfe1a4411b917f24ba480c1f28aeb0aea095c0fc92e52ca211dc53452e586f2192c2548481228e3a4c72e8f1aa4bb335c3258d011c0e380c2548121260612028bfc2fb29ce208c2838aeb0d261a3433f86870d22572c13183f89db7542c5754dd5927231b4a2c8c4493371a4c348839107dd0666411850705e60bec459864b29ce110434986870332562407984811baa480c1a28edb0c460efc4cd8aea9db737e43439589088219fc90d8aea9bab141c325868d0cfe135c7018d5102da0ddc2a7842b1a624e7a534d25d25d906660cc88230a0e539c25582fb15d523869708a9e8f97518456344118b7e30820ccc82308d61a4c17982fb2ca2121c28384f91166539c2e382f70d1a1a4425592e5023a29a476d88e11baa06642a7899a83331f2c477893911ba223448888b1124e23f449a882f051e4b8c892917f2442503c01b80c71026558c0cc843103ba1f343528515082248ba3e5c7cb28772ec4a2b8a808f975044a6d87cb101a193c31d912517f1504655f9457186d375617b82f305f6539c411850709f22b4449d8dd5172a4a1c0658c469bab1cfc3e68c6f29b62f5a470cc231baa238276dc8b30d1a154476d8d509bab141c27c8dd50a9e52ec32788130f9a304ca6d89049bab354454f94111ba94b96255869305e60becb2884871166192c76d82c8a5c3304c4829459180d3b6e31188b30b8e1a4c346867f0d0e1a442b981db04c607e4511962b153e3756a1d8c2298eb1a4c34895950ae52e7620d9644904722cc32584410d260bec179867f0d22360c26d8d0123f237541a28c751046129c970921b2c825662411cc751046110434984db11660bec1798d831a0237541a291f90c961a449728edb072a0b3c51181f9267123865ce8a7128ae2382972c4410d26136c17d82f31b0634046ea83450cfe1a44972921b267a59060fc8a22a5cb1a4c9724c7591660bec179869329ce31d2905cab71156067c53c458b8d1a19fc2c582ce98eb11046c18d0123f212ac2528aeb8b8a16f463a48239166110417d82f30d26360c68091f9090e375409584db0c961a3433f82ff04ea09fc70181450596007c00c8aeb0952208c56184ab023a0804564897d23521d344068655277a16fc4e1497d92fa16fc4c04aeb8d1a0bcc3498d8305f6380c6a8854f25c922ce459848729ce0bec17982f72cba2bacb32920b060223244c680cb25c612ac59b520b91661294b398aeb05f6539c90592f1986e067c488520bace6599457582f305f6539c459965d090e12fc255920b0196067c9718c6ea4170a3c49d88c925c6482c32992f12c8159ce17982fb29ce22ccb2e9665051e2bac24384410d260c5c3b087670e721d2c3e682a5235204aca0584dd09f2145c61b96718196249ab32ca5b15d60bcc17d94e71166597424383012cca4f9c458819f094a2afab32c8b309562b42575c2f715d62a029a4d1872c652bae17b88b309562f5c17b88b305e60beca73965d090e4d2445a945715d54d2631e962526915976536848709562dc4b2e80cb11b959769718b94a50323745b89459172922cea7385c705f60bcc17b88b32cca597434386932cc64a02b37c5bd2cc22b3a5c0c5bd170159962de8b4691670bdc45985bd17a922ce17982fb29ce1a4c4598ad90d22596c18096650a0e4a062de9280acd316f449c56659b0604ac68087f322b2504256cc5bd159d22ce52d82f705e60bec2e394e72cb65994343966915a62b64459819f28b22b8cb36ce0515aa59ae244938188364e02b34c2f705e60bec2e394e72cca2c6457888c90196067ca6f56678b7a2312b32cb0b0d261a1c5959663994a141c299842108f9598646c80cb16d948361fd920ca5032b3c636893917262cd4622828d033e032c1809280acbf340423f565d980e241454f8b631616032c1468301054a1cdc39c92510ec255a418b812b033e502c609565b8b8a59662de8c76a9cb1a4ca7256578c8627cc974848088fb11046c18d0108f9595630c8480aca7515c465565188da34046c15461987a51844974c7592562b3c6318c7528b230e26d2c12b1b492da65338b6916fe235ca2c8b88817b02f40a5560581b2037c0124d0d82fe3432a06c4ef28191b4632386d0a4b700bc92d51db814a476a959c181256535e631b8d78994b0ee4652541b8b86506aae6c4ab2b9907ce2ad81f286b7156c1ad532f88064cbaad6c3c92b59550625a9540abef1a6cb0255d787fa57daad2c09b2b49574624f95d6aaf30544abc55a182c2513aa59c0632b414236309861b0bc6165433891772119) (q (ReplayFast.packedGroup 6 0x41047ca832989861014194826894e3421c81d8fc1037640bc13447298986101427f418980ca130c20284c523be012c7304135894a04d40c48f23094a58f4292818905f61a1c54a812702520f5e0788e36831304d429284a514e2142c2528525026a062439480a107ae2e64778826922d61afc78c82571e1248541398f0e973314940c48053094a04d4285872907ae0484025963d000a0becab6825304c2097471b80a700ca41ec81390b1214e3eb40dd91d704d12bae908826887af03ec1eb472980a60bec17982f7018600ac09080f308ee0c44538815101421ca438587090d7a47bc02c86d3034643941bf90e094e33c0c12e8ffe8e5305fc0a89372831304d4252872922d609a40c44729894a04d45388729031306240828ef104ba3eb2394c729018604d429284a505f61a1c071812115d62a5411b8f19048e3c4c41082751e552bae5758f19048e095c78981bb1e112bae06180e302420bec3438a959a060ac49324a71831204441ebc20d04ba3d920c4ce5104ba3a4209ac5252c7a1294285800505f60bcc17b8687046e29c409a815302fe343467d870b006200a49088269031203ec0888e6083133d040828e56826b01ac9f1852509f204ac25283d72b120c448048189152a267c7a680ab00622bac0828e71013601cc3628099026a068e0d188ee95d701ac292812b133e103c7c78c5705ba589c7fb4a9581f604447c78e7104d21ba48b586c70d7e2a521ebc4a505b203cc7c782690dd245ac8f786c723a21afc1eb81111ce22a563fe95a5078e403c1e7837f202a45e480943d79f1e061c0568d4500d604ac4cf8f4d026e4bbc018900f085e01ec1eb83cf227929c654a8a70959b192c8fb8dd2952b0bec11b80f1200a054c0bf8cfb004e00c40708f6a94e33ed413492110e1634348024a33887235e42c0962882b3056438086fd230a462ca914823a61a48e23e4c3ad14e111f606594d72c65001600284a50d0e1a4c179800505f6502c680850719f2598ca218482800b1a4c22094e30009057e9da8a6c828b030c9b3400585ee0bcc17d800502be051431c86470c9611f455f8927170a30dc566866f1abd11f6652930908fa19bc9408a6c88fb11f44778a811b1e2ec223ec47d116251ac488447d833e28cc5f5848b131905160af82f705e60bec00284410d26051426e84f929ca3294984844108fa2afc4588a8114da2aa40cf866f152911f623e8927170a208c61b447da50219bc57587cf0ec21f244058d8f17624bc4a6d847d1a4603cc368946f18812bae46e89110cde162e245953e8a2b03046de414585f60bcc703815f028a29b45c28d69250105166f5862b05e60bec5cc8145014e135c70384f91a0204ac0af82f7000a19bc40d92510b1623bc54091a90a2a121c24f943a8a2b21345e288ef0c56207438187cf0f9237bc5d892632c4a58cca7b8f410a2a3dfc0c1819d2419162e0028deb0c560bcc17d866f0f9e1f245cc8e0709f2162c55f88b129b6121c2458def1551162e6f580050b16121c575458b8cde001417982fb1bd618ac40d9251025646a417f828f1c06381c6808441090237bc76d892703462444245858b29793b6e17d8d5f25e2355a6f5c2fb05e62e6470384f90256057c17b8005127631bc5688bd7172a067c318866f2556207424387031bde58cc6234d69893e37ba5ccc2fb05e63404220847f09522e62652c93b15a22e5462388238cde208a5ccc44105f60bcc680847f090e00145cc8655101631d4243815f05e60bec6528b85093e4a02652c00515d531d6315921714d92e6617b82f305f6057c0028ad1090e18c449d8c6f17ae2e545ff819f0cde4ff2575c66f2a7d15a613d826480ef027403b45198602568a0d1c3011191057e17d82f302be190c220940b0a0e128cb2f415f85e60bec0d1800505ee15a453682f705e60bec00281a30ad21a4ca698b710ad22d2c34386930ad22374220815f2b122baa0afc0cb29ae17fc5b18b85054a067c9eb873f2856057c09587cd07aa146426e4aeb8196535c3188677103a357c3a087a3051a2b341548deb16164f5c0ed8359025631d4a1e45698d0e1a4c2b448b3973e0d4c5cc4569a9a622cc458866f15d62aa4317856895d729c453b8a730c5e1c443eb8aeb14de3814a428a79249229ea575d5c50f9218bc1a98415091237c428d8157259122cea6988b294d3237c24488e4916718c4337958928ee22cc92f881b0e8623bc35a888d1192166c470d54d126922ce14786310cde357c33b91910ed25894978847d931a0c5a0d1c68728ee0bdc17982fb000a12ac0d186930d0e23842cd8ca508fa598c27c88b315022afc5348a8b2416543a534c62d14da34fc45849e3851e07ac9e148b38c624fcc4f188b318ce31dc4d18bf6916722cc49c88dd0d6a0a3c9e148b3a7e622cc53494d3186d29a6318819f232e585420d899c93c72654b0a8bcc91c31a1c349966303463294321844106ee595c23d848109f2340490193f311c22a045d888b311dd23869f988e1152222c45548abf0912067ca3148e1875218c49f988e125e22facac4898c91c318c49f988b3127235a449a48b38c62032c40e91910f461814147845516b612245c248238196481a0d1c6930d0e129cb318343290a38140d1882311662724b2689c6916718c49f988b311c258545c548e1851e238449786b52785) (ReplayFast.packedGroup 6 0x4b424386930d1a19fc34386910a6614dc15d959322b2120c9a9819323f2216c860930927c62bac16782ff04f60a0c57883771a32109c2d4952b004a07dc9804af1884229c476f4aeba61208641bb842114e24e7ca7a46a18c961a82162c64b025a121c17d80f326a634a4312829909022b3439482c502492b360798123285e00fc0704a9586ee4cea126c24d025a121c9a94a8f8b7a46424cdc2f71501261e2cd88ef9756261c46fc5c52c290aee0808536849b0bdc5d882f705e60bec002812d05762eec24386930d0e14dc0c985330d1a19fc12686432a624a94ac481010906564c1c8816d06ee166c46f88ef0ab22d0c5a38ad3196a25ca46fc62f159e29e46938a6e849b0bdc17982fb000a04b415d8bbb090e1a4c3438537032608dc12688df133627f453f91fb234e1c048c294d89337123459c8a6f0ab304c40659348849b0bdc17982fb000a04b415d8bbb0cda18bc24386930d0e14dca06899b01e6040407880ff1a8a2f5c12694710c423b949cf86a9101a211c578424d8d0e1a4c09684870a660bdc0028bbb0d1a19fc34885e3049a18843118615282a05b41c887c90ab2457c0e98d9513291f266c581f90ae9093617d82f305ee1f247678257049a4eac1424a71872215b24cdc6870d2614cc348848322b20e442b687c98cda18bc34986870a6e064c9cf881d0e061ee45a588ef026258cc69e87c9159d0aee27c812d000a0bec17982f70d0e0aec4cd958911de2d2c5dd8bb117ae04c42468b9b08422e9c2e38cbc91bf23b424688de9337001417984f905f60bdc4cd4999826210bc4cc499f95d61c2a4cdcaf111de2d2c5408bbb17625894217813109924f7c3da42bb89f204b4243800505f60bcc17b86930d0e14f40c982ba9333463cad1494395a6555c52e42bb91de2d2c5408bbb2c4a05660988158842b03cc325868d0cfe51d424090c10c4a110c16682150049097626991770d5504be14082cc825b0bec17982f70d0e08dc0969589025e09744fe8a5d2c7a594c59e425d85ee0bec002812f2c7a0ca2129d17926b6120209ad5c914fe2ee48fd8822825f04b425286930d0e04d429e82f3000a0becb1e958903261a44097825312864a4c4cd8655194904be25281350d261a1c29e8193025a562409782f3000a0becb1e8999133e29c498493e30d220aec12e831922ee1d8c3b4915b101a19dc4cdc655183d0aee25281492c7a4f8c15d828321423f5416e907a85771a1c34984a50a6611c429e95892612064c346867f050a0bfc15d914d1c3242fc346867f22d245dc4cd8c1f17d529c600282f327c60bec0a4827f04f20a0413990a11faa0b74b179089211e1794a9f499f825a04bc07986872b12192c25282f3000a0bec0a4868d0cfe51d424090c10c4a110c4cf82cd04f2085410c8025193e168c7f7499f825a03cc2529475025e26643498687026a14f408b95890556064c17f827f0506505c18b87610ec61ce44068691133e0e8c99c8ecb208641d48a79114933f076c56b83a31d621b8c54749998d0e1a4c25281350a7a04b4b1e872901e6192c09282c50d431204a45827f0d410b16162801d06e20182162c0f313323bac02f803d06ee0864162856984ea15a2097c12d0d0e129434981350a7a04bc9a987289333288c5664729821a0bec394827504f609fc6bd82991c6e4e8c1324729821a03cc17d868d0cfe51fc59490c104f238dc9d1818984e60992097c12d0d0e00141798693094a04d429e82fb0292377c26a80f31e8a3d047c0826922d61ca472b81171ed504b625286930d0e04d429e853309f20bcc00282fb02920bdc1888189254a043408081171bbe04b409784d51e8a395c7a08f8104d245ac394c6bf2a1a3dda26aca6d11ba032c5b8412f825e131c1808fdd21d63edc753826922d61afca8690e0898f296c46480cb163104be7a28f6f03460c040988b20825b0ca40a48b3d1196297459f80cb1e8a395c7a08f81098e04bc0968e2a83131a1c18884a50d2614f40c9853309f205240c48b4b15ca29b45ca88dd051a4f9c31e9285018613520c4c193094a0624394830127ce58bc7ee4729832612945908a5b119204c47ee8fd902b2043426ac0cb1bbe26320c4c4a5031204346ef832997762a045d89625104506267ec90c7034604c45dd413585e6001417d8149094a04d47ec832905e6001417d814904ba04d412b82370e5203cc26a8275031113562528f891df63f2c019850b1f8e09d40c08cfb013a13544cf472985e6001417d8149026a1294194825d1df6095c7e580330a160bdc11b83111fba06247e3818319f602744cf80fb09ab044413986c0831304d425282f3000a0bec0a48329048e3f7412e94b31df60bdc66b810d0202045c7f68f451f12120c68a8e672bfa01348bb809b242206247f34329894a0bcc00282fb029204d47ea4189880a48ba09ac4a50d261a1c09a85370312040484b8687094a1a4c09a85370312040407f80f70256095c12e823704e6266426a41899b1e1a1c2528693026a142c0028237090645dc194824704ba095c3948189072633fcb1b472994e243a20c4c12b1a2a2e6454a81bb0e5209a47e28ef11cc2026c0c447298dd21bc491d87c710421ca48764d8f894a04d4285800505e60bdc6a2848322ee09d4194d0bd21620ca47d64d4581e60c425ccd08b1f420ca60c58328952b))) (q (ReplayFast.packedGroup 6 0x4d9c59e412d800a0bec17982f7046e04b4126812f03a6097413082bd0d0e1a4c24393e30186377c98482df098e18f4180829306220624108891108a203340a48fdb233e135429e81931afd1356285840f084224142e38beb19f64b220c4c0c31bbe131c18081891016211a263c301090e1a4c34388b1156a2aa409889992b4613e43a585370ec2508a16fc0c31bbe2b4462380cb12750af612e824d04c20c0414981d3000a0bec15e8ad1054a1cdc928962f2b450af612e824d04c2001417d82bd0c7a0c04328880b0e96568c458813115690af631e82932349098612e82f303a609845ca863d26a229b2130c2f305f6030c6ef84d484bb04bc17982f705f600140968ae50d0e1a4c243825c83a704bc0968487000a0bec17982f70d261a1c0e98ae504bb2c844648a5b02620984943825d0e7e4a2c29b42618186377c263425d89f2296c14788c9164204c494387372316494426482df085e4d4c4c641d3849a001417d81d3060209744588ab502621d7cad1425d8526097444689b9026255a43a69185054a53640618ddf13650976180953104ba32dc18a86b50ec6166c3a288e084bb0c04658818985261ce43a582a52b46030c0988ddf0311074ea98812d000a0bcc34393e314da18c40e98e050b362d6c5c78985041209742de8b9284bb19dc6fa8721071a08820e9cb8b0c6226140f59467230a0854354412f825a121c9a986872b1203cc0e9866f025a121c17d86930d2204bc488893b116208444469167125e0974299848322b229c212ec24d05f61a1cac4893b116203cc0e9866f0c96097448285c724be355c0ed819304c10976002868705620974b27412f83a60014097818902621a1cac482f305f60524079866f025a121c15e8ad115521234228844d152215a427c84c919761ed42e385c5101a2a7c563950b0dc515a634986870a66120c1c88fe4857b04bc09684870d0e562498481d30cde1a4c06582bd0a66103c1818df4857b093409780cb13661a1cac48c4703a600140c4813101e619bc27c82bd15ae076c0f58c3d04c2064c6ab83038b7a3112130c12d090e1a4c34386910a7a3b3c2ba862304c251d20c4cc2d01962ad2097c2f3000a0bec0a480f30d0e56240e9812d0a1629ac27c812f088a0a640608d29021a06241818c2d18be3b9c55a91c729b10c0e3378131057a4a1c5688aa9091a32ec2e38a9105622a7a15ec7370e82462c40a84c90bee10bc3288c46831319bc49d88b104220a3c8c882b102b3171c482412f83a619bc17d812f11620a3c181412f8d0e1a4c096848701e60624097853d02420014325869102b2189424083931956109c93283752a5d056634380f3031204bc535958909f24c2400281d30c961aac0ac828f0cde596c8c841598cde2aa455a8ac32b7104be17b82f314d61a1cac484f92612001417d814903a619bc126850b0326335c15e877b025e056446b8ab5085e04c49668f430bca3d1a15ec2fb000a074c3439589032619bc285828b057a22c4181ca8f12710af6984897c8423244424688fc83131ca417d8e37274615a4079864b04220b3c13c818884231a44343958905f64e8c09684870d2614f41798acd01e6192c312848115e2188c76782bd0516038401f8349000a05240e9866f05560934285888f0606084498482b10da24e7c3548ca523222034371421186ee15dc68c827715923ebc1089052911f0bec71b93a30ad2223c8054af187224ce2447c2fb02224e8c71b85691f763aa47f08f2d02a6223a575c28305991aae09684870d261a1c29e86910f920984a3a86ab1d9e484c09047c98f9215b2566cacd053234a2535c00505f61a1cac481d3049a04b424386930a6e064c984850b0ef625f646b866f156a2b646cf48d7851e0a9439f8703234e317c466cee723491deea6f88b082b32aa40ac8c2c83a71a1cac481d287eb233470288df11ad0b1615d848284c31a3433f8471072245348b441d3825a121c00282f30d261a1c9f181d30a7a09845358b910c62103c9ee426181e60bcc09684870d261a1c0e9853d0d1a19fc162812104c20fd431194750a9e4c0a1fac69305e604b424386870a7a09843488ecf242615b413042c595d6074c27c80f3025a121c34986870c96001417d82f30d1a19fc1309353058a0d2435583770a9e43041fa46ab825a121c17d848128ea11141fad3a31d9d0d26010801d01c10b1631584870a7a10844be4261930a29b45c98b8b0b7e578a129c6230ef508562e28b8a83a7064c179824d000a4f8cb1e930929ea0bec17b8aeb2c7a4c240798cd705e613e4162864b000a1a4c34881d30d56111422183c5042a0afc4be83f515e20984012827b2601085698482f315d613e40968487000a2d1c10a412f850604ba0e9c2f315d60becb1e82c5022e04340798005029211c412986230692030498482f705f6335c27c800505e61a3433f83c503a62d1e578897d96fa2dc45c98e3516c5074e311864b004a4e5c6c5915f03a625f416782750b462b22129caeb08e20bec17b80f319ae192c0968487000a1a4c346867f0d22430431382971696094c5a3802506e20fbc2d3856d273d2d2626a82a884a7192c1298345144602045a44b4b8d1a2bac238867f0c96189c17d800505ee03cc66b8375144609745a3caf1193e4e7a578c6930d2202041fa4aeb85e60014162864b049a) (q (ReplayFast.packedGroup 6 0xbec002812d03ea0adc16f86870f362adc415c59b28ed1e6e17b82f305f6001409681f50d0e0adc09882df173a191c24386610b36482c15e958914a50b7e34982df0f362afc31685c51a7d1e6e53b848929a629ca16fca810ab604c434386470d261a3433f82df0f3610e424e94872cae37f44f992e9146656d42c480bd1f963f4410e81111ccd1e6e316866d173a2a84217835726411dee2e286a885bf04c4343895b033e0af4ac4894c857b0c048d08518856f001417982f70d0e0adc59f8a75131219bca3b859b11be2ed215bc68703ea04b400282f30d260adca42958928ee166c15e8b73163626d4624830129410af60cf82bd16ea2c749f894df028a309a15ec631033e171469f950f16a10ade3438a63155619bcac49477149e166c1808aad0b8a18b4a2941f585ee001417d81f511c6229c0ae891b05e6234c34388812b1251dc45e859b0602528448a41f582ba04b417d868703ea0adcac48924856f1a1c17982fb02ba07d415e866d0ef6521446d82df125a171415b925e8ef71a1c17d815d03ea0af4318877b11f6268c49b477b8d0e56240fa42bdab1222ba0fac68705ee0bcc17d812d02ba0af40fa88d5115222fc492830128ee166c44194a1123d07d634382f705e60bec0ae82bd0cda07d4457889d113651dc180859b11561714aaa41f585f605740fa88c705f6057434382f705e60af446d83010c6219b48a283d18b7a24da0fac6870d260bdc17982fb02ba0af4336948528ee166c1e88879051e07d22c7c8df118107d643e882d105622142e281f52322163c43f43d18c620bec1e888f7134624aa1e8c66d11bd0af6336889f11da51dc2cd81d390f6588cb0a88e6831318f48d2415d82ba074c15e828f0cde06240968005250e1cdc8c5925107a21dec8d285f71dce04c48c88d5d099a16bc636477ba50e1d0440a912487a304b417d892703a6062415e92870e822054892815d8d264dc40e98189057a0f44943873f0e060574002879b1b0e1dea3cdc18903a6057417d93d1057a0a3c3379191250e1d0440a88f10b8a242416f946f12151dee9e88c2c8ebf17145d546b389522b321e8c2f702ba074c15e828f0cde0624349919107a210e49e0849f0e8e171c5cb43d1a7a22ec20aec6b3025a074c15e8189000a4a1c3a0881502ba0f440988be905be51bc62543d183a6062415e92870e822054359812d05f623d416f946f1241057609682fb07a2057449343d183a6062415e828f000a23320aec1d303120af49438737051e1cfc381918b0cde04b4349919102ba01ac5f993c10ebe0f4469e8c368ebf074c0c482bd250e1cdc147918b025a0bec34993c125c21a4c67f83a92a4e4692359c12d18ce17140e982bd03124f2215ec1d305e604b415e800516e619b40c48b810d5718aca0342bd8d560bec17984c70312074c15e848b11a21acc5b5863b0d6d1ace17984c70312074c17d812d0d560af42458b4f0c9a0b7c4bb8ee916d10af617d82f325c623440cf82bc8d57131c17981d303120bdc9e88b3c857b0c64a0f87610bf24c420e9c2f314da04b4002864d031218ac348866f057a2aac2638aa103a61e6c404881b24722a142e28ab725621aaa0e9c693000a04b40c482f703a60af453b84c715562a8421781310c56462c9288d3d099214641d484f914a21acc40586ff242e057403583d119fe2a5a359c75f0d6650723afc64d150a1952359c3730d5751bc55c44c78d264dc215ec005156a0bdc0c481d3057a067c4cd42bda34e1c0c3b383191501074e17d88b083130a4c096818903a651ec55f41d3852604b40c482fb03a6504445441d385ee0624540818905f6074c45842938d2605120c4c0c30d264d9c0c482fb05ee58920c4c189018618ac09686930526546415e80cb098e1aac3598d3e8e53171458846b3857a030c14986932a32032c26386b30b8a26ba359c0050186062414986932a320af406584c70d66171461346b3825a0bec35981eb0f951ace56b8741102a1acc2fb86508d672b5c39b918b0262464c26685af1ba91aae3378569985e237c4d644c7857a032c34980c3052654640c4862b098e485c40585690312131c15e862b1a7d131e15e80cb0d26030c14995190312131c0ed8ad70e821ce440a87610a6615a609682df28de30c2299c19f0631131e3488293098e13562ce933c898f0af406580c305261a4ca8c812d0b7a131c3b1880d0ca218ec61f44c7863216f40cf8c32857b030c09682fb0d260af42438465124e122c48842bd857a195216fc69125610af617d8189000a247414780c310161ce456b82fb025a1a4c9b3891109aa1ad2149c189051e030c096800505f61a4c9b38293057a0b7c06588fd123a10bc263892f09ab10bca0781db1d9e153c6ea92211269131e359949a862f153c76742df8d26030c9b382fb12220a4c0e982bd825a0becb38812d0d26030c9b38c3685271934096869301864d9c6914261aabe0c5a126c5bd2a7d0626061869326ce0bcc53682f305f60624002824d0196234c336953f04bb16f446c424d85e60bec34982f7025e062417982fb11a204b45b381d3833e4de418c41898d260bdc17982fb025e001409680c3090e11940c48b6716ca23440cf866d1aae0bcc17d80c30d26121c232812d031229842de96608313122c46a80cb14c905262a28df2825f030c4658a5d0196) (ReplayFast.packedGroup 6 0x4bc17981f50262057409a8983032a032c225819f025a0bec002927905522b8c0ed81eb16d2097458f87a484bb10bc31886912472121c24480f316b215cc2ba933b22b22e448bb839109f244fc6988b6083eb065c0ca80cb089604bc0cf815d05f6001409a863105e658cc38086fd0e0a46143cf918b24a2074c336867725020a9c0fa8d5c83a753645bd4195898e05746238135825e065c17986930d0e534c09a819503a609745b8868705ee0bcc0cb812f0d26534c09a819503a60974ac4819f02622634130425d833e15640cf871f0196067c93c82a92b1225940f5966d2879074e0ca866d025e0bec343869305e602f4a6981972b1209740e982bd10ee22dc702858e83a7074c43f42bd851a19b421782bd065216bc1fa432991f2381446f8928857b21f44438e050c7e0af4442425d8d0e562409782fb0d260bcca69832910f221fc43b830104ba32c2194c6872b1204bc17d869305e602f4a69832904ba1d8446483150602237212ec195085e0de434394772b1219b417d82f3017a065c31887cf0b4a097439c8631051e2b5c0ed8ecf0a7e200cb33863f0b7a24c2194c90b11a216bc45d41d391e2381446f8908832b04bc00282fb0d0e0bcc05e819511a6245c44095890b5e22f20cac1350d260bcc05e94d3025e00140ca8b65185226ac0cf86872b1213ec5864195826a04bc0cf80050d0e0bcc0cb80cb2b12537c9f88ada826b001409682fb0d0e1a4c17980bd29a604bc0cb8237026a312c5b989b512263094a6c87370e865534ac48b1a826b1a4ca698b850d0e04d44909589117e0c042b48882826b1a1c09881351862562458795690e9a26b43a2954c826b04c421780cb0ab253640ca87370e7e462c38187a31a7a13246bb8457080a0f3c01a80770a061ef4362412f832e02f40ae812d000a0bec17982f70d261a1c348812f16822ecc4728bc3177e04c4a698ba9019604d45de8e0529b2032c21787370e7e462c38187a31a7a35dc22b83a900d60fdc45941358a82262c0f585c52c6104be097800505ee2eea097c2f702ba04bc09a84c7175d04d609782f70d26534c5d8412f885e19b409682f705f6065c05e82f30d0e04bc24481350e520ca45348e0503a51ca65a28b392b1238145698b43051a18fc15e432982621564a6c850f2a4a1cda09ac15d05ee2f5a097c2f705f6001411b82f302ba112c3498687025e562409a89fc825f04bc2258328825f232c097894305bf489491c419785ee065c54042bd8b8a4aba0cbc69305e60bec05e819729a604b400282f70e521a1c16f9589129a256c4ac894f033e04c415e42df8d0e562416f875f8cda19bc53142df8ef60b7c3b08319062a067c1808a5085bf1d2c3af82df15562944098851885bf067c18c87630e8a1e6c70282df27021224554479b94a6553456042df950e04c416f477b94ca29840cf83190ec257142e28a671c0a59ac52f475f8c5a171490b472985e60bec44e80bd115a065c34388752b12226c2d7c3010ad33374aa644fb86024674aa642df9142067c52f8a6f057a292215bc62d28950a4e24e8cce832f057456840bd82ba02f456882f702ba02f40cb8bd6842b127c6674197898e065a0fac42f2472454469e8457091213ec2d783cd0aba00ec97c4197832e04b40ae8005017a07d41798691042a2e0c5bd8b6f033e4c7c217866d0c621ce43ce87cf055248e422b84890aba2d649588b88842b4a1c39f8703033a04c462f419da7ae31ba0cbc15d017a07d40658293188d02f60fa8647025a0bdc3498687056e19b416f8215017a121c330859b032e067406180cb290e15a434982f7025a07d415b82df042a1a1c05e8487032e067406194870196191c330859b0c6234fc360c5c518790676098877a832f191c24386610b3604c4147866d032e4a1c39b873f23161c0c8d3819d1316237c5de419d8cda143c8c8915129a61d7a0cbc0c30196521c47740bd842a0b7c0fa82b70cda04b400282fb05e60bdc349868d0cfe1a1c39480bd0186032ca43898728ed02f605e81971bfa208c5d44197851e166c4c58bbd25aa534c5d440bd8262208c94387370e7e494438191a9234e0bfc0cb819d176212ac8f494770b36191c21c94872cae4ba451981112b6a162405e86c08e530adc0fa821502620b7c09687290ef71dec8c393d68ef71a1ca3b81310cda166c31886872b124a1c39b918524a214643bd8b228e530adc0fa821502620b7c09686930d0e030c06594870e525624a3b8b0f0b3626b418094a5185d1ca634980c3290e0b7c0fa80cb056e085409886310d0e067c3cd859b2b1234fc15e87288f371a1ca3b421585be07d415b812d05e60bdc3438691042a20ac416866d28ee166c3cd482d8cda51dca42859b033e4e044ba88df16a920ae5a0866d290a2ce420d863126ca2d0c2e28df4842b0b7c15b866d0c8e0bcc17b8687090e19842cd82151686237c4b942158d0e191c24386610b360b7c15b866d025a0bcc10a879b92f6237c5bf42158d0e191c24386610b360b7c15b82f30cda18c410a961885bf07d415b866d0c8e04b417982f70d0e0b7c5328a5d0f36121c330859b14ce18b42e296188f3729740cf94852702297a16fc2b703ea04c43439485025a0bdc16f8a8914de067c15e958914910b7e15b81f5025a001417d82f305ee1a1c16f879b105629e23cdc2f705e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114e229891495a7032c10644538bfa114a566c66f0cd627d255cc2fb26452ade13c926a94cf299c98341998b8e0662556c045008e05f2555c0251b16216a53ac0f3221128562228a748a8317242e38a1481af035c2a04aa189e21a6c8c14a9b8ba645c24d7ccf9288626ba51fc5bd0b9228fa54ac5bd0b8e306a547c66b18f50cc613a833081eb111407a8480950f19ac4e44a77a5ba252a507d55d0916283a53ac64b293129cea2a826a94df288c96342c98c4618541644a6b87620492534c5511529299e12983a494cb50d45c54a61852a2982531c4e50d292986a6682cc83ff008c00e81fe94bf0be4a4e4a5d9102049a527c92f147a01c460c4a33893658fa37ac49b08c10b1e37a82c6940b527c60c49fd861e0b1a1e1c3c30aab0204a97446589e61174279843d2c0a119222fc5570c421554b02845e8e3f099c38f826a93a3036c51149af8a0e2dda14fc5cf053d26b62e48d569357171caf049a385a2253a2a0c13f0a81192610c86489337379ca2249998cd631da4c5c3732ba126262219396930f0c34aa54983885e2aec943497d8a0e0f424bdc4ef0a7925de17d8975810613dc0bc497397ee2a442e295e313391f1634d81b10f89256606591a4866f1a6c19b494f8362368a485c4f7121525364a68ae7129a52ac59c494d96b60c0457f44cd8c5a48720adc15b0999250e06195148797250c4a683cb07923c724a6d0c907aa3c7a44ac895269a0f241ea8e4c92873c8486883cf219524deb218d2c926749e4496c0c328e6385a47cc2fb11f124a606e84b1110924963f387de923f1aa48c2927901863ee470b491bac7607ca48bc8f12a7d24568f285f7299122ae1ac88ab0bea17dc3ec93949227122c6b1490f8aba503a485c2fb01062b740bd83a92a0523ee228919091f31754041826c91ef18ec92948a986b222a247aca0d2a222a42478c66b17f923be17a930e8a732f9429c8bf491db0bd46ec48e78632482455748e584123622223d3c51b3608cc22348e38cda44f244ac8951c95238619d835c91bb433c82f857b21b92366312965491af170492141ab8c7a3e1a0d3c1ab0126069a46ad00102ae3c6a469c5db155d234617a934a919b0ff41b443258ba60c920b9c177237a05ca45dc63b1175232e2ed8ace918f1f4c39c961b26b922ee2de85db1f1506261468188916f0bec04185d504dd22ce17d85d3188522b604980589157172c6c845eb8b7a17aa454c62d2805229e20d84191699228680f865f204d227ea1582a50bfe18149ff44b38b4212cc33086830d0a38023fad18d0fea17a2442c4f508c9220e24589d0910300fc03048758d3614da129c04104a601823cdc37b11010d7e1ea803506f60cec648960306bd03ae3cd80ea801f38540078cc0905b06040c6900684a721d402081c923e6094a350d5c124ad094e41680e310ea4eac1298111110a140c350487584a6044441680e3039221d49d5827f110522160898253905a038c0e48885275609fc1298523023a220a44ec0a52c011dee054877a8f930bcc1744785878e0efa129c1c9110a0a0413c93ab008208041558273105a038c3c281fb0ba6222c5bc83932b3e1f241299159014e50fc07486e91ab2430c83e90b9216642a4447c5b32b59222e325848126761874312888688c713b4232443f887e118a440c33b1101221e42d8d4a910b072402091f310e920b60e4882d110a570c0e48041275603bc1008d8b2b3d221641682731f5d220ea3f959e91030144205922c90f75814230482d905a4eac0798041039221ec100855b050209fc13c82730a46140c1cf837911023eac4118fa91f4a3eb479d8f9f1f4e42b405281830072019c19d84510f064db2440c2731f46045c7c6487f88a200e41b0487d80720ceca94487b905a4eac291850301f20444350482d808220b243ccfab1f1a144c7d644498ce2189c223c449088e009243ac1c92b8514563108514905b07248f9482b8baa3b62411c04d00a23ea23cdc40b2b811dee0c68d0a8e9b1df48b58e9e8577139434b8441254a190c28382bb08fd1d1696b806c8e6f4e8c2b947298cda500a38fc0450401163e3378b948ad318c406593608ab3168433341438286150622480c08a070e642c491428347068c46e44fba4b2193a264c48d0916281a263c9bd03da319a1faca5712c607b60f381ec87a3110423f4329862254dc40242bda2da09a2153c02b0142015a130d2eb143909764b6896f091625aa0fac68f0d0628120e9d32f1afa55ea0ced1b30042473a0cbc0830baa54ba0cac195182e173c51d41958b9a172c50c415d83d633ca09ac5c7103504be3a3862129d104b60958260817b12d499a400585f61a4c0ae8135025e00149b8890e800b04d417982fb02ba04bc46d866f032e0654002892d2c2a222a002c195026a0bcc17d815d025e236c3378197258604d4097815d05f606744818195000a246c217819705e6236c147812d124a02f449986311d9e24dc3109121227e44e447d84f92522231a0cec1970c6204d40ae82fb025e0bcc46d866f032a206c3f280bd12661a4c34889370bb6349454d9218832b04d4097815d05f60f42097c12d02ba001409a812f032e0bcc0ca8b830d2606749b88c34833b313c09880cb29b21cfc381819c832b05740028135025e065c179819f032a07d438f81d283eb04bc0cf871f032e) (ReplayFast.packedGroup 6 0x30c92a860129f22222430d5571361217e31e8a390ca2202c39c8acf037e0a348d280c3038a495430094f90cda26dc51c8acf051a18f48d280c31ad118065188897284e51646b48a208abf18ac4fd8bc111d651645d68ccd174657846b48bb688af18f422b865110161ce40df8a39159e0a348d280c30abe180442f892b2aae377c61c485f851a18f48d280c30ca2202c39c9607112e555c37ccddf14411806300828d0c7a4694061865110161ce440681af26262704315960703e628ac32c95e08abf28e40df8457159e1804146863d234a030c328880b0e72157c0e286f91256555c9998c388df3581c518889728b24ccc51046018c7a19444058739102a1da44c0455f947206fc56784570cb2157c0e286f88abf196431e8651102a1da44058739165a2b3492a44579472115c5e444b58ca2202c40687d30abd115e51c81bf13f6581c56741bf88ae06fc51c863d159e0a3425a8601234a4a6c49c4601851a18f45dc8487234a2e3c99644b594722b3c14681bf08ae18f432891a510161ce430084b501962e6225ac92b0c7a19444058739096a2b3a300c63d159e0a34a8391a4896b2e5c4444457947206fc22b863d0ca2202c39c8acf096a171c31e865110161ce4300445788ae18f4328880b0e7228e45d5445788ae28e40df863d0ca2202c39c8acf10be171c25a485f8c7a1944405873914722b3c28bc45324f1115e0df863d0ca2202c39c84570c0112d648095571805115e42f85d30c7a115c328880b0e7228e4567927901860eec0ed81bf10261f3432684610a2e495433688f12ac2302c48c819f091e46aa230c4b50ae61884230485f837e28e49cf86f98c7a19444058739159e49e406184470c032cfc92a445788ae06fc51c88eb0c7a2b3c14691a50186032c6ef8bac88af28e45e081bf11d618f4567828d28b246945d684538186111e24f8dcc879b180422b41bf947218f461386511016205439c8769037e24cc56741bf947230842e381bf24aa53fc3d093f286a30d4c47841bf9472309c31e865110161ce45d488150ed219348ca81bf0ba60d446078c0309162b3c1dd8c2903b619d4af68c1b16be23bc60543518b8e0d440df864d24aa2efcab04351a32a18f4624848b0c7a1944405879d1472193456794f708a60d4c47884a905b2266a0dfd1951472309c31e865110161ce45d481bf18060d445678c0f0916305431e8651102a1da440987cd051a243c6cb95ed185d0d4651c81bf181e4654601848b0c7a19444058739175230c20dfd195147218f4328880b0fa620340df8c631866172c1ac855e837f309c51c8c350c7a19444058739175246545a08acf0b96217c430848b0cea18f432888150ed2204c3e6880b0f661ce41dd9279018e0334af68b87088e2dfc2178d97292a0d441e983cd037e005c28d8d3d0df21b4a61ad1950c7a30d42458c498fd6494a61aca390c7a1944405873917522b3c614c63d185130c65678c0f182a18f432888130f9a53dc9d8866f185f2dfc2238b5e9853194440987cd288a4fcca7f844718d9309e51c8bd4984b10642e385ec9837122c21794950a7e15ca485d2390186242a5fad2651cf51b6e2528cf90a0e1b6c68f4959851a25625f4d4432831145e2e980050a2d2f0e2de9544977f174c00286352c8d23be2e9863511dd012602f8048977b536c6d293d69773324c23243dd875a0f725dac66b294d2ece2de9252975f174499c95ca9757377c5d4d4c1159d2e762df8b9c974f0adc5984b9d8cd6494a5c4c66b0b7e495251cc66b13eb16f492a498193022e24a7c89f4930357b44c049c1938253e451c4b41968230e25cccc3913622e5e0f59466972318ac34fc5bd0d3d2e3e0ed80c319992e2631e86ae970722dc13888f88a9716742a548ef8d3a23ba192c69d0649255eae28956970319ac12649cd8cd6495249fc93f12a2079c4e64a17946246ac50b4b2da8d22cb25bfcc4d18a622ac6054b7581362dd2534c54f14d123be33988ee9157122c455491b89ee246a15dc4a305752dc62f98b70864f0ffc1934b67814a2d9a2a6c59d0a992dee34d91888e271544a9c401980321c4a260c17f1a36060426040198032478c33f867d0ce619c401e803f1c392de631892168abf18b42af44338b9610ca5bbc69729b92dd601a8ce096e7062cac84b718cea46ba5b5c18525a516360c2858c864f0614193405b843a016a5b4c63129012d9e1fe8cca941719bc92f44c98992282a596d5ed170d2ac62e285bd1659287647c8ab115b927d618089f49407105c89144c9940613242478a1c8aab00742aa4b6586ea16625acd3f32a7d23b692a8b228a2f1a74ae9444789d64c4c476819300fa145c27c844684cf1a0c343826696ab09640444b5189721a6c6424b4f8cd6132a5a6c69b03660ac25a5ca51091629325a3d4f318d92d0e668842891832c8c5888a5328b22302573c0f90905152e1b9854f0a962b9a5a0c5cb18052cfe3358af10fd64e84aab8938967b0bcc01080190462552a59cc66f0cd62602592c42f247d2c7e33587eb091631b258ecc41091631aa589cb2509162c4a0a1c29d02852c6e45c85c111892c36595848b163127ae58689e70b7e27aa586c5c30b9a2cb24c3c2f1130d2bc63358b3495cf191c95d4ae581e229a2539ca7304cd2b6e0659226922b245450085c1141124562e185cf17b9)) (q (ReplayFast.packedGroup 6 0x2c64578886110ee296c448c0cb0d5521de57888610c56231444d88b910ee22f444886a924a6078ca4848bd837e18d417b85d317e222f41d68317236a230a45fc88910c21804326862b117e2c3c58a8b01083219ac90c8b132a7e17642a68af490c316f443048bf917e222448c8a512742162a48cc0cb28b21aac3358b26917f222446288b9117e16f42458419274d2226300862b0c7a1944406888903321fac35448898c7a1944405873912aa555c0ac89550c7a194440587392aae203431589192996222248cc9550c7a194440587392aae06fc4ad869b101a0a3431a862b2a22273444b82f70ba6298caf0891892b718f4300895b033231224adc63d0ca2202c39c89552aae05644aa863d0ca2202c39c9557120a255431e865110161ce4aab88110d62203431594cb184a248a4aacacf0b7a18f49d09252922f032c55d95568c03245c230cd5b0ae61804230495397022b3a49ec59d038d245e48b85d30c9a50da48bd63d122e18ac49e848f11e2254c5798a2b1425254e24788f11402495249ed63d084624f448b808b12a625544f28b03117e2be40f1841700e23c1a4aac4870c7a1944405873929f255744ad49539506254c52889670355245eb1e94e1127a255424f891692db18f494194f892b7256c24788f124aa277a4adc9e50c7a4d4492a80c30cda37bc51349178846256c4b68917083638c4a9f496d93ca281c50894f7082e38c24b3c4172a8e2a224adc1e31ac525564e793a12a7d254e2e38a96927b127cb1e8a77084624f44a9866d0be617fc47891a51342030c7188def091e26d24a9d53f24aa25b42478966927b18ac4ad895328124e8449e937712a930ce2e9826e98632a4420b8a9e985f38ec9294c29a4aa2c62541ca97091e2a0a613c62b0f9e19ac6104ba397e6105c6094a018b8e17245d18a00983718ac53b95e11371305e0f183ba982b30ac24688f0981f17cc9254a03944a301c5018be697f72eac4f745718b4e15c25f8c69b14c52fa62de951c97bf063c97b44499b161122397d23d1c7108f611e872f06292f262e48f8a977f1a0c2b94b55808a2d525dbc42f10052c4ea9f8b1324a524961d689248a2b188c28a4bb38c561fea5d6c5c90b8a2512492cd25124a46325d5c8472906463221fcd69087d065e27b8196975317243fd4b3f8b7a4ef229ccb3f0a712e9e3168c888be30eb42f84b138c7618f45894ba3891e28425ccc5c90b8a28ea5c7c671261d113e3888df123ca1f5c2274b87970a2f141808b2a96834fac6224b3f967e2d0461d4b7fa4aa2cc223dc37108f52d061a98357182d2cfe1aa8357180928e688d8a38965b171c2e28c1694c719c45314b1b8bb631ca588c47f072a1212240d5490ca105b60b68480945728ac579447b890a03f423d420382fe060437582030dd92bbe10e906e9337266ca5448d591aa3d9a4c4d3b713120092537d1ed1fbe3dca524ca4914de0e2c1c38ec694df3ad41c690fe9343106c20b89a094ab117434785729493440c88a83891d9528e65ef841917e128ae20c8af8942f39ec82c838320b927ee04d80a11dfd08e680c8f0b047241124f5c02b005208324e0ce831d6e16cc756499ba21a4d524c8c7570e4a0dec39949818e3a088a4bec64b094a03cc4be496b894226ba499c67109d64c8a496cd8b14dd10fe66684f30ba24f1ca978045087e324c04248ef8c762c72430c5c7160d115e2e49252837f06fc59a81bf0cd616f422b891510c2152c477492b884234b248ad53f1632123457f490f8a0e33e42208be891df16f4335954924a52306246945690c306fc22b866b15622e9ca9f8a5b163211443554457ac7a115a37cd38b0d551ade66694e90c03036406f8d8a84bb578c12e44578c021adc22b81bf0cd619345c08af52a162c4c31d8bb28c031adc0df866b0c9a1be43008b4b0b7e585412e46f98d6e115c0df866b0c56195440588150f9e1da42df89eb15de294c4608b11125a4b8a35bc21508af115c33581bf0df22e0435b85c1037e18ac38886b10c9a2bd4929863b162615342ec85e88df306fc22b86f910c223b62438dcc90c319ac06185bd24a61aac31d8a5114aa123c2a58a4890bf030c6b246f9837e4654335953f0caa170458d881515d22c0c37ac7690a651ade580848b16051806a468b1088af06fc22b866b0c021adca9f88c116960adcb0a86ab08a225aa35bc1bf0cd6115ca9f86b70cd6296c57f84390d56030c37a46b78cd618ac22b87110fae123c4768bfb160518060df84570cd646542afcb0d2a7d115e2df85c1160906fe51c8acf077606fc0f1863d051a46942af84571112032c4d8445794722b3c146863d234a030c6ef8456837f28e4567828d0c7a06fc8d280c30abe115c44b80cb0df1157e51c8acf037e115c31e855f0ca2202c40a87390ed2260431e828d234a030c0d7931329fe53bc92a455f93f618f4328880b0e72157a22bc457147206fc567863d0ca2202c39c88150ed226044fd855fa9f2264222bca39037e115c567863d0ca2203414691a50186202c39c946703b607142af88130f9a180442f94f90b9e218466688892aae1adc6194861aaba1adc480485f8b7628c444b9459033e28846668461122a123c50b4601947206fc567863d0ca20a348d280c310161ce40e292550c0253e442f8861147206fc567863d0ca2202c39c828d234a) (q (ReplayFast.packedGroup 6 0x12b424380c30dfe1f345de8abe836706cc2e595e3112122ae476953e912312d41ac89b28367172c0d984b48e5312fc8bc44b58c5612d42fa85f324391ace2e287288a771acc29d48899a060e8a441c0cb0d571aac2f985ff23491ca62e38a988aaf008450a41d98aae076221ec43d0e8d04ce3389177026508ae8f1822a8df3171c5c646018c5a1ca22cec59d14cd0f0e00e83c28b17153c572415d8b8a05722afc17f1c79114e939817c886718f45a54411851a0a3c4b2408b8822465437c808b009210cc444860103d6114c6098c071842122c2a185bf2635114e0f5949f08a6150c98d91370c7a559c586445398da22ac62244338df2012460c899918ce30f4a4f858a88231be40458049082227144d48a870866527c22986aa88230124441855f2bc6527c208455f98322664633949f2a7e4954929848f166218ec2af8bf691074b84a4f95e31332224449746f98df224a445f88c3135226cc4e48359056d1be645f808b0df2220a461c08b1dd222fa37cc5c52bc62a1c37c4883917e022c4418433935222344d989c901960c7421993cf0fb5220e4418905180e308406585430b7e49fa45fc08b009222fc60c949f133249544d18b30917f012460c949f133224bc37c89991123224461e4889911222fc4d48b6303d6282a45fc883136622ac4de48898b9626a46098b63180e07ac55348838b96578a43bd5e31351200eaf18971111a21dc4d9455f931631ca198d39f24a506ce1ac8aa8811701245638a9f01162afc4558aa90b9606cc53693a12ace172c61741b38c5619bc90b953f24a6202c2478e3b0dc6262c548408b81164e8434d8a9f00922b1c2e582f70366494c71d82d1066214fa045c0490116157c32c96072bc6252a06ecb7101b9157e024808b12c607b45b8865901bb18ac8b18b710ac217d4929408b8abe012432c8ac7138a28f40f1808b1006358c24380dc90072b1c61e89a31226319a045c0490abe293c51e8ac7138a078c04582d11e09193e32c87ce8c0326cc4de88ab1351157e2af8049059d157e2af81ed009218045b894a310161182300c1ed16e2196492a89ee8abf01245638b31182e28f2230c6512c0e38ea1a8c35906aa2f9a167c94b138a581c4b14211898e079c0f5888283eb1a6c9dd41ab85f624ca024c0490a9e3b3c0d58487009207d42a7843914a906ae02494e103ea153c0d594c516b107d6024893d059e121c02494e1042207d49f9862b0f9e1aa492987f7230a17e4501848d11ea26720fac54f038a15cc21381f4859f06ac10894e1117e538446185708423012449e81ab29c20d442438211135e554a108d4e10c56305492985f904221f3c3fb8a031abe2222024c461059e0bec2e9855f009206aa167c55f08c2546c1678461038a193c401455f88c2465432682cf08c21804a7081c527e654fc4ac88ef1f150b3e0d584610abe0b3c48093f329c22554243855f08c206ac0d784f112d603cc4ad84f91a3e29d429b91590d0629c24adc62b24a617dc31d94bb26623b824aac55f08c206ac4aa82cf8ba60bec024cab71d9e185431182fb0ba601246c580ef059d012603e80db00912556401890188c206ac17a830f14c1230e25289ae8abf06ac326855e8ae353fca9f44618ae211840d58571093e255243dc439093e21ea2b8c57112022c7c47788c324a50b3e8ff82ce920306ac2b88487135e230c4ad45718ae2066456c8a9528ae18ec2e389d31201259eb128a8092b753fc929863b126a2b2c4488c4086a354fc2f985ff0cd64e843f5835115b624e2327c8ef141e193a4accb41091a265a327cb1f24a515c676e857086a3193c40594c9184e0d443f54571a99219ac9d087eb28ae24e22afc55f0ae1085e10b82ce8d670b440d986b292ab10e40798a6914a9037616880dd035a2464ae78128923313d452f491597a61cda29dc1b301e614ec2528a5c86170c2c16893b2917f07145ac41d9852e0762242c989004a18941ba8484917b105c60e48b98872127c32580f30535200ea708b588c03174ca1b455f81e61294534453f85a20cda29dc1b3094a048e0798122835718048ca81ab10c214ec578855e8a7718040df863509e214fc2e9853a8a7f53840d58af124a6245449e9548835706ac29f863d0c561944405958d0f9e19b433589b68db716f445f453f917a180429f81c5035618f4a708b3924a514fe300863509e21b6c2e9853e8db71b6c0d5863d0ca2203460d453f837e14ee4ac9170835722e44aa828d0c7a180431a81ab0ba624640df853b0ca2202c4ac8aa11d9e14fc2a7895b0c7a18ac2459561176e259a29dc1ab1d9e153c31e891929fe14ec0cc8b411f1514ee31e864f101618ac4aa828d03563b3c29f88030a9e2464217853b18162eac6044967989a2eac625495b833230ac929453b8c7a14ea4acc61b1d9d24660d588bd8c0218f43158651101a22f49f986a9118716f42e38c20917f171c5af41ab917e06ac9f194e124a922fe4aa863d24de1b6c326895503564804a708acd29ed1b6e30089550c7a19444058739037e49e406186db28c906ae30081c5037e22fc2438b7b081e53840d548bf8c6a18040df81c50ce62a8445f94e112aa25b4a1394f6917f07140d884f105f2050496595dc917b13ac0a095951d9d22e68ca8600913708246204889891a2a4243bc63d12b118063008889117e) (ReplayFast.packedGroup 6 0x1c5c16e83fd237d1e6e14082530eed1bce68786710cfa0fbc8bb91e31a2e17643348dbb1b8a34d46da8d051b5e094c028833b06f6571c6b6878126b11306338867d07de45dc68791e31a2e0a0c8fe827f1b76371469a84c11b6a35b42bd80a50f35080e10186f28c2b343c159d2130cd1065e31a82fb0106065c48081971c2e0bec4ba80b30566020c0a783c7046e156c30a87d911f24b140fc8a271b1634b419c87132c5609cc13b814d24262b748bb8599296a06fc495842b06f2168416c8c7d14d63a644fd9327102e3c72495c6790fb24b1447c82fb032e25d40fc8e17016609cc30a8d8b144e2b74041962b04ee45dc2cc8713125622cc2d347d98c2a19e40cb8e1705f625d405980830c6a1f64513962b15ba4bd41738e268dab362c76746158c2a3b3c0cb8e1705f625d40598083144e58ac0a682310c32065c70b82fb12ea02cc04188f9258a289cb1589cf0299065e69686d51706020c27b82fb144e50c40cb46d5835e0acc04184f705f618d401087130aa258ac767921314521b544c8869c94d73a8440b8f24945319cc70e810d145126462d08565885634b2159c1ad0aca385c17d89750166289c56e8635132224ac99b8287068a385c962827b056603ec9d7499185f625d470b80b31a5a46cc771456585f6174c0d68e1712ea02cc2b28d8b0ae51ad6318866f0b8e04d45f5867724a2064c35a412d825a030c6599286825b13dc04182fb1c2e05ec0c9812c913f18bc44f46b58e821ad21e6c7a3079925360508ca291db0284b0b47d18c6a15cc33d86268183188431180c08ddb18b447646eb88a24bea36bd5bd0dae56eca6789da8daf270cadd8a3a865700740308a29003a018419582770cd10cae37686eb003a0184338861b0c261b5c9a787d106551b5e00e80610cd10cae8bb877f0b322644392837d0dae0cac3ac46ed803a018437646eb803a018437586ed84e619a2375ca290cfe19e433980210e2e29ac141827d0dce1c6c8d9894d0dd609dc19982dd02022b5415786ec94d7186c309877716ca265a533c64d175e012252fc62b14bd12ee34b84ba94c71904a8f4a618c6a2aaa52fc677291e494a52ec4ab0245295e2cd953094a31e7439c843b2b89293e104929f29f114060f1941b0a0243ba515c62d0c622a2a10bc6250c2e085a513c1f903ee0092510c9eb00b102ee0e680ba939b273485149f980a201a4201922e92a31a0c8a4482b9056254453c81e313f1285650f94891545284e873917d1e51283e238916893370ddc4cd47b58a8644a43da87d5275126d634d86351369281e318936094074634af8927890eb141c272887488eb11d4238915e8f2727943c98c80940312ac40349e587f60f2440f49dfa40a47ac2048e1126f5274e12d8288939f09d43e449cd91aa068a4dbc6830cb615d24dac5d1225526be1d0845c93434164204906093132ea44a2496d91ea1aa228dc19f0a35256e11981d88e6f1cdc4ad496585f6175404184f71a65256e535857292b3510401281f92b9525562e981f9010251222a9c5d30aa607dc2b94947a4ca0fc24a1d5d106e2581229dc94f0a75126624c8cce927f1adc02449339b862a32489d2190bce17ec2f98f34920b16841ed490189ee174469946d589ee1b52477c92f11de2b1a47ac5c90b7a251a477c0cb187923b63178631154522de14485a9205114eeb1e853a8fb309c445b444f8c5a113a2b2c2f9035a01fa227c44f0bf617f43ec856491c3308c1ac8c4686a30d449c148c38d0a3b52448c30f167920ae2ad893e9007580c47046d181e60dcc368931928391f1611995da88c317142f6435b810220aa167c1ed037d04f609e917483db09748ca825d035a07b2108c72b21e107b612e880303da156c70b8287258a22dc0e58d2083db0d6c3e2855b2a8619340f682111016118490042118ab61f4c99f84c70422122c4d941ed8a86156c98d81ed059d1f164768ace8d57184c9f6407f81b601fa1adc25d10060d6c14392c504f61f121adc80304ba156c1ad848716f610844b9848d256d0d6e12e86ab0caa202c39c95ff06b627dc52b8ad68d57200c2ad8e3b159e2aa489a86aa9007200c448808a9007022c0ed85c51c7644dc2a18ace8e57008c9f746b5a50e530c8d446b383fa022a355cb4d12e5097612e81be88671cac71c4145828a062212ec25d100616fc3358c2f0d6613cc2df86aa84bb200c35a84330b7e19ac92a825c8867200c33585bf08661ad64778803118623242a1863d0b7e156c35a913691871acc5c488c291df200c71d8b9c84bb16fc335864d04ba54fa401c6b3100613cc5678b35265605149a84803959e17144014433a4a610cca9f48edac0e291244bc89728ae2882461cb1911822d3457f47918ed61e4245fc80b115718b464646b38ab61acc0d9889183b64ca2359c1b303b61acc06e41b3896a01240d98c189107082456044b5910622442e384b4912301240d98ac69107171c02481b3125e30f44418ac685fb001417e4877a7b61cea2bec5df0af91bfe31587610ec6303c3e746ab8cd654fc4a186aa836706cc2e28877153d10ee06582a90aba511a0d9c08b036610ec2e584b58d56030c6b494ff115510ee2e5862b11622a0425a8355152210ec929953f0bee18ec2438acb1bfe28cc55a84f9227e2b3a21dc66d0be62ad432884e7087637fc6b4880b1026)))) (q (q (ReplayFast.packedGroup 6 0xb2e0a780010a1645ac386826927aa3f340b08ff2828f0cec1be8369081602be8328277209100060578379028e415c2098001029e148c1e383e51e1600d430a8e7b072603e482c8f9b0e6601d436486c52422277c13482cb20c11cce057814706f200040a78523078e104c1f28f0b20ae00d430a8e7b07264164089905f01f23e6c04a809d25fa3fcc3be816122d61cca30ad5a50136337a291c429028d0006209814700020f949ed4001800239ec057814704730e7c83140019e1600040598fcd015e0de4ad286b9240a02c43ec4001828e02bc00093a306f23c2c21483c71cba08e4138904881fb03f482f44c988ee4182209d063099203e473d905b028e02bc1bc839120b2104c82d80af028e0e4482c840320ae132407c8e7b005e012c03483790a4605a40b28ff31f9a0284662817f2385148e021800125b6132682d8147015e0de47cd906307360e441cf905f20b239ec26486f32af63c2c3be93db22d60f1c13481d31f9a12fc40c44ff9cf60174ad290991b2a343c78544c9a0ae00bc0578379029e2dd4785816902ca3fcc7e68cb91989104e3798f0a864f47ac90283690026495a0a3d0570992417c82e80af06f2051c830850d07fe13fc7f983271f3603e473d950d24b61b0c0a78799045e207a193c3ff0a1a0c9c05287c30f8e1e5c387841f08264f5227fd05d028e41841ff84c920be143407b8f9b0a46063c7e695a1097e13fc08587c11cf61af4a864523a0ba03dc7cd826922d61afca8683f3821639ea0a3c1471fe6042c05784c9028e3fcc1f98f9b20ba39eca8686b9240a1dac30a8732828f132405781471f360fce07c83f2828f4174264905f0a26029405783790f2208bc3a48fcd01664e1c29181468e93417405787491cf60af482c87a38732418a3c8c18120ba132482f814f195e1c243638cbf1e1605944cf8fcc8e93038c26481930ca7014c09344c9895202ba209c14f045d0af615e95d6845f0f1c1ea93db1e1502be11784ab015d0d860a781651f9a01940bf8113014a39ec025950d0d721afc38681a508261e0a087c9a1199102be82b822f022639ec017810f1fe6028407e8f9b090e030c26480590d721aec902876f2566200400980af1006156c9938361078e115421187a320ba204c3298a38899308bc82b87910e9108be11784c9100716a483144c9800208bc82f8a8501860004117905f1ae6200c44085c90991220611b85bb045e220482b905f1cf60e2ca1b85c71cba3c2c12c904890074644265828b1af62bd2117c22f0c9a417c82b91e90d3210ac82e8387110239eca8686b90d7e47ac90287ad2bae125482c851308ee3fcc7cd8269036a05847e6422f8c9a190c1178777910239ea117d06120be08bc286874988564172117d05f20c2415c017838b0e923fcc24a80f70f4e3e6c1e89205045d1d262878e4519890cde4cb85e320c900063a48e7b0eee417424f905f00023e6c19b844b20ae37fca8686b9240a24ac2898802925756a4a8647498e922202480c0f91cf5000607c8e7b093e417c3bb905d071a000482c844b08ee4184286849101ee1e9c7f987bd064d200e7f9822f84d256847e64001893e417c3bb905d07020ff41178f9b23b63fcc0858e7b014600048ef818d1f9a41540b08e07061a06d2117c49f20be1ddc82e822f0a261e6e07b8ff2845f127c82f877720ba0e04225849101f21eb41178e7a8e9310e4a588777093e418c3a4905919a20de482e844b27b63c2c3cd90568fb309a47cd479babae00d41ea88028e9333441bc905d08960e6473d90571bfe546c017950d22f24f6c35d905b07961dbc3a447918712044c73d4789aa1a0f2419e93170d751dfe1c98e7a8eef0854214475bac3a124a3a4c33d06b91cc607c87308e6709a47e647319cf61c6e1c286f38682100c99295a48dcf042c7f946cfabae41621f7c3ef0ed919fe200827720c919a61ea86ce8c2b568425f84d71902416a291d05b097e0fec3c88c808983130420f443388661b22260c795086748acaeb43efa3d6575a19bc38720ad0cce0ab8cdb26fd0cbe82e905906f6415a180c27d20890b2e99b8fcc858f11ac83042b388da3e6a11ec2f5052a0504468917505fe089411e4285a8364984398426d82f60894a194253860204b2127c56103b62e0a11ac27d0b2108ae0fe82892051080e3208660823f186c2e9856d0cfa174c08f8203048a093c15983f88407187c30d86130c3a1f4208fc61b2a5619fc0cb85d3023e387c136411f8cfe19f4338861b0c26065c2e9811f04d633fc1fc827722ee484c3bb873304e656ac38d82750e2e1664373857b05ba48ca08fc671032e0f1c11b811f0406488c909914b00da1c94ad5871b0e921d6c141827f067a38fc8fe87170f1216cc2194203823e065c687867f04061e6c334811725ae0cbc11a4203823e065c687820304a619a2101c5d90ce219f42e983ef22ee065c687861b0cfe187c30986730c3a166411582030cd2045c93280ff0a4626bc16585a116820c44b16833719e2122c6f442038bb2065c6878284823f065c687867f0c3e184c2e9861509820ccc08f820324ca094c163950b0b4208d40df962c823f19fc0cb8d0f0ba608dc30a84c1066619c433e83ef22ee0ea4379879b2452047c11ac61f0c2619cc93282c72a1616840df85e315fa08d208fd5ab0e361b9c3ab811f0efe) (q (ReplayFast.packedGroup 6 0x417a009d05d20ae00047aa801320be08bc0e99058845f10cc65f4013997e1b24370809f08a23274009866883a711ac83080e10dd21b1c65f905681c300047aa846f01c1066e03180011eaa02a40c78e2482ff504c9c991c4822700047aa83e502c23c2c36486c700c60274908811308de05ca089c0011eaa044c2368173a6fe3e6a089d05900a241844d08185254d043e0878e7b073a109a087c11320b200047aa8053014205cc35c86bf23d61c340bf814f02ae3c2cab684d720ae4b04087417f8852142c28f81a5030a41820b9c0a100023d54015805906f2109a089d059032600047aa81131cf600ac05081730e161af4960805882e7064c82c81131cf602840008f5500563f340bf8151034a142c212837900b21af40a341139f9a00041ce956f084a418429481131e1600f40b9808682cb00047aa81510156417c64e905682c300047aa83c707ca3614785414780023d5437b86d3209209c413a960e82734ad482b412781524d7a089c0011eaa018c20480510a16062c0aa80fd20be14bc7f9809d194503f60008f55015603de82b957f0fde3272070d5811f3500fea8692d113c9000600080fd20ae00fc7cd80b101c24174117963d01f239ec0b0819a81c30004070963d007e3e6c05890570226417c07c8e7b0716074a070c03f1f36415c089905f0002142c35f87ad01c2049c07c8e7b0716125483190570226417c07e803f1f3600040b290592c7a03e473d838b08ee0ddc0588581274606cc27780f70a6e2efc4b9412782ca416408980fd00020d1c705834881c3059482c80b38722418a01fc16520b2415c07e8d711aea00fc01080b5016e02cc7e680e1024e39ec017813920ba051c65c84fe828f0e448b44139824e39ec01f80b31f9a415c65c950c824f059482c803f0f46059482c8021028d038605b80b50042059482c8d711aea0de409c403fa0ae044c82f803f06f20e2c3bb403f81c603f4000812704d239ec01f963d01c109a60898652824f049c7e6811320be000428582690de245ac3d786bf0922112c1f981d381fa56940cdce371e15049e02681d320c2063c09380fd104e044cad08dff021639ec16d84bf01c200042858043008e3c2c80c80632b4a026c35c84c50e461034711830120c9049e0e9811301c6059482c80010a6a049c01f819a83a7038c026816520b2415c08980fd270e513c82d84bf00d2074c7f98127030200fc030839320ba0fec052953283a7415c000850b0a4a042c82e87931cf505a60178cc482cb0004b1e80fd02ca3c2c0b483d71f3505a608980e302d203f40b28f0b238217541b39057000235c46ba84830a0e001440c851d1f9a0af482e416582260d9c07e80010a16059482e81d31f36120c2838525289e3fcc16e8fcc83a705a4000816520ba1084089905f20ae0df407c82cb1cf6416c04d84031a1215dc19b41698226417c07e93db1e1605a482d81d30e623e6a0e9c16920b6100c07e93db1e16415c1e7811320be0df466481d30efa12fc8b58269289e3f320b4c0fd27b63c2c0b2905d06ce000428582cb1f3605a44d085251fe60b74af78fcc85bb267c68642cb8226417c82b837d01fa03e473d95a50d7247acabf90612aea0b2a0b4c0fd0226417c82b837d0002142c664877d22d61eb413484951f9a06cc05993a282cb044c82f905706fa03f4000850b07fa08bc04f91d5083d0586089905f071a5694361879901360004285841f0cfe41220a3c0b7016a35c46ba8139a2d2418a089c4a5000103f6000850b029e03f4785816902ca3fcc7e6817f20ae058482e80a5034a1c2c35e950d1cf604e4089905e8273000407e8f0b0272415c0b0905d02d23fcc0b28fcd02fe142c0a780a5034a1c2c387879924560e1c0a386cf05ba45e420f83c920b5051e82b816120ba03f478581691fe605947e6817f0002142c0a780a5034a1c2c35e950d1cf61c248f784bf2b66051a16ec3fb2886416a09cd05702c2417407e8f0b02d23fcc0b28fcd02fe0004285814f014a069438787990e1247bc1e3836120be3aec1c38b67083e41642009065050609f482a904505ba04e425f917686c3415c0b0905d01fa3c2c0b483611fe5058682b80fd1e1605a47f981651f9a05fc0b78001029e142c6b88d7502c239ec01780a1034a1c2c35e805906f20e2c82f842707da14b20b0c0fd1e1605947e6816f029e00040b0839301f23e6c21380ad0a1635c46ba83e507da416c28e9061098610145b94161822603f4785816f000235c46ba816107da147457341618472109a07ec0fd20ad051e07c8f9a81fb03f404d809d0dce39ea07ec001028e417c07e8f9b022600d40a7850b1cf6339482e852f1fe64f5438587090d7a1b1cad280752582418c1e3928e81fb03f40a3c1471f36058448082cb9f9a0004285838b2b4a1afc3868d0d0f3505860a38f9b029e05847f982cb20b20df41ea83c7079e416c07c8e7b24b6418426b83c087ab00d430a8900859705847f981471f3600d40a780010a160b2c1e380750d961c340d2818509910b2e0b08ff3006a053c000850b059601d436286cb0ed61c340d28097030a060c830905525e609ec141905b257e4e12165c3d5079e4174209905a828f00d40a782cb0efa1b2c0a38cbf00ea416482e83c7079e416c8bc84bf08263f340c38c948827053c979816120c23fcc92d877f084d) (ReplayFast.packedGroup 6 0x2060188ff3030a003c78580011eaa055c009809d00160e3c23780e11f361ba419986c70a160584212400f80623fcc0079061030a023c1f2905d00623fcc00790610a22026405283e907ce415c0058d711aea03dc0a781a90626020435c950d1cf648d4252800509561a9a007c00f20b211ac00540f780623fcc0529061013214440d2400f81ee023c1f2905d20ae0dec1fe80311fe60294005846d1f36060400740f7811e0f9482e905706f60ff40188ff3014a0f1c83085110981023e047905d00623fcc82b800b00023d5407b846b08da41647cd83fd06f6332407ed16d26fd03de0188ff3011e4174052905720c206142888099034a053c6818e7b2a1a020435c409981021c1a047c0311fe6002c087838f2c1100c600580311e16023c1f2852f0851023e047905c812312fc1e2408fa0ae002c04086b92a1a046473d4081a0ae002c8f592052bae074c82c4031801604640358063001600047aa8e7b013600c41a2846b08de41847cd80a9031e3894206906516ba418a018ce7b20ae002c0008f5520b24b0451086b923d64814664809713424df4159400ba0ae03dc0a7808f068a03f40058fcd010241840c580011eaa02ac0188f0b20be327436e92050132560409b8f9b097e0ef41f2905d23a6024207bc0311e1603f401e808120c2002c7e6905f00023d5404383e520ba415c1c3850d08a212440008f5501561ea43d391d1240a3274ac08151028d023e0188f0b01fa00f482f80011eaa416407b8087078e0f9482e808f20ad03de040906120be41640008f5500163f34055814f01ed03f6040906100163f340188f0b20be0ea473d812720ba41241f2822f16aa41641c28139029e03f209cc0011eaa06cc82b84510eb655fa040c0011eaa00c4785905f02720f1c1f2905d20ae020473d950d0d761dbcab9905908ee0492040c13900623c2c82b83e520ba0f1c82f80011eaa02040479058828f3e6c048c0ff1fe5020609c80311e16024404080ed20c502460008f5520be00c4785813920ae114401c83e520ba0e1c99a83c700163f340558147010a053c64e86e50eea0d942ad81fd000200c47858139266a415c7aa800b1f9a02ac1e383e520ba051c042814f01223fcc82f8c9d0d5a1afca868e7b00720e1c22886e50eea0d7419f83650dba026427c83a91ade40642ae88e3026e03fc0c38f9a828f00047aa905f08a200e41c3803d008a39ec80c950d0d761dbc8e8836515ee493a09cd3cb20ae00047aa800b1f9a02ac0188f0b20be021c0a78c9d0dba02640488ff3078212fc09b8093030e0c847cd809f81fe39ea048c0011eaa417c0058fcd015632743708146811f0fbcab9400b80164184047814f05b9023e04f905d20be002c830905700023d540478f9b0152327436e91eb2afa50fc82c408f80623c2c00590612aea058c7f99057013e417482f808f078e3ae41c380011eaa114401c8339068a0d7482c87710f2a2d9a047c0311e16417c04f905d00164184aba81631fe6144c26b9057070e00047aa8451077a4bcc19c958320b1002e04f905d00623c2c82f808f0122058c7f99057014a14340c281a50e161b8438380011eaa3274004800b0b19024604780311e160ea404f905d024e00f482f850d09f200047aa8d0320ae4cd422889070a6a03fc7cd830120c603b482c408f80623c2c1d4809f20ba049c01e905f0a1a0ffc0008f55029e340c1e39057007211441c3808f083e1e5491592110ee21eacabf958106ba0d9424b90591f360ce412e8d0108f2288c4fe408f813e417482f80311e16053c1d481271a06415c1c380011eaa00e41e392350a1a0ffc0958091011e02947f9904901fe09246878f9b208a40640dd8bdf086a056a093ce7b0146064204fc0311e160f9404f814f0dbd027e0188f0b07ca1b7c0188f0b013e41841f2905f02c63fcc1df850f00023d5419c834520ae4164228837d2b05027e26b91ca8063417c0008f5500d600c404f8ff3013a055c165801320c2049c7e6905708a204e47cd952d0a164cda09cc4d72aea05fc8e282f51a2210a2093c09f1fe6051c3708164813f0ea404f82bd20c239ec82f8001024e3f3409c8013029e55d409241398a4a4cda093c09b00023d540aa8138813f049c04f839304d245da04fc12700023d5482e801302aa3f3407f8f9b013e50fc830409f813e0ffc0cd4127a0ae416482f823901fe3e6c0008f550602049c19bd15320c108e611c8126863703fc7cd4301ab0245b4abf4127a0b2417c0008f5520ba004c0a781551f9a03fc7cd8301266e41842868126860300047aa850b024e418416ec4d7076e4e1a093c3fd031e049a165c3a9057a00047aa803120be02740c281570a1e331c00981a5078e1c2c82b922b2afe41641c9842684d300047aa905f084e415c22883c7068a45bc1d4826920c20f44215850b057a03fc6a38ff2857b39ec04d819084d312fc0008f5508ee135c7cd8fcd030e43ca117c0b32c11064682f905b00023d5473d802b032241741c6850d00b21afc3d68e2920ad064682f8e7b045e10a40008f55005635c46ba83c707ca0f841f18f0b20ae0e2c02c86150d72053c0ab81550eaa48147f98fcd2b0206d47cd83130636340482a82db03220c1a117ce7b0a16417c0008f550056415c1c5845119b1074e23580e120c1004e82e905700260dec1c3905903a6))) (q (ReplayFast.packedGroup 6 0x10a43db933707ed002e1a186830ae9002613b8c868003415c009905f00120de40008f55006239ec015800f0016416c228878901664172009c009001e0e548314009806239ec0048ff320ae004c1c58389007e417a009c03d20c2415c0188e7b001e00247f9801301c245ac35f950d007f4c1482e4013a0ae00c400780091fe6002c82d80011eaa417c6e68451024a11e401f83c7079e3c2c00983c9084a4172009c3c7097606bc0098be4807f00047aa905720be1144018812501e2002c82d803d20c2101419e8e7b005600247f9835d0eda1dd43b586c3076638fcad284bf1f9a4e3c785403d8062003c000847708d60492018c00f0f4600047aa90570016416c018905d079200f482f8451070e00fc4a38bd8807f00f40008dcc807b002408c8ff2806300247f9811900123fcc18d905f20ae003c1c983b12032023c0008f5501520134005905b067a00e40048ff300d200f435186e9006100f6005905b067a0f3c0008f5508a200e401f8363015200247f981e101a600f436e403f80023d540048ff30eda00f69028031ab020cda007c0091fe6003c07f80091fe6003c82c8e7b00620e14081905e806300047aa802b007a00c40a7800b20b641641a0805100123fcc0348d711aea1bccabd94d51e161e048e881630d863f3402e80ab0d46033c82481dd02d640640228c8e807b0cbc0048ff320ba003c01e80a3013d00f6005905b20b255ec3c086c300123fcc00780011eaa4a5c04f403180123fcc007800b20b641641a080011eaa03fc73d81030056417c38d83851e1655eca6a877d0ede415c3d6957308a20f1c2498013a8aa12d2007c0131f364164007906100123fcc0008f550232417c1809056801f4164005905b0682100c7cd800f007a0dbc93e90590016416c1a084031f36003c01e836f00621ba46ac83b50a8a4cbc37783352af60de400980011eaa02a402880691ade35cc83292bf0af216ac1d89019006e1a8c0de803f075e3f3201fc0510016416c03480011eaa02a41a080370d4600247f98d59265e12fc13d9055031a00fc03d81b519ae148482e838120bd01ee0008f55006e474436380091fe6053c0b180cf1e16077c03d403f86260c1c16d928c8063002c82d90591f36003c01e957b06f20d04201801300023d54054805100d257f482a83b1203200dc01883b50f0e1a940dd827b208900c6141800b006100f60008f550016416c1a084030ef21df46ac916b076a57f482a8283006309ec95f40139f364164005905b00023d5473d802b2582004cabd400f80023d547cd800b20b6416420183c720ae0f3c785800f1cf64b0401c8cc900271df43c0916b0d8622b49be400f80023d54054800b20b6100c0048ff3007a340c9c88119029e3f3482f818706fa327419386dc8013415c018800f00263c2c004905d0a22002c82d803f17e900c6004800f20ba1444052800b20b610140008f5506f200c482c905700720cf41e4803f083e39ec3ca83970ee255c482f403186f2415c005905b06820024007905d0a22029420283c9083e1e5491588cc801f00240c2800b20b600047aa9057007200c40078379073a0e3c73d90590142016435e89f8801f00c482b80090016416c0008f55001e3c2c1e78d850d921b1c90880d101c24162007c03100120614005905b00023d540579059010227e407b9211001e4b02057c0310016416c0048405030a01a423780e11f3645ac02680af108903de00481850016416c0408d2f13f10346005905b001210140c2806900a2020495340af81422fd2018c00b20b6415c0048405030a01a40008f5520be114404c8e7b015e3f3406884bf01ee00c4a0991c5110a03f41be9059228e417c82b800b20b600047aa8009015e3f340348405030a026473d803101a212fca0991c520c60bd40c9939b1a2103f6004905f0a1e2f8c81692a5129e06fc5f240f78016416c0349057001210140c280991cf600047aa8451067a0de41c9957720b1034682b800920be00047aa84510a1e03443d380f706f2124207bd05f0016416c0049057080a0cf45b587bf1ab22d5c1d940d18016416c00487bd16d502be0558151098632749b79578801f041c0b94009a0c2003c005905b0012100c82c84770063000494a4009815e002482b40118096470c6624009806241540c1800f20be002c82d806900023d5422880991cf60044026800900a23e6c82c80fd1e1603dc06883c70792340c82e88850726213a068c00b20b60cf40008f5500720d743b687730ed61ab41d980d1097e053c0a894131f9903f61e7936a8023002c82d8069001e417c01890550306026473d80011eaa004407b8f0b013a0f3c71992a681ef0de493240118016416c034800f20be00c482a8183013239ec00880a5013a4174785939b20c50046005905b00d2060c04c8e7b067a00047aa8451007248bc95386e10ee248ec1ae83c7079e3c2c01e8d032b9e053c11b8c9d209200448bd938d20890266025838b0142470c0b4403184ea4122007d06108d600c400780990026023c50b4099a0c200c4650408fa4ca3c2a007c00f20c1004e0008f5502ae004a040c09d01422fd4785400f88d64164005905b0002003c7aa403188d64164005905b00023d541bc800f88da55ec07e8f9a8017002c0078081058d003e0078f0b00623fcc0008f5502ae004c0058113021d) (q (ReplayFast.packedGroup 6 0x1ae4902805d00ae16249598f9880bb102c74f8d091f4d015e66286b9240a4acc7d440518aee07f480f8e87005a0284662805b0d7200048f585850b12426ca269092807f064c24381fd055618f416c8651203e04a47438811102a20ac061804b005a028466286b10ed2062435e831513aa20ec0c185c91f1658048914017802216a41bc85a30aee07f4144839f073200fc16c82ab002d00fe80f9091212a424c01d835f19220cec78b8779194e573a00bc0110b520e7c0c98039090e07f41448111020a005c7c88f3b1f4e21e422884c708c6285200bc289002216a41cc8105104604441cf85a30aee07f400b80e50de21e040288057007e20aa02bd021204a3244811403f81ca48440c080110b4600e40189439007e20c45d68989113a37d2028cdb31b8632446dc40179ebe3d847b1874d1921004601c8031287207f414490292132374441582d90022005c4e280511f5e015c088803e80af07f484c80511f5e40a40f28e9301420aac02b803700b1015e0fe9029091e1234263963d142901461618105159100fe0c984872872038c09080530aee00fc026c5c9147900fe33b91451bea2ecc3908401014a003411040378d72481495940178512426416c82ab03fa40a4415831920021d940868101022e1ac47b38faf1d2600dc05480e922d61afc00b894500ae028c89140178512426480081011f5e0b64a1c8031007207f4814882b002215dc15581171d260c640868f67015203a437791c9041e414c15f90a3031a484402687650d6228f40f188e7224620ec0519600802307f4814801106321d8c40686510c7628dca3c8ac080230aac6e88011002e26fc5d688f6802f07f48148017146e078c5604017a1323a4c0888f67020a3ebc072916b015201340fe9029006e374431d946f1022202494e8221040e115c4ea88371a260a8400b8f1b0a8e4994ae78607017a10c450a4011832642640fe9029090e014c025802d014200fc0908faf01860604028820504f241f4033805d00de275456085c90c763e2c7c385df071a0042037c1bb03c628dc31d946f1176469440892670c061f8c2be405d937e2eb4412863b0bbe3e2a028c0531592414c4df813b0c761aba01fc2ab0586082c8294039806207f41448655102a1da401c882b063200fc2d190991ba242fc16c8115021204741558f671f5e3a4c07286e922d648ec35f953f054e16f42e48ac913aa09e40ee822d20f900fe144803f2132425c25485a8807f00c401c882b05120b6401f85a91ba2550ca9f403f8aee195440a876906322044358803f0cea37446e493a70bd20e5408e8401014a36cc6dc8d09193500fe9c482ff095254fc32c8bad0b8e17240f289d503ba00fc50f80bd08ca1d1c07d8216807f4b8c06390a7106e20d41bc822706760dcc8554039806207f4144901f116e354c814902706f2046c08e839507363fc473a902120464094052953f07a654f2018c1fd0dae22dc5cc9439006200fc1448d5300a200e4afc89608073142c1bc8d532bf229fc41e883f007101464ed9615129100fe0fe86d7051222dc018850b06f22e64a1c8a3b138621944318bcb0073354c33b9145175237d43b487210e6a100420783190446090c8dd8183129a01bc0084031851207f436b88b706f2354c5cc94390cee1c4401c803f0ed21c8439a87410d6228ec56289c318ca0c6411182430552544c0cf8030807f0a240fe86d71aa62e64a1c86770e224594afc80390ed21c8439a86b112c2276c55e83190446090c891819f19c900f62de85c9146100e64c98a7f11be2f2a018c02b0c29009e0028c328027272c83b91071e72444c10483cf1611003e4d9889b1631002e00584a706861a0c007933b0ad9003e2538807020a002c25383a48017129c40383430d0a19e434186430d3219341bc83710016003c1e88d830882136c08080fb020a15d405c8635144e457c14481fb004e01141df83c71ece235478d90011b0a185436487ab1d96124c24a84510a1e3aca007c00b06861a0c25380310026003c1a1868306e211cc8e283db0072188c05d856e80730d0c253864305fe19e440386350c4e03c434386850d3204046c58ca9136e03ec513804505122732018d1590ad9004e25383430d06002c1b88687100e54c44db856d0c464564afd80f1144e0712007c00b06e20d0c253800f0d061a6440389b70ada45640788a270512428a007c3430d320f6c188400baa62142431a84710c860dcc1a18679094e201c16a91ad001611d40ed847709f20dc4a9884b30d0a1a641bc84bf001e044408b83932a0a5404acf80c1028608dc99b813f0622460468180130bc6438c509803d006208347948f271e5600e43754031806a402c0ab8030807b05644518a0b119d00c67ab8f3d1eda3d247b8804f0302039a009d3f3170e26340d18013006200f45378a9f0ad216f4610403d8c5e1144065815715b24aaa018c20d08a23cda009c1a31ef23ccc0ab9010801f0d0c34284710c6a190c1b98679094e201c16a91ad001611d423b83710d0e1a0c25986992a620e9c25f863506f229c4311800f03f6112411b80a701ae335c0908d4906522014aca8d2b078e563c0098271006200f472e8e731cd2157c75a403d9de63c5479682ad1df900c67888e5d1cd6398c2af8e7c80273c6c85190011cba068c0a98e68801f011c022812119ae) (ReplayFast.packedGroup 6 0x1a48ca8210833b080c0ce82fb09ee08844bb817b00ca018c0868ef88443067411082e504ea4b12110c7c50232067456e819709ee33acac588f9078608020cec19d0233080c032806300ce04640a082311ded06960d28842823304640cb806900ce21a49ec886e8233046442e42119096216442b8d3d0f761d4c105d3bf1085080e0418203033b0194034819d10b9080e10184eb10ba082c04182110832214a108c2fb0c6601940338fd304aa2e3c7eb865b1fd5082eac792028407080c42e814101060462101c85d01060194034819d80c6214c8ca885910ae36346b08d3c8233214c437806900c636343c587e524a2171c03280670b724f84425406d82320bec101806900c619c468b806d0416334a036c6710106067413d83c100d9067668b806900ce067208cc06900ce046468b9277033b06746cc41199086080c17a883900c6019c42593bf0e9e05d408c420f80c6019c08c85c9225d082e1db91b28407353c62141efa3c6345a0f2c4a3243d077e8e68870838f129c90f41a59b5a4efa06ec55b01ba08dc04240dd8b9a03720bfc17f157d021e4818ba5033e3042026c3750b4d004e24d8cd1000a10e48ca954127823594aa8868f0782004c026887b0aa621dca2a91a2809b1a3c0028371034a1cac13783eb1111004e0ef837306e210e4aa08cd1232a021c24d8d652aa20f0406c81a904e6013490f8277002606cc51394ff2a920cc2009c1a918fa21ec2a9962d0b46004a026c4392a8233448ca808727821a3c0d4800504e607940ef83731aca55441e080d9038e18dc0df804d0c86002c1088876809b0b6463e83cb134e013458441e5ac7a2d0a0efccd103be0786b1e842883bf10e4aa08cd1232a021c24d8d652aa20f049e0868503520e8c085811113e609d446181bf0796308a0e9c0252a6e579a0e3c67d278106e60dc81c7258e074c079849f14d1074e0e984390c96359424d84ad2aa203ec14d41d3837234a20e3c49f236d06e60dc81bda9a61a14ac441b9837a188c0dc85d30ada327cae885a706ea288a0dec297128635920dcd1950532187c3258005087218dc24f8215088e1174108868f10ed06a6b1e8005035206e434793708373574c45c41a98d0a4dc206fc0df088d06962a8834e8347087481a41138c960dcc08941a180820e8a0cdcb3f183e065ca78419199ce33a434a418f8ad61692030c28d0c7e1d0c3ee8b69057215fc21680e32361006638b801900c106362cb8aae831724d40658c40830f0cac9b14051977224a4279843d087e174406f8dff00a105fe9438b8482e74d1c74d416d8cee2e9c3a0961a82d70d64b05416995ae2e120b2c8df1339058699f8ace82af19046e540178b7a005a0a8c0cb03d60aa42b183cd0e7d051e0f18a0a8287172401b413b91e2237a097c12f009104e60ed80c3199a0122094c6830e75049e16f927882470b5452e40b5816a4e8a090c6470909047e221816c823b17041ec41198b9208fa089c59d1279043e16b894e8213166c0e341078ce20caca2d41038b8e297a07ec5c114bd03de1d487f081e319e408f40eb8b922832074c6312c72078c9fb40e78a8a235a021c79d0f66010a072c5c1246d03862da92190792133206bc631123d034e0f8828481a3172449940cf8e262562063d47d0bf6237a060c4a9024502f67b4865f1f0102eea7685e8817353a4024400b8b42002a059c4ed29a502be2cd8202815319dc6fa8769081e0c640c9959a813f13bcb1d40958412179c48987f90bde1f82049c0cb113d023e2e786a8810b0fd44e293451479020634a861105d101ee20c8b0a80df18d454d405d85e208c418682ec80b717443388635032e071455089d9037d015e168853a80a30214a97404d84120002021c42f121500fe27b82fb010609b447c40399666176c59a40378c62391a018c2290b8619ac3158bb3103619dc89892530dfe37d42ee92510fca1cd42fa85f9063216e411f82e1006610da015c5c503d658542ff931c802f176c3fa401583d617148ec89808023005400880310b8a037200ac3f5002300c4a1c81fd051200e400885a30b5215dc00a801705b20aac01b8ff1021a040408b8f4f1f2239d4054802b06f223cc8b586bf00b2024c04a91bb0d420e448114037a87200c400a882b06321d8c40686510be60134a7a401783fa0a2480f8ff910560c643b087630e72203432885f9006e030c00b40379b5607f480f84871eba00dc263848b142a02f4327403783fa06bc02e4017854a2b1a00ac0110b520de42d18577007200c40fe8289002e00fc02882d9008639d402b8cc50d721aec8f8876f006e3e4416180fb202e3d3c109801510fe408201bc379006e331202bc02f2041010e415804303ca25140f7895c80870de402881930aee121c021812105860b0402b80a1198a016c35d86bf1ea6412c3b7870d030601bc8288391209a21f4827406f890e07f40374057890e07f47298e791d1206e40c182130e2a1c643b7870d00ae3a3c037ccaf029e01760d9933511dd015e1bc83911d1621f4746404380ae029404e80a103423a3c72484c700861084044405786f2014407d857700ae017472c8e950b0a3a7c73c86ef03724724109405d8aee331402d86b9240a01742c28e9f1f61017674f8f9880af0de402880fb0aee015c72c818101d60dcc746405781f60de42bb8cc500b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18e45208c6b01ba123c6398bf9025e46dc6b2915f1285015e2478c368063194431d85f90be617d432a8031163a3104371848d17f2019402b8c7280cb1714134405792fa194431c863500ae02e4024861b0c465014b2740578ca218ec2f981db14be16f463d40318062001432a84870ca218e402b821901e63bb407a80650ba6048431a854f03f24a649b1813301e209ec5398427035e14c2090c0f30c1e1874310844508e207e42a9812080cb195410c80650ca217cc0ec86c1047d0766246829281eb194431c8655090e08640798eed00ae00c432680f52baa51d40ec81f90b521922149c16517ed07e60fc952b0091076630786490b52222c51381d904f6085a10cc2930caa015c243864d06e603cca3a88d904322bacaf94293806209b62e992b0847f30f44d995e31551015e32a84870ca217cc3268d230226015c2458c3d044326cc052c8df1551015e63389bd11be2afa018c655090e194431d864d047e53bc28580570ca218ec2fc85f30c561c44358803104422f444358c41148235045d489ad2246357c0c18401014a08ba110c0570472076c32680110a9e02e2018d4ef0c5619442f987110d621bfc02b82ab13ba2a044208acf1a822ea418c91230062060c20080a506120cd4110426991f6133211fcd23163a480408980dd0b6e095202bc0570caa194431d864d1a461b4458e408f847e023a12ecbf701ba283212acc6701ba28d2128d4af125908fe8c2880d25b108ee0ed823994be17cc2ff924c813318d448a406380c60262117c063194508b603182b48453018c8f3422780c61e0a110c0630db1084e03186a4841f229c5c2420b8b8e18c420c9218840b237c0f5955a83eb4eac55b41c3851a32dca6381c283df139428381f4838f168c0e385a482d707ac0b541c39da2447a07ec0fd18be070c5f681ef0409080e55a820318b2082c62a802b1371082e07e8c5f038624145f6420580163152101c1c317da03f462f859f07b503f655a80fd145a080cb038c548407080c48e81c317da082c1028c2d10be082c1dd8b2103862fb49fa82a9090e1d0440a86510c76044c62c42038406082e07e8ab31459080e07e8a2d04063b84328880b0e7220342e4862b054617fc354420381fa28b42e481c317da3144101951b1859080e245857081fb070c5f681ef18aa18d41018c2d01fa065c48e855328ae032ca2c848703123144590835b2c9e03cc8bb888a840b032ca2c82a91dce471a07ec1ef18aa01240ed8c0d29fe03f462e42038386004c5f641c3840626e41058c5f0caa202c3e981c318aa2ad40f5933f18b9070e1058c5f040619544058739038608140ed9467156908160e189b90416317c101865510161ce40248ab529f2084a0e1c20b18be080c55a82050092070c48e94570d6e30b20e1c20b18be081402481c318b2080c32a88110d62065c5169241155d08161058c5f040619544058739156a076c56b8b7d038631645909567177626e41058c5f04061954408929d043e0814590880b0e722b5c5be82950c7650b20e1cb210aee26e41058c5f0406195440587390386083c55a8049127e30b4a2b891d032e28b4ab3822083872eec55a89b90416317c1018655102a1da4408929d10161ce418c83150306070c0ed81e30092084e49f8a2d185a065ca2b891c8387087c56b81c306120cb4109420f83b6082c62f82030caa202c39c8ab515ae559c5be420b8956082c1138697015e083a113cab50416314420d89b904060de42158e31222a237c2cd8c54844343bc5be421185ea310a105c9b918b2082c628934104222c82105c41b0a1631644dc820306f212ac10590b50a1236fc59082732335082e28583790855080e1018c5f091a123c1058c2c8407080c107c1ef18a9080e4dc848704062c841078c2d0912314434b80af18b2084600b8c5c841f121c90f8bbb232a0a4c48e8c0d0b8e105cb0f820bac7a3142101c4872682191416a8c510cca12243429371185907be55a89b911be17ec2ff8eee83bf0d141a68598834b09449cc415ba9d2168a08ccc6113760824591406d8106519201fc0c3007d01a6317867680cf2a74457807113b501965218a9080c7018c437806900ce4f62031c86f00da0194034806302321fa43f6880d0f1e1ee4328865510d217dc31d848710da056c429912910b23634487885c82b7121c036950b199e21442468856823319ac036862b00d2019c2de85b90bea4a8a059c80b0c564772036c0b300da20e2059c8330166078c42140b3908618c40318067047617fc107406d823201b4032806900c6216441780b310ae34f43dd8705042102ce438815b016621720adc06d105e077c08c806500d2018c42c884d1086350c0cf870102b6461421788570352145c42441199086082c43881df109a046434b885d1a86067c3818767063104660d2884b05e6077c426820b10e218cc032811910ba350c0cf82031a9e1c0442b8d81230a1e7c065847d09d2511c21d885306a621a470288508233069442582f310e201b40f78118841701b441742039a9e574a0d2c06d105e21c4101820b10ba12bc06181a484170194031885704161d4438182119aee210a101c2031a861bf4928820a8407077c426419d8c5a4dd208cc4e51a9e5082036c87100da067408c81c4833b046441c884b00ca019c421926d106504660ce811900ca) (ReplayFast.packedGroup 6 0x3532196c08123590cae04090c0864f020442d43218102354218fc0811a650c6e0408bd2861b02046c04307810245c20eac08103a90c06040914c84c7020413142f78102457a0fdc0810d29037e99f8c7e81b353bc032404d85be0ec410a963d01b219342118037093e29240268eb081b3108c06f82df0086193401b8439088e127c06c8a4908ba19f4513808103f6169c0e6939685cb4aa43e742e1806e12349548c2885bf299c02142cd962a26c461f8b411be507b627480fc83cb0d4401b4043808606fa0a2cb791715010e02181e480db2cc404283ba80870b340f6803700da010c0a281b303b60b7c24783bb16450b7e0d981db03da4cb45984145808607b403682cd05be13cc0a28b3085bf07b4a30404380da0b340f680371662319c247912510161ce416f8083123206b461e8e1712ee010c06180fd250e05045c542df806e319c89288130f9a202c3ce8739091e18f40458c1903b646ac27d942503262e2c0619195262630f441480fc85af020427881b10d360bdc2ea8d4d010625dc5f8855524ea080439d406d81fe1a6c16681ed006e2cc431e865110161ce416b8c19013e299403642d783da2cc431e8c770b7a105c7c340ff8d360bdc16681ed16620a3431e83bb234a076c06188ef01fe06ca166c1ed158d0b2e2e2828784224b3a142c417006d09f61ab803684ab15441e242238b7a048204fc081013d05660ac87ce842307ac46341e785a234a20c8c6b70365042e009803681ff44b49ce40e383ce088a040c0e3050a042c24380810c12183c439827c81c70a14085848701021a2c3408191073e041407f853d01c5064604081051bd9042e12a827d04220202071c0811bb60e846f28399073e378434586090d1a1a0431b86890c1e042c69b8513186e11444bc819081ab0e1c01b4081810218d407180d50c66370464c831f1b9e16a46d8857701020dcc6db83fd1a1109560408dc681c702046b38dce81ab09f414286350c66183c1cd85a301aa038c93840d584aa020406a80fb19f903560408ce3050a0e6c04080d51b8d0a1659d827d8102373a12ac0811b51042e1d0810b1c41070e1ac844e8103070c04042118c6a18cc1d085a881030844143808084230204319821104aa2b4459b8a47051a4fa463f42558c6a07f431986d719062e6431489c3158a28ec7238b2e842318d40f2c1ed1662021405dc3bb158d020613a81c3017618cc16c8dd70d1618d4306868d0c161a0434481bf15fa020413c827d2be5070e308827504e60b3205dc6350c66168c05d86330bc658b472140bb84e202ea0c4c5db18ed051e58d8c708177178c7218c8b1b42051c63d8635163616b431b8b41059e00c440588110fa61ac418e8c1d0386062405d41c38b5a16c4167803110161f4c2b081db0fce28740f98a412c0e275a0c4ca512615051e2ed863518ee322c12a413b89e2051a01bc99d152200dc0e1818911e254c45fc859b11be2fda01bc189006e0b540c4813b03ca166c500413b97ee267409d8a90806f06248e68037173503ae18c8769033900de5488bf3042223f407582cb15fe0a340f28037031223c495c959881d717142e380eb17ee065c5f04211842216f45fe42118c6223c469d41e597f2070e5fe8577152218c44cb964882cb19cc10881c4828f19cc0a34037952200dc5cd868f0d2219ec0b28bf70d064c8c50682d703ca1a3c348867b02ca2fdc3419323141a17445f08bfd0c6223c4142829f28ce2d6c47e9185038626ac11ec14101f9079634786910cf605945fb8683264628342e88be117fa18c42dd88f115fe26740f182df053e0a5447e81e5047a181407e91331bba281c37d8d4083cb1a442dd8e1b05460bfc39e8e0f05d103862a180e0806f00dc2e98bf705c2267409d8ace806f267417081e50b7623c41728afb006e2822172cacf05c30b842e88189243e16ec4788a9117c218c433184a317e50b864ce81e517ee2a4465a8afe85a71f5c6fb41e5933a0b842e98a2b17ee17542dd88f103ca0b4c5ee866317dd0b4e0c482d316b6278c54842e1933a062416982df97fa2a445ad8501141907960f2818885bb551c55f418997fe0b745fe4139877604e40c442dd8c5623c42de869f24a6202c31e803115fd095612a82ce85af078c4ce42cb82ca2fda163c14100b905964788164858722f45fc42c18512407a15fc9232aae2c9a15ec48b28b2254a15cc62b0f9e19d415ac66b04722b3a02bc48d00ad09562e28254856718ac3e782390ebd0ab60ed87cf054f2b6456b86da853718ac9cf87ce8533171cab5415b8c9a01240ad95de807b00f424592a8852f2b642de81e3112d095631582548527096404542699a0e022a12ec2f908a656c212ad2a1006108fe56c932d17d108662a885d3144e15d2102c031090105a60b48abe84072b5c5a441f992be2b5c4bf41d98e5e4e9206ec0dd0a9e0a54339863503f2221a059c0b30061051e17a9420826717240a3412fa6ba49ec1024121a32218146c940f5a9fe54fcb349457060503760fb895a811f13bc078806e80cb00c4405862b0f9e19b41014031806258f401881a90caa121c0328255146a04bc2e481db04722afa032c065006206a432a848f011e262c12e408f80ca00c40d48655090e19442f9862b199e04bc0898be103b628340478a9080cb00c40d484390c6e195424386510c76)) (q (ReplayFast.packedGroup 6 0x2ce2e385bd032e3082047c62b0d3e225a038c1bf0062202c39c805b0c5653bc038406d806203fc405404381661264003804329de02cc02d862b00da202c39c80718f9e01be2ff866b148a54449d0406d8062081432886552a1617cc17040438166001c04781bf00de02cc003808f037e00c44058043032e18acb348ad9017201b44be80070166023c021819701ea121c0df80bb0062202c39c864d0406076c038815b0b4e155c10c40bb8166001c04781bf0062202c02181970c560374a8593f3006e1f3cb348ad9118202e634f8c448167001c02481db016602ec018880b0e72040c05c80dd121e4fcc1539368817302cc05d803110221ac405c85c712d6042e95e80368207538405d80311016001c07fc04903b60ae205dc0b303de06fa059c0070092076ca7f80b30176171c0818c2e81772c2c4fa8c208173308445d8c1c816700c4405862b01661a7c61040b38b8e0192045c99b006d01fe2ed8bc880e313bc05c842104aa4602036c00703ee0a5433988c1006e0d6c4488a60808733440dc804c800f02ec02180071332021452f8ac68087550c003c0070062202c05d8b9118ed001e003804301fe06fa021c0bb18ce01b4021848f0215010e05d806d133254fc5028cd1008501b605d87ca808706a40214007817631dc003807f017602ca003c0bb18ee16f45638071000e00c4b0881451015001e05d8ac700e22cc4036884710161ce43a58007007e0b1c5c54007817601c404581db000d01fe05d82d280e319340088071037e02ec03f80b381fa31dc2de80b280ff06fc01888150ed2202c3a5873901762f345638315007e0bfc4688b8a80e306fc018880b0176266414d405b80b618ac54389c91296170c5da9253101618f4018897080b7016c009807080b7016c4d98a871392122c12640718352013202dc05b042a01fa02dc05b111a01c402d81b303b6043cac6823880e304e40388031101618ac34f89b08273043c4de81a70ba201c4018880b0e72032ca2b82a9091a076c01b897d275a0f14b27410f950e01c4018880b15b2255a02dc0bb138a016c0cb807f80e200c4406862b00fe03f44d589a880ff26f44be807080b726f4038803110161ce402d804914ee076c03f854f021e04e4190828b0546258a087ca770f42019203fc9bd00b629dc02484f100e200c4406862b034a01fc0a0810e834b01240ed80710062202c39c81a503f104e603880310566202a03fc2f50f6e325a02dc9bd00e204e402d807f2c9e0a54339864b06860f1203fc071137a04e414a82f50ce606ac2a7921b06560c9c0d780f300fe00941878216835704e432685a7175e016c2e88b530ada553c6c54139967218ac0388031101a25b2038c1bf027201c44de869b036223d44b181ab056208ec0454071827206fc4de8963047e06ac5a68071011506ae0d582de827304e40df89bd034e2ce4047808b03b6258c315841105461d04ac68676827304e40df89bd0ce60d8404581ab12c504e60df81c7137a08fc1788673136a022c4b18071935251b44a58971111a01c409c961315a626ca0e3c1bf137a258c0e3823f80862d3435941c78d36542404581ab83b60eec4b841a7817627120d2c03110221ac44a588d3139104de01e823e81770b3c05d80311016084454388aa821f578407e40bb859e00c4567866b117d025e6208209136501be4be806480670d4c01b400781762cc2001c1b10d3613c417c810f1252000c00382d7006614e4021808b0a7e0a4c12d831e8067001c001810f036213c42858237029e0c4c2d490111c26069c18387090d8e01bc799809d00e600cc014903707623ad2037c25f2151001e00181b109e201bc0cb8427094a14c2001c4b909e22d445a6869b05f2000c2e9806f03561aac30e861b0c3e0f043e88a7108d2565c5134003800613c45a88b4d134606c4494810f05f2001c167826901161cac55683bf004a073c0e4809726c61d14309828303124f4c2c88c72812f0be427881b1155a1a6c1838263034a261c1b2825c800f238463c40038d362d3425c95f709e22d440d883790a1608dc0a78313070a069c3858709245647bc1b7805300f2205c476806f000e000c016837906260e040e383910aee025c81882631e5d025ead3836b012e04dc81982631e6104de1e083bf097e135c39581371f910dbe0a7850b06260e140d3870b245612e4afb894f09e22d445a681b106f21a6c1b78371070201bc0e383910aee3aacad395bf1d590e164a784f116a206c4285814f06260e141b88e6c870b0de40d884f1046e053c03c8817060e3c0412f8ffa870308dc8088eb5102e23b4799802d04c640da1b8c11100be04148aa8f791f7e40449bf8cf7034d0dbe3928e1300be45521b3c1af12ed0d960d884a110e90d8e98980fc85e718c440d42d38b7a19ac5bf41f78ba60bcc14a81f704662adca9a40df85a6037c63c42d38cd6311c3178197127616f456886770e82559caab8b3681bf2b442df866b05a6514406f43618baa13bc183435f880e0abc3bd435d800a07ea15dc2bb01f90d5e31887fa86a33ac41d18036807f2b5c94381db007d088e33582228103020466a434f8102283a1a3c08108e90d160408964823f020408f434381024bd219fc0810b0d0cf60408aa08673020448d4337810243c219ac08122810cce040963a86630204ada432f8102) (q (ReplayFast.packedGroup 6 0x37c0ef824d034e08e48ca826303d203da0efc05d021e01bc09b83ad0086001c33681370c5a1fc48ca81e881bf08f4095805d0086001c037919500cb04dc08181e90571017619a869d232a037c03740438ce601942e9819700de0134335863100ba010c0ef8325021e04dc08182f3075a1fc43f280331a4a4ac40f941df80de19ac021819700ca04dc0268631103a1ee40ef812b2aca58f408141df80ca010c037805d0cd6013431886770ed204e418c8193062a0bfcaf0918509e24bfc89d94c100b5039e0f981b1026e19ac9dc80e68087017417a8673047a093402193230d3a149c6548231296a04f48ba82ed03a6189430c828304ea09fc13181df03620b6484d405d84da08f402e428f885e040a08ec03319de358408e426da32a09b40cb8003051e01bc2e992b103e6192c16f428f8c8e07cc0d885e305c909b60cb800304da071c211806f026e040c019828e84db0b8413681f285c30b843d8827906150b9621181c70aee169c88c42e180de065c16fc1370282249402d42d78832043a147c3ad051e43da15fc423038e0afc8684043849a08f416b804301fa18841a585d3144e15ca16bc23d049a09a2169c23d06cd0b3e0d9813903563502166d18d02810b1e02680cb01750afe86a84c31fad05b6316816c857b001c0f5804c857310bc3da405986f201620c8c37903210ad61bc836885670de41b6403786f600da158c41d006d0ab61bf8036854f0e0c01b42a1871200da02ac055006d0a761c580368537106c01b429986fa00da14bc38d006d0a4e2448036852312fc284428f897e0f020a6c4bf0299052e25f814a81fb137407e426989be03f2131c4e101f9097627180fc84b70ee407e425589a203f2128c50701f9093627580fc847f139c07e423b89ca03f211cc44101f908b633880fc84330c041a740518962014210bc5c50bd108163238eec827b0bd409e4203a40614220adc41902b5038e07194a30e3907e64c78a7b178e2d144f18bce83ef0d5401b408181020dda07ac28f051a03d20acc415006d04f614e813c810f021c5f58158827f04fc07e4007800e31e206fc00701bd019e0038066810f001c04341f3800e31f20f7c0070dad07a600388e0838f001c51c41bf800e14e20dcc007165906ce003858e832b001c0ca41b1800e58b20d5c00715f9069e00389e0834b001ca90419b800e2cfa0c8c007092506260038c0482ff001c5844169800e28620adc007153905660038ba48293001c4814147800e22620a2c00714b1050600389ca8273001c5eb4137800e308a089c0071729043e0038c6e8207001c62340ff800e2d8207ac00715c503be0038b6e81bb001c4f640d9800e236a05dc007127502e600389da8167001c457408f800e258203fc00712dd00fe354881b230a494401f4071800e07cca848c7880df001c63f406da41e1e3c17d812b02f644ec03581931b1a130c14c4065800e066a02dc007166d015e0038a46809b001c56840498ba24eb2021ca7d01f900f60c48146806309e410d827f2bb5001e0189195007a00c400381b90062010c0038191006219c401e800716a646e412840438086036401e4043807a00c40dc8006807b00c40268013007a55240038031009a334402481db29c201b201ec0070062152c0264031800e010c018803d00ae0194335805b15b22afca3d953e80b7001c018803d00ae01942e9805b03b616f411c40658ba6016c0ed932b159e1944405873904720eec1548b1510c2032c0cb88c480b7135416f4057800e00c401e804300ae152c16f8acf03b604dc11c40578cd6001c01e80430b7a152c3268d232a7d00f60188043007a4fcc02d8057147e2c4a02bc05b00ca010c003862b032e015c102880b0d3e24c415e8c6880b7019401e93f30062010c003805b00de065c02b820510162f0c5a38ace80df5524037807f148901be9f9954908ad019601e8007040a202c9f9862b0e7201c201ec0312a92001c01e8065032e01240ed806d10c20eec56c406580860814405873900ca00c4315869f159e53cc15f403d8062010c02d820510160714315806f0f9e00f414b813680df1ce4037407f80fe2fea036c2b524a501963158205101601943f582e480cb010c10288110d621f8c61b8031000e016c5a08b1900ae065c8f08c010292300a02bc0311632081440887e310121d0c40587390062552402d8b91059a2b3c4868c3f0c06151c2a4946703d20a44104822c806300c4ab38064806302cc021803110161ce4003806d0172023c2438057091600dc0b48b8502fe044c15094d9089a248491089228173001c0328031101601b49f987390c560b943e7819912aa1a7c5b68ad703b60c5c03280bb000d023e02d800700ca00c440580b300da515c9f987390c5602e497187cf2cde2b5c87781db011e255418b80bb82b6362c16880ef059102e631581588167019416880311016001c31580b929fe037405d94ff0165037603282f9052a58d4a8b40b980ca001cb0893f30062202c31580b9017753bc3e740b9ac224fcc059c03110161ce4315819700e30ab4024406d95b231d2032c64d008606fc003869d00e2174c059806d0062202c31580650f9e13a418693f2816701c4021800715b202e40df85bd016623ac5e0945903722ec205cc0430b7a31b42de81bf006220543b48319000e01c4059819f1271) (ReplayFast.packedGroup 6 0xa021d1cd000500de0218eb5006e3af202bd10b055a3b1a00fc01f1cc9013687b84c31fc5010e15082a721e900fe08f833f2925006e743829d2121004e1428df4800f296c5658963124a2a7a001c011009a001c01f800301b2015a003c2db0006004c02b40038036010c089814100e2030c00d80430366001c0018631010e282c0ed82bd032e174c081806b021e04dc02d82d704161764037808d0a9a02c2035c007035a01aa038c01b0086015e04381b3000e464414581e701e9006e00d8057028204cc089406b800e0b44060943680d318c433b874115ae52b40384007810e001c081803f009a18bc037866b0cee1d0405d94d9022500fe045801a800f021c059803f0272040c09b862f000e015c03781a71a820bfc034811305ea0a5406f406980ea001e0458113009a4f240618a0b03b604e417d80e1036601a43b4862f026a462c18c819302fa05dc03e812b00de559409f806b0daa001a035c9e3028100fe984806b010e02e401f804c817301ac03ac14100ae01bc280804c80d701ac089407183061c440ba8a070486033404e807506121d54362403f8cde00fa035c07100d502ce0598043003502ce02680b30c620b3c02b40b3827206ac089804d01c202cc05c812d02fd02e617d80e10d6902ce17d82530d6a04da058c66f10364944354879f0e221e3402e82930066219c37c8df108b21fc41ef91e5030a027427c80cd07520eac282842d0f7e0974363812b2bea01ca04ac71f0392099a047c3bf04c50236037869f0fbe0b340f9408b8116066c0d3806f0116001c31687110fae150c026935d0281022e0268011008602ec0d38103010e15a40ed831703620d5a043c5bd00dd01fe1d6811c8037006c02640658472094411e80fc8037006c0e2863100de019403585d10d1e1a0c3358011094a06bc08181370a6e04d427c825123162c9200dc057009a00440d3814101d2004e16381028023111c03f801300221cac00d85a9093e58140e781cd0392021c1d8808a810f34648468d7880ff01fc008801b2c7a08540e3407f842a078400d801300fe0af40a0407f8026004400d80f68027004c22340679e423f5c0aa8f6880274dc400984f501f602c422d84f3047e13b4008801b01f2108c1a895af0e5211dc15f40138036004422d8a690d1e15b42b9867d0872169c323820506360cda008d63d002228cc148823f2781004600d81f31aca030c0098cd100224f0411f80870c62019c154927901ba078c03f4087834a039c047814511960252033c66d0036004c66881a522c1008681282971ce9007e75f84c31d89006ea698685093a190c4f9823f09da10e422380fb052211fa008c1bd088e127c00d801101e629a421c81a7018608540d48a5503b60694503804c803710e425693c1047e0a446ce4011a6e21a14ac481a90022008400f801b08724dc433e81a909e613d4046864b05ee07540ca8007047e1ec40a58067010d00860d4802103fe21ea010d37109ea08fc05995af004221ea059d37109e606a427a80b32bca111a043c4f5035213cc04340b3a6e213cc0d4819509ea001c05c80878166021c0a340b98352019e0f78066810f05240f8823f0cda021a033d37109e606a40ca84f5000e08fc33684ed0d26019c05c8169010f281c0b680c301dd019e0ca94390cda019c07f829505d651748ba82ff044a090404340ff8cda0a7c07f4067832a04c477a8a0b00cd03de2d4903e81df35940fb40d981b2032c07740e782b62afa02ec03300b9038627b81370b8e13c427a8103049a18bc27b81370cda0b5c6fa408988e2119c1a8406b809a01ac04481e3028101ae04485c9008619cc035833d038901ae035866d01120bd402681390c6252b433b805b052a1da439a80e081cb0d6430040658086071403280710086175a070c4fd223d0196339833d00c901c6341804300e101268dc804881bf0bac174812b047a08942f840898086015a035c23d049a01ac11c826280d701ac33982f5049a07ec02180df01fa149c0bc8ca901c245d4a9b825b0111038617a93cd04b609eca9d40df85ea53aa035c04303890196021801080bb0a4ca4b404380de01ac02e80df04f608f40958043000e09d4962963d00c9037e02e963d01be08c43e440df80d608f4147804300d608f400380df00de18b42df95e081bf010c026806b05ce0a2c11e812b000e18b48c2806f054637740ed88f9026d01ae02e84f10086001c17a80df00d60bb41758225009a0a2c037854306ce03943f49185035e50a489d406b80ba01ac070809f0a4e25da070c05d01c2010c003806f0a86066c06f80e7027a013411280e50fca19b417940e189e20bd403e87b701c22012073c04303360a0c06f82f503a6201430c862304fe01345b280e700dd01ae02e963d00d50386171827504c901ae02e836700ba06bc02e84f105ea05e489d80c301ee01ac070842729a101ae03580430372037c003829505de01bc112854301ca1fa43f6879f0f1e2c5c1ee818881cb039409b40f7808606fc18780e180ba13c489d82f51952038400188050652186423d40e18886017417a84f123ea01f40e981af224d037e02e82f509e2038406f94eb04c5038617a94b681bf010c06f81b9000e18b417a83bf050601bc0d39443069a201413f8619026e16640d880e081bf0b4c02ec05d026e043c02180070c5a)))) (q (q (ReplayFast.packedGroup 6 0xa01ac0a71001007625383a6801b3d8c0018043006a00347c1859f04e63d6400e8257048a168400382771f0a1cac0238e55073201047bd82752a960b542bd92e71ed9011e01a801d04b2083400689eb01360164001800d1f06168401a872b04ee3e141398f59003a09147ad81c104b2083411b86b90d761c8c363938d0ffa1e147be40359ea201447b1801119da011c0f580351551011e001800d1f06167c13b8f850b4231cc1398f59043a15ec72a83991ef5007602182891ec500367b1800300863dd40038f83017a0a7472a9265041a0a647bd85031eb2045c076810504ee3d2c00e8f3f1f0a02741bb828904ea3db42bb84cf077e00342038f7c8017002c001404597b6000a01ec061121100ee00182d5000d00d62e285ed2b8a1fda017d5310005009600180071d8e197c761402380c22292003c0030162008c2d0859f000e40ac028802521b200d40f5802f18e500d6001802521b202c4011800700a2167c565802fa12a09cc00081730af60e64866402584ee4252011c0030cce02c2003c003000e02c486b85a11a0e07f411b84a70046435401290cd03424fe42048201047206dc0e581c9029a41fc00082db011a3554393922b056615ec05640258006004405884a70c86435c2d080071bc60e648658e9b004a080417b8473024a292c6a44025800600bc05884a721a601140238f211ed2026c22880591c820642011c0030162129c95286430b42001c6f1933721a2008c23b83471dd60802011c1fd046e001c0588de3219a0684201834104020ad40db81cb05ee1de483f80bf24764f92003c0031402000c05885a1004a40ac042800720fe09c484a4007846e009481580b11fae06ec02880070002013c0b99095073202ac86590cd04ea00ec19d90c504261c9c4104007804a001c0028ab6800f000c012902b0162168425e94fb0d061a3c2ea86650bc6185c32290d9043600f401181eb011e001c5674025800602c42d0872b1a0e07f402f8025036e072c83f80670086000c05885a11a0e1cac02f80250392000402781cb20fe07340db81fd03a608dc7eb83992196433419d80ab006a084c3938821218a35ec1884035806a3c8412c9094815b0a0c86c40ab815a02ac7d980f91ed1019e11b80b11fae3a6c84a825904ea3c84862809b0052208498a805880bf000c05884bd21a63f5c02f8045008e3a6c8658f2100ce3da404d92b48163000c25580030162190433286830d0e02ec93283b10e76010c1449094817702ec86940b1a1a602c405dce9b053a432a058d143219a434c14c90ca811b008ca9b82330f91019602182c08043010c0fe8085051200840594051811a010c4ca8051137a019405889c5150e1bd40ce40b18006258c03280cb00a226f4005829304462722032c043000622344b18631132a2a1c0328687000a0bd44a58d412b124a22032c003111a01444b189c900ca002c4e280b11296071406989848163000c4e48963111a2a1c2de8065001627142a186310d521f54058831d135102c64b186310d521f5412740658006010c4ca8051137a02c44468a8712c618c44e485bd0cee1d4c149829b044638b4061819302ee048c09589710a3252b44c281db047a07145c180648167010c0fe80850512409a058c0b101662232058c04300061a1405d896300a226f44ca86311c0a27142e280b113521bd492281ec8177010c4b180cb00a226f44ca8293017626a40f692390dea1e9205dc2930066056422c91990a3502ce02889bd09ee09344d480b30b8e0172059c00309ee26a4126807f0d0a055c70289c701ca271203fc4ab0005019602e89a880a302ec4e28051135201fc336823b1672258c03280b280ff000c02889a90176271403f84b7138e030445489b2818302ec4e280511352258c8ca80b280ff02ec4e280511352258c059807f232a26ca03fc0030176271402889a912c602cc4e48bdb1c1a103c27c807f04a102ee001800b011a000c34b80b9015e271c02889a90b8e02ec5438dfa81770a1435885eb139102e6251800280a3000c05d8963268225c414689c9150e01442de89b31abe02e444640bb938a1714021800312c64d044b8828d0d2e26544e48a8726ae0fd404f898504a622346af808c8173000c02189630c624d044b88697132a02ec4c282531296172405c40bb867254244e240b9808625c44ca95eb130902ce446808d0163172c1ac8092811b00444d9408b8022021e0018071157e30dc043808d2ab2065c2e88a3526ca31ac04586311752176c636408d80e2021c61b8abf0c6202342118ba318263824009408d8116010c5e28197146a0f1c046814f0c6219dc6a08769063252fc034408d8b92171c51a81971825021e61b8abf18ce09f467a960a80e32afc493801100c2032c0388ed718ce09f444f4071819601c404681db010d02362b4808b8cd631b2043c0030c6204246368c6b0cd6176c2de8223113e035490c40718b7a31b2037c5c70215004e2e3801280c301c461e808713662aa458c80030086002c5d886430c622154255830300de30dc03a8a570cda025c62084cb295a0bcc9a18df50ff601842ef80c50192077418282b10a8e08a2043c00300160b54ac484ab01e61a0c531855705921cda038c071186e01d4336822080eb0aec001407180862ec40cf87eb01d501be14d961e80d7293c464405ba54a) (q (ReplayFast.packedGroup 6 0x425c008805b004e021c04c829b25d617246d38df481a3484c003805b0039031655f802b18cd02d6000909b0af6424a032c1fd010a019204cc08f1b55024604d80de81131a1c13c80b3010309cc04a405781aa0a5c74b404d81920392023c29b000d007e026801f053a42d201fc061122100b60af80a0805303dc011c2dd1416083a00ec29b0115003e02b90fe801b001c006801d02221d5c07d810d022a014400780c901e625ec0228535020a491c11d80c5069219b41a883770112027401f8029051606648c88aa8801f001c006811500a2011c0068007022a04441a8802d020a0144007858901220044003800d022a16ec0118abf186e020471881208123036c09a90a48103008c61b801d000e00340888115005a0414007809d0b762afc06c827d053a2c8c65684ca8047001c00e800d022204540168105018a01440868757012202d400880d1053a32b4737850f1d8a0224011800f013a30f419881f701c639dc13081eb0baa2a4a011c01d000e00340888757022a00b408280c506a202d4068829d021a39bc2878ec50112024400880b7033e32b407d813f00a2020404e8c3d066207dc0718e7704c207ac5498d2d004502060038105018a03643ab837701020d2416d82f50131034605a8007001a044408a802d020a0314028810d0eae0d44806850f21fa0224068800f013a162419880da81a300340038115008e014205ac011001a001c08a8091005a041402880b5001e011a05ace31013a02960528c3c81230074003800d02220454016810500a20a4c761835121f6011c0078589216a04d4048400f801e007434181050b4a174c04790a4801f003c00e80070d06041408c80d90b7600440eb85d3011e4fec05a803301a2250205ac969169e2692007c007001a007408887570d2203643418105018a04240c780b5001e024455f8ec31cfe00441498aa504122932084c11102120d4205ac00702221a0c082818f01b5003e00e8007001a044434181050232063c06280d90d221d5c1a880110212024405a800f1cfd04662e885a4821309e413f81d105d2020205ac03304fa02447618e7f1cee0a4c0f181190ba62842014c0c906a21d5c4bd80f30a6a13c411d832306921ca48b78377005216042c48219063602d471b80db01222254727827d1cde39940a988fe808f001c06c8011008d02660fd8c5702ce3992023c01d000e00340888351005a011c0578109018a1d5c07d80990102053c00381110eae0b6c17a81fb02ce047c09f8c571fd20a74732413f9cbe0a747e1411f823e3ef204cca690131047e16d814f05ea315c0fd81671fc5011e003800d003a044402380f7814e04fc87d90df01ee0a4c08f413f814e04ec875829d1d4904ee07b827d0205024614e8aef027d011e0068007003a04443ab802d021203141a885a50b020c6c2c48047069238dc9d180db02760fe41f8809103d904ee09d813d83ca30f209dc27d0066306206dceaf034641a2023c007001a04443ab831b005a036c17a81fb02ce04f41ba81d2805b00740068007008e033400381111d8e445414e90fe803b00340038111003a3a3c006802d003a026c13b8ec9027639fc006800701b203ec13a8e5f1d4a0abc01c413f800e40fc03b903c8277003400381110275013602690fc827700741398e8e8087010c0fc40038276000a09ec165000502be05780028273055c00140a98152000a09bc043045504d602189d28267201c001413180864a22096ca630005049602182fc8247010c4b3411f80862e1a08ec8a10005044e4598002821f1564001410980865612082d4770005040e02192de81ff010c97340fd96ee000a07cc043105503de021898c81eb573400140f3ab36000a077c667000503b69b2800281d7508400140e7a55a000a072d1e900050386934800281bf27a400140dd808606d206cc2d50005034e3308002819b196c00140c98d2e000a062c657000503063208002817f010c45a40bd808623a205dc04315d102de0218bb08163010c5cf40ad80862e82055c0431125029e02183108143010c540409d8b36000a04dc59f0005023e0218288811b168400140778cbe000a039c6650005019e02189fe80bf010c576405980862f32029c04317a9013e0218bd0808f1974001403b808627c201ac043168900b60038115074d00a64078002803b00a40018053003900a6001800d000e00ec16a800300861684003865b0cae01e407d810d009e41447ce8ff5051202840c0802906620044023802d00b21ae435d92050d8e00d400180a1000e196c03c805f1c6e05bc0b8825f03f5017e0018237000e195c786807700e6053c0a983491f9e41a41e78b111d7241b2014c04320a20a2411b80a1016e017c12c8f0d002200a49d18059029e38ba02fc04320a20a2405080790096011c01680590d721aec35e87230d8e019c13a805e80cf08dc124824b048e3c340fd8073029e054c7e795af04a9017e8338625046e411c3e481bb297220847e780bf09b209dc8889070809f000c2cf85a1000e195c03c804b04e65764140832d04fe40947d58ffd217600b441680590d72089c69c840d215e134c85b4047a03609cc812403b80a2011c001821d0b3e168401d804f0b8a17b43fb87d302c1013e4418a52808f014410e80070b2e1184001859f0b4231cc00185a104120b545984041897a) (ReplayFast.packedGroup 6 0x15dc0138631005e002c01489ef00ce08242d789f72a1200c450d8d6b002500a602880270c62293c2e48029166900be51e8a4f1661006e00d80228057009c0158050804f009c028402d8b4a008a013c023004e2b1c04e8acb009a296c00b8ace804f008c013809b159617143168acf005319ac2ed87fa804f0044013827d1551009e15b8ace804b026c0114007800e01d2011c011009a01440128a5b155202843178acf274216f400b8acb018203f455f802700461a7ca7a96210fee067c54f89371161009e0128051159e013452d8017159601fc0144025804a009c0288dd1011e09cc01688e5151d00b601680270cd617ec028812f18ed009e0088051004e00bc46f8c3c805f014446f804100a200bc01380250286319c02c8a3d295a4fc49cf8065125d0106028802f004e015c0238009004a18c4026808503d6319c02c93f1125e01949cf8c1910364d0c26580132316040c061804102720d8c3428c7700da5592032c02700b20094b2c80d680af009c012805100ae07ac02dc01718ed015e02882091a3a1c7410f4027805e002c0134055802200fa013c027004a01fc0169441009a086c02b80cf0b16015202bc011010e0074211911520e60a4c04b4055ab3a009a016c5d301d900a6057868301d9009e017808f00fe42fc0058011004a014404380110526050c5124025804a01345784025809a00942de8b34804b0134028802f11be2cc45958631004a153c01c87fa804b0134b108df51616009c14d4023810a04da010c1210bfa17fc918401f85360a14058400181c2000200dc0cd0001003e03b800080130044000801f0036002404d811700ee15dc00783510b1200840128029005a023c13a8271046e510c0118ea31d0627040ec82af0202396a011c2972202420c87b81c1271a16cc2038022805b3a2c14b90a4805341a414b8e7c804b0004010800900ee429c0008009022e007c007802100ee441400d83510b1241ac87d84010aee023c84282370382510c87c938d0b66008e396875d0bc10086000800900ee026c08b801b003e0d442c4800f0042008c1508e911d023b340478271046e3a14a2181c11d82223cac3938c804700040108009013a026c00f81d700ee045c00d83510b12003c00690b5004a41bc88b827500aa457487594430202443c1af813e8043002404e809b003e006c06a800d08a204f200fc0010036002404d811700ee007c3ac875701aa1c9200fc0010012008c010802909de006c08b802d0002027404d801e805b175409280ea8053008c06e402181ba0004004809b0036045c04e80cd00ee027c010402380020024066832f0002006c004809b022e027400fc0770041006e000800900ee026c00d928f084614ac8a980cd0589006e000800901360334a2f801b1da60ccc06c80a7030e0d7200dc01b00120274aa1401b800200248b9809b081e045c04e80770326007c0fe801b204e0a7473a401f800200248b9840f013a064c0fe902100371ffc07c40098002046c06080d30192037400080570182034c343810d0202045c0268685003609d41398271001209dc311845f0a9e164c3e4801f0256058c09481db004604c4081802d27e6237a011c7c90dda008c5618a6d2bd20282011c0c101a603243f983730856159410780f6803f05ec03e85148037030406980570d06007c076801a803f000408680570182034c080802902c601f428a80830d0a045c06485910b2a510c14182030852030406986870d0614542ca823505da099c0ed944301da0304069868504d203249cf83a70046007a014c0c101a61a1434380570d0609ac13c82350a9e117c00080c101a61a1c341805704d609e408082350c4249c400080c101a61a1c341805704de013413581db022e03242b2842b273e08c401440578002045c02b83730749015e06080d3019210ac0008117011e42fc85c82971d25003e04d8583084e003a026c0d90001001e3368007009a18bc2e280b9015237d42778c30809b2b1c003c00101b2001c02680330196112c33680570996555c2e48c19147a1ce43b080c909de0ccc09d831480af000406c800716610136065842f0192227c48b89830b8e2c1456f85c9013e279a003c0cb000d00de3368074801f00041a88077006e003a013c08d2a71000603f800080371a1c34182790101001e13e85c5113d0006028801b004e02440038011021e09cc000804d1596310463981eb018e1144b05404d8412013413a8b28809b296c0158b30800f006c013804d000e09cc6f3809104ee0144077810f07222374023404d804e006c048827721ba379c047823700a2103c2f290db011a0044073805b0d06022400080470bb6237410380c5073210648ab8e9d03b6091412c90811e4625443668c070ad22a7a023cacb11be31ca013c05b011610ac023401b8036037c04d80c100e60324008808b025a014484b8dab0526029200dc027009a425c02b90931bf2006c9328cab07e20b0c003405785324242026c133004e2b2c028808d18e617146d59614804f04cc01380950bc602d2013c027011a01940288095000208241cc839118b6425c003872b00b603142898ff901ba34b403d8d7b13a203d2013c027212e015c003804d08550256140809500b6026204ac27901ca1a1c341808d012a019204cd09b212e022c00882931681009e2d2926501a2))) (q (ReplayFast.packedGroup 5 0x38c40094009800e008c04e800d01160a6c00e8293001e03fc053842b21d5001e0138051000e17ec0978998800f00c4019802d00320024003814f004e005c3188013006a07f40478085147a3fc42e480691a8100d60618e17183100c6019802d00a2002400380270c62004c0748a3d00623062019c02711be014200cc007004e014400c85c5050e103c14d80450065006e00d8138802300440c54033802230da018c01b068900ae00d93228053006c197401f8036542200ec011188100660088c3c800f001c00e8050800f004401e8007004e24bc0188c18800f00644978011002e006401e801f0526001c633401f8022006401e802701960084011800f003e02cc00d80cb024e08b401085bb03da0d7200fc04d15610066016801b00220064011800f004e0024028897b081e00fc0f5827d145d0066013805103d600640088c3705360b2a00ec055004e07ac00cc27d2c15005e02880110036008c02c8017016e003400c827d0136007419c8042803b00440118059016e006413e809b001a009c05e80cb018d0066008801b004e01640f580230b8a005c05b800d02ba159c3ed87410032026c01a8339280202f200cc02700b2005c2e281eb0ace1f6c3a0802d0012006400881eb016e2e5c15480c30196385c00e40198022006c016800900b2171401381eb0ace1f6c3a0873502ba005c1e380b7011e07f415480cb003200ec19c80aa8033004401180b7048604747f882931985005e0088059016e005c13e80272c1a014200bc011004602dc0068027013601440b580ac80030134000400d802e00ac02c804d003600a401981970016003455c80018002041a006c01100a2002c00b80290066065c00680bb016e171c278824d00ba017a006c0110046003c0cb85d300160bec05b8577055608240fa80190226007c211800d20de114483440338022014401c8017004e048c50180528063171c017c0330125007602680be802f00c4026801d119200740288031002e24e200ec01b004e00a4028804d005e174c005857705f6065c0fa8039041200640899323049a19b400582090046003c31880130022108c045801d180e0a4c8374039804e18c4026964b166900be026802e8063006c013802900a20134017800b029e18c401887610fee14cc037964b166a16bc6108071013e2e4a018c0110036053c03080cb0c621ce43ce869f2aae0a9494394470c0a00cc22a8b0705262b8404f8b26805f0144015805b166100a6028802f006200a4026806b004d00c60088027005200bc0f1806101960aa439e929d009a15dc88e81e300720632017c04d13de005c5224029809a006c04780510056) (q (ReplayFast.packedGroup 3 0x9c006801518e5000e0058001800e008c04e800d00062a540068003000e008c04e8001001200140898013004e30740178934800b00640018007004602740068541000a290200cc04d000e008c04e800d16650016003802700a2000c011809d001a53e460e873d0d62042a001c007009a0024011809d001a1744002808f00920ddc00f800301fe029c00c401f800a00240038023013a009c028800d1482004401b80e88033008c00790a1213e0a6484e4005801213bc00380f1000a00aa009c00700460274006801c801301340038023013a003c0138631001a013c00e8b3301160a4c14d93f1126a002400f8c1d0846) (ReplayFast.packedGroup 2 0x1004a003401380070012007400180110b8a0082001c003004e001c004801d000a01e4011800f0b8a014405981eb0052070c60e4009800631ca003c00318e600140288003004e007400b804b0b8a084414387610fee028c18a8319042e060c289840100c60544117400580fe000400180510036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38280 : (runProg 6 (evenMask 217) (s38280,get4 s38280 0) p38280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h84 h87 h90 h98 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R (R Z7442 u24 24) u52 52),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5247,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5712,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4913 u84 84),(R Z7648 u28 28),Z292⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u107 Z2239 107),Z5890,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3200 126),Z6814,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5008 u117 117),(R Z7811 u98 98),(R u76 Z578 76)⟩,⟨Z1554,Z5454,Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R Z6196 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,(R Z6938 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5111 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z5568 u117 117),Z1823,Z1823⟩,⟨Z2642,Z6432,Z2642,Z2642⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R Z7514 u24 24) u98 98),(R u65 Z32 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5273 u117 117),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2067,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2961 121),(R Z6646 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4940 u90 90),(R Z7701 u24 24),(R u7 Z339 7)⟩,⟨Z1296,(R Z5375 u90 90),Z1296,Z1296⟩,⟨(R u107 Z2273 107),(R Z5992 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,(R Z6847 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),Z5037,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1642,(R (R Z5487 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2487,Z6260,Z2487,Z2487⟩,⟨Z3515,(R Z6996 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z778,(R Z5141 u84 84),Z778,Z778⟩,⟨Z1864,Z5603,Z1864,Z1864⟩,⟨Z2706,(R Z6486 u52 52),Z2706,Z2706⟩,⟨Z3712,Z7234,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7561,(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R (R Z5306 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5782 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),Z6708,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z4960,(R Z7729 u24 24),Z436⟩,⟨Z1373,(R Z5403 u90 90),Z1373,Z1373⟩,⟨Z2308,Z6040,Z2308,Z2308⟩,⟨Z3357,Z6870,Z3357,Z3357⟩⟩,⟨⟨Z635,(R Z5063 u84 84),Z635,Z635⟩,⟨(R u1 Z1672 1),Z5514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6330,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7049,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5179 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5634 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2780 62),(R Z6514 u24 24),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3753,Z7279,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4679 u117 117),(R Z7594 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1119,(R Z5330 u90 90),Z1119,Z1119⟩,⟨(R Z2186 u98 98),Z5838,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3118,Z6760,Z3118,Z3118⟩⟩,⟨⟨(R Z491 u90 90),Z4980,(R Z7772 u98 98),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5427 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,Z6124,Z2346,Z2346⟩,⟨Z3415,(R Z6893 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R Z5086 u84 84) u90 90),Z679,Z679⟩,⟨Z1736,Z5540,Z1736,Z1736⟩,⟨(R Z2582 u52 52),Z6376,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,(R Z7121 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z873,Z5211,Z873,Z873⟩,⟨Z1952,(R (R Z5662 u63 63) u127 127),Z1952,Z1952⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6550 u28 28),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3787,(R Z7368 u52 52),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,Z7457,(R u1 Z9 1)⟩,⟨Z926,(R Z5254 u117 117),Z926,Z926⟩,⟨(R u7 Z1995 7),Z5727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6611 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4917 u84 84) u117 117),Z7678,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5356 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2253,Z5930,Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R Z6830 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5015,Z7823,(R u76 Z582 76)⟩,⟨(R (R Z1579 u23 23) u63 63),Z5462,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6216,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3470,Z6955,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z5119 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨Z2649,(R Z6443 u52 52),Z2649,Z2649⟩,⟨Z3668,Z7184,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R (R Z7520 u24 24) u52 52),(R u1 Z36 1)⟩,⟨Z1032,Z5287,Z1032,Z1032⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5763,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z389 1),(R Z4945 u90 90),(R (R (R Z7710 u24 24) u52 52) u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6004,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3323,(R Z6854 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z598 76),Z5042,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1650,Z5492,Z1650,Z1650⟩,⟨Z2491,Z6276,Z2491,Z2491⟩,⟨Z3522,Z7004,Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6494 u24 24) u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3726,(R Z7241 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4367 u63 63) u127 127),(R (R Z7578 u24 24) u28 28),(R Z87 u98 98)⟩,⟨Z1105,(R Z5315 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z6720 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z457,(R (R Z4965 u63 63) u127 127),(R (R Z7742 u28 28) u98 98),Z457⟩,⟨Z1390,(R (R Z5408 u90 90) u117 117),Z1390,Z1390⟩,⟨(R Z2318 u46 46),Z6056,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,Z6877,Z3375,Z3375⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5071 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z5519,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6338,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,Z7073,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z5639 u117 117),Z1925,Z1925⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6519 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3759,(R Z7312 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4691 u63 63) u127 127),(R Z7607 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5335 u90 90),Z1125,Z1125⟩,⟨(R u107 Z2217 107),(R Z5843 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3124,(R Z6777 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4986,Z7783,(R (R Z517 u12 12) u43 43)⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨(R u126 Z2382 126),(R Z6132 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z6897,Z3424,Z3424⟩⟩,⟨⟨Z689,(R Z5091 u84 84),Z689,Z689⟩,⟨(R Z1787 u43 43),Z5545,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2590,Z6404,Z2590,Z2590⟩,⟨Z3619,(R Z7132 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z878,Z5217,Z878,Z878⟩,⟨Z1960,Z5680,Z1960,Z1960⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6556 u28 28),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,⟨Z3805,Z7388,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R (R Z7466 u52 52) u98 98),(R u1 Z15 1)⟩,⟨(R Z942 u23 23),Z5261,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2035,Z5736,Z2035,Z2035⟩,⟨(R u121 Z2953 121),(R (R Z6622 u52 52) u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4922,(R (R (R Z7689 u24 24) u28 28) u98 98),(R u7 Z303 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5972,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3208 126),(R Z6835 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5020 u63 63) u127 127),Z7836,(R u76 Z586 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5467,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2463,Z6232,Z2463,Z2463⟩,⟨Z3481,(R Z6969 u52 52),Z3481,Z3481⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5123 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1850,(R Z5582 u117 117),Z1850,Z1850⟩,⟨Z2661,(R Z6456 u28 28),Z2661,Z2661⟩,⟨Z3689,(R Z7204 u24 24),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4167 u84 84),(R Z7539 u98 98),(R u1 Z40 1)⟩,⟨(R u87 Z1051 87),(R Z5294 u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u57 Z2091 57),Z5769,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6675,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7719 u24 24),(R u65 Z415 65)⟩,⟨Z1359,(R (R Z5393 u90 90) u117 117),Z1359,Z1359⟩,⟨(R u76 Z2281 76),Z6016,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,(R Z6859 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z609,(R Z5047 u117 117),Z609,Z609⟩,⟨Z1655,(R (R Z5498 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2500,Z6300,Z2500,Z2500⟩,⟨Z3530,(R Z7010 u98 98),Z3530,Z3530⟩⟩,⟨⟨Z800,(R (R Z5153 u84 84) u117 117),Z800,Z800⟩,⟨Z1888,(R (R Z5616 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2732,(R (R Z6502 u24 24) u98 98),Z2732,Z2732⟩,⟨Z3733,(R Z7247 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4511 u63 63) u127 127),(R Z7583 u24 24),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R Z5320 u90 90),Z1109,Z1109⟩,⟨Z2151,(R (R Z5822 u63 63) u127 127),Z2151,Z2151⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6727,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4969,(R Z7754 u28 28),(R Z462 u12 12)⟩,⟨(R u76 Z1426 76),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2328,Z6076,Z2328,Z2328⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z5075 u84 84) u90 90),Z653,Z653⟩,⟨Z1717,Z5524,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z6352,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7090,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R Z5198 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1934,(R (R Z5646 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u126 Z2815 126),(R (R Z6527 u24 24) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3775,Z7328,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4731 u63 63) u127 127),Z7624,Z267⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5341 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u107 Z2226 107),(R Z5853 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6789,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4992,(R Z7798 u98 98),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 Z1530 126),(R (R Z5442 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6172,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6913,Z3430,Z3430⟩⟩,⟨⟨Z696,(R (R (R Z5101 u63 63) u84 84) u127 127),Z696,Z696⟩,⟨(R u107 Z1793 107),(R (R Z5550 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2610 u98 98),(R Z6410 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3635,Z7144,Z3635,Z3635⟩⟩,⟨⟨Z882,Z5222,Z882,Z882⟩,⟨(R Z1972 u98 98),Z5691,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2936 57),(R Z6572 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3824,(R Z7400 u24 24),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7491 u28 28),(R u65 Z21 65)⟩,⟨(R u87 Z961 87),Z5266,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u56 Z2044 56),(R (R Z5742 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4935,(R (R (R Z7695 u24 24) u28 28) u52 52),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1277 121),(R Z5367 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2269 107),(R Z5986 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3303 126),(R Z6841 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5032 u117 117),(R Z7848 u52 52),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5472 u63 63) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6248,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,(R Z6988 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z768,(R Z5128 u84 84),Z768,Z768⟩,⟨Z1854,Z5591,Z1854,Z1854⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3696,(R Z7216 u24 24),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4251 u63 63) u127 127),(R Z7545 u98 98),(R u1 Z44 1)⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5775 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4955,(R (R Z7725 u24 24) u52 52),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5398 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),Z6028,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3351,Z6864,Z3351,Z3351⟩⟩,⟨⟨Z623,(R (R (R Z5053 u63 63) u117 117) u127 127),Z623,Z623⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨Z2504,Z6316,Z2504,Z2504⟩,⟨Z3564,(R Z7036 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨Z2744,(R Z6507 u24 24),Z2744,Z2744⟩,⟨Z3739,Z7262,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4647 u63 63) u127 127),(R Z7590 u28 28),(R Z163 u12 12)⟩,⟨Z1114,(R Z5325 u90 90),Z1114,Z1114⟩,⟨(R Z2162 u46 46),(R (R Z5831 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3114,(R Z6753 u24 24),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z470 76),(R Z4975 u117 117),(R Z7762 u28 28),(R u76 Z470 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5421,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R Z6094 u52 52),Z2339,Z2339⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z5530,Z1729,Z1729⟩,⟨(R Z2556 u117 117),(R Z6364 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z7102,Z3610,Z3610⟩⟩,⟨⟨Z859,(R (R Z5204 u90 90) u117 117),Z859,Z859⟩,⟨(R Z1945 u46 46),Z5653,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2825,(R Z6536 u28 28),Z2825,Z2825⟩,⟨Z3782,(R Z7358 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z271,(R Z4907 u84 84),(R Z7638 u24 24),Z271⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5346 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u107 Z2235 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3195 126),(R Z6807 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4997,(R Z7804 u98 98),(R u76 Z574 76)⟩,⟨(R u126 Z1542 126),Z5447,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3446,(R Z6922 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z702,(R Z5107 u84 84),Z702,Z702⟩,⟨Z1818,(R Z5562 u117 117),Z1818,Z1818⟩,⟨Z2630,(R Z6418 u98 98),Z2630,Z2630⟩,⟨Z3644,(R (R Z7150 u52 52) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z909,Z5241,Z909,Z909⟩,⟨(R Z1976 u98 98),(R (R Z5701 u63 63) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2941 57),Z6588,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3828,(R (R Z7434 u24 24) u28 28),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7443 u24 24),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5248,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5713 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6602 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4914 u84 84),(R Z7662 u98 98),Z293⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5352 u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2240 107),Z5899,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3201 126),(R Z6821 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z579 76),Z5010,(R (R Z7813 u52 52) u98 98),(R u76 Z579 76)⟩,⟨Z1556,Z5457,Z1556,Z1556⟩,⟨(R (R Z2426 u43 43) u63 63),Z6200,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3456,Z6942,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z5113 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3661,(R Z7165 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7515 u24 24),(R u65 Z33 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5275,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5752 u63 63) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2962 121),(R Z6648 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4941 u90 90),(R (R Z7703 u24 24) u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z5996,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,(R Z6848 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z595 76),(R Z5038 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1643,Z5488,Z1643,Z1643⟩,⟨Z2488,(R Z6264 u98 98),Z2488,Z2488⟩,⟨Z3517,(R Z6997 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z779 u12 12),(R Z5142 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1866 u98 98),(R Z5604 u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6488 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3713,(R (R Z7238 u24 24) u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7562 u52 52),(R u65 Z66 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5308 u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5784 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6710 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,Z4961,(R (R Z7732 u24 24) u52 52),Z440⟩,⟨Z1375,(R (R Z5404 u90 90) u117 117),Z1375,Z1375⟩,⟨Z2310,Z6044,Z2310,Z2310⟩,⟨Z3359,Z6874,Z3359,Z3359⟩⟩,⟨⟨Z644,(R Z5066 u84 84),Z644,Z644⟩,⟨(R u1 Z1674 1),Z5515,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z6332,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7063,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z825 1),(R Z5181 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5636,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 Z2781 62),(R Z6515 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3754,Z7283,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4685,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5332 u90 90),Z1121,Z1121⟩,⟨(R Z2187 u98 98),(R Z5839 u117 117),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3119,Z6766,Z3119,Z3119⟩⟩,⟨⟨Z493,Z4983,(R (R Z7774 u52 52) u98 98),Z493⟩,⟨Z1484,Z5429,Z1484,Z1484⟩,⟨Z2347,(R Z6126 u24 24),Z2347,Z2347⟩,⟨Z3417,Z6894,Z3417,Z3417⟩⟩,⟨⟨Z680,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z680,Z680⟩,⟨Z1737,(R (R Z5541 u63 63) u127 127),Z1737,Z1737⟩,⟨(R Z2584 u52 52),Z6380,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R Z7123 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z875,Z5212,Z875,Z875⟩,⟨Z1953,Z5665,Z1953,Z1953⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6552 u28 28),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3789,(R Z7372 u98 98),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7459 u52 52),(R u1 Z12 1)⟩,⟨(R Z938 u23 23),Z5256,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5728 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6612 u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4919 u84 84),Z7682,(R (R Z297 u69 69) u72 72)⟩,⟨Z1235,(R Z5357 u90 90),Z1235,Z1235⟩,⟨Z2254,(R Z5947 u52 52),Z2254,Z2254⟩,⟨(R u126 Z3205 126),(R (R Z6831 u24 24) u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5016,(R Z7825 u52 52),(R u76 Z583 76)⟩,⟨Z1580,(R (R Z5463 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2454,Z6224,Z2454,Z2454⟩,⟨Z3471,(R Z6961 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R Z5576 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2655,(R Z6444 u52 52),Z2655,Z2655⟩,⟨Z3671,Z7185,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4049 u84 84),(R Z7526 u28 28),(R u1 Z37 1)⟩,⟨(R Z1044 u23 23),(R Z5288 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5764 u117 117),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6664,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R Z7714 u24 24),(R u1 Z392 1)⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6008,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3326,(R Z6856 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z5043 u117 117),Z599,Z599⟩,⟨Z1652,(R (R Z5493 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2495,Z6284,Z2495,Z2495⟩,⟨Z3524,Z7005,Z3524,Z3524⟩⟩,⟨⟨(R Z784 u12 12),(R Z5149 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1874,Z5611,Z1874,Z1874⟩,⟨Z2722,(R (R Z6495 u24 24) u28 28),Z2722,Z2722⟩,⟨Z3727,(R Z7243 u24 24),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4419 u63 63) u127 127),(R Z7579 u24 24),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5316 u90 90),Z1106,Z1106⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6723 u98 98),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z459,Z4966,(R (R Z7743 u28 28) u98 98),Z459⟩,⟨Z1391,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨(R Z2319 u46 46),(R Z6060 u24 24),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3376,(R Z6879 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6340,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,Z7077,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z5641,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6520 u24 24),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3760,Z7316,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4705 u63 63) u127 127),(R Z7608 u98 98),Z247⟩,⟨Z1126,(R Z5338 u90 90),Z1126,Z1126⟩,⟨(R u107 Z2220 107),(R (R Z5846 u63 63) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6780,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4987 u117 117),Z7787,(R (R Z518 u12 12) u43 43)⟩,⟨Z1496,Z5433,Z1496,Z1496⟩,⟨(R u126 Z2384 126),Z6148,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨Z692,(R Z5092 u84 84),Z692,Z692⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨Z2599,(R Z6407 u24 24),Z2599,Z2599⟩,⟨Z3620,(R Z7133 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z879,(R Z5218 u117 117),Z879,Z879⟩,⟨Z1965,(R Z5683 u117 117),Z1965,Z1965⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,⟨Z3806,(R Z7390 u52 52),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7470,(R u1 Z16 1)⟩,⟨(R Z943 u23 23),Z5262,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u56 Z2038 56),(R (R Z5737 u63 63) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2954 121),(R (R Z6624 u52 52) u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4924,(R (R Z7690 u24 24) u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5974,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3209 126),(R (R Z6837 u24 24) u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z587 76),Z5029,(R Z7842 u52 52),(R u76 Z587 76)⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨Z2472,Z6236,Z2472,Z2472⟩,⟨Z3498,Z6978,Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z5125 u84 84),Z758,Z758⟩,⟨Z1851,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1851,Z1851⟩,⟨Z2662,Z6460,Z2662,Z2662⟩,⟨Z3690,Z7210,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7540 u98 98),(R u1 Z41 1)⟩,⟨Z1054,Z5296,Z1054,Z1054⟩,⟨(R u57 Z2093 57),(R Z5770 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6678,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4952,(R (R Z7721 u24 24) u52 52),(R u65 Z418 65)⟩,⟨Z1360,(R Z5395 u90 90),Z1360,Z1360⟩,⟨Z2282,Z6020,Z2282,Z2282⟩,⟨Z3337,(R Z6860 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z615,Z5049,Z615,Z615⟩,⟨Z1656,(R (R Z5502 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2501,Z6304,Z2501,Z2501⟩,⟨Z3531,(R (R Z7014 u52 52) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1893,Z5625,Z1893,Z1893⟩,⟨Z2735,(R (R Z6503 u24 24) u98 98),Z2735,Z2735⟩,⟨Z3735,(R Z7252 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4551 u63 63) u127 127),(R (R Z7586 u24 24) u52 52),Z141⟩,⟨Z1110,(R Z5321 u90 90),Z1110,Z1110⟩,⟨(R Z2157 u46 46),(R Z5824 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6737 u24 24),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4971,(R Z7759 u28 28),(R Z464 u12 12)⟩,⟨Z1427,Z5418,Z1427,Z1427⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3384,Z6886,Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z5076 u84 84) u90 90),Z654,Z654⟩,⟨Z1723,Z5525,Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z6359 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z7096 u24 24),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),(R Z5201 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1936,(R Z5648 u117 117),Z1936,Z1936⟩,⟨(R u126 Z2816 126),(R (R Z6528 u24 24) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,Z7338,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z268,(R Z4904 u84 84),(R Z7625 u52 52),Z268⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5342 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u107 Z2230 107),(R (R Z5856 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6791 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4994,(R Z7799 u98 98),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u126 Z1535 126),Z5443,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6176,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R Z6915 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z699,(R Z5102 u84 84),Z699,Z699⟩,⟨(R u107 Z1799 107),Z5559,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2611 u98 98),(R Z6411 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3637,(R Z7146 u98 98),Z3637,Z3637⟩⟩,⟨⟨Z883,Z5227,Z883,Z883⟩,⟨(R Z1973 u98 98),(R (R Z5692 u63 63) u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2938 57),Z6576,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3825,(R Z7413 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7496,(R u65 Z22 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5267 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u56 Z2047 56),(R Z5743 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4937 u90 90),(R (R Z7696 u24 24) u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5369 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2270 107),(R Z5987 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3306 126),(R Z6843 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z591 76),Z5034,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1635,Z5481,Z1635,Z1635⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6252 u24 24),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,(R (R Z6990 u24 24) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z772,(R Z5132 u84 84),Z772,Z772⟩,⟨Z1861,(R (R Z5597 u63 63) u127 127),Z1861,Z1861⟩,⟨Z2694,Z6476,Z2694,Z2694⟩,⟨Z3707,(R Z7217 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4291 u90 90),Z7553,(R u1 Z45 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5301,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6690,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4956,(R Z7726 u24 24),(R u65 Z427 65)⟩,⟨Z1368,(R (R Z5399 u90 90) u117 117),Z1368,Z1368⟩,⟨(R u76 Z2287 76),Z6030,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨Z625,(R (R Z5056 u63 63) u127 127),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5510,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2505,(R Z6318 u98 98),Z2505,Z2505⟩,⟨Z3566,(R Z7042 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R Z5172 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1918 u103 103) u117 117),(R (R Z5631 u63 63) u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2772,(R Z6508 u24 24),Z2772,Z2772⟩,⟨Z3741,(R Z7263 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4669 u63 63) u127 127),(R Z7591 u28 28),Z164⟩,⟨Z1115,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨Z2175,(R Z5833 u117 117),Z2175,Z2175⟩,⟨Z3115,(R Z6756 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z477 76),Z4977,(R (R Z7764 u28 28) u52 52),(R u76 Z477 76)⟩,⟨Z1447,Z5423,Z1447,Z1447⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3390,(R Z6890 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1730,(R (R Z5531 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2560,Z6366,Z2560,Z2560⟩,⟨Z3611,Z7113,Z3611,Z3611⟩⟩,⟨⟨Z864,(R Z5206 u90 90),Z864,Z864⟩,⟨(R Z1948 u46 46),Z5658,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2826 56),(R (R Z6538 u28 28) u98 98),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3783,(R Z7362 u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z272,(R Z4908 u84 84),(R Z7639 u24 24),Z272⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5347 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u107 Z2236 107),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3197 126),(R Z6808 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z575 76),Z5000,(R Z7808 u98 98),(R u76 Z575 76)⟩,⟨(R u126 Z1546 126),(R Z5450 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2403,Z6188,Z2403,Z2403⟩,⟨Z3447,Z6928,Z3447,Z3447⟩⟩,⟨⟨Z703,(R Z5108 u84 84),Z703,Z703⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨Z2632,(R Z6420 u98 98),Z2632,Z2632⟩,⟨Z3645,Z7153,Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5243 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5703 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6592,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3829,(R (R Z7436 u24 24) u98 98),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z7449 u28 28),(R u1 Z6 1)⟩,⟨Z917,Z5250,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6604 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4915 u84 84),(R Z7663 u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1177 87),(R Z5353 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2241 107),Z5902,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z6825,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5011 u63 63) u127 127),(R Z7814 u98 98),(R u76 Z580 76)⟩,⟨Z1559,Z5458,Z1559,Z1559⟩,⟨(R (R Z2427 u43 43) u63 63),Z6208,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3458,(R Z6949 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R (R Z5571 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2646,Z6440,Z2646,Z2646⟩,⟨Z3663,Z7166,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3878,(R Z7517 u24 24),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,(R (R Z5276 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z2078 u72 72) u103 103),Z5761,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4942 u90 90),(R (R Z7707 u24 24) u98 98),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5998 u98 98),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3321,Z6851,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z596 76),Z5040,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1646,Z5489,Z1646,Z1646⟩,⟨Z2489,Z6268,Z2489,Z2489⟩,⟨Z3519,(R Z7000 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5144 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1868 u98 98),Z5606,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6492,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3715,(R Z7239 u24 24),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4313,(R Z7568 u28 28),(R u65 Z67 65)⟩,⟨Z1103,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6712 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,(R Z4962 u117 117),(R Z7736 u28 28),Z446⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨Z2313,Z6046,Z2313,Z2313⟩,⟨Z3372,Z6875,Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5067 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),Z5516,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6333,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7064,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5637 u63 63) u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6516 u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3756,Z7287,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4687,(R Z7596 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5333 u90 90),Z1123,Z1123⟩,⟨(R Z2188 u98 98),Z5841,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3120,Z6774,Z3120,Z3120⟩⟩,⟨⟨(R Z514 u12 12),Z4984,Z7778,(R Z514 u12 12)⟩,⟨Z1487,(R (R Z5430 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2377 126),(R Z6128 u24 24),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,Z6895,Z3420,Z3420⟩⟩,⟨⟨Z683,(R Z5088 u84 84),Z683,Z683⟩,⟨Z1738,Z5543,Z1738,Z1738⟩,⟨Z2585,Z6382,Z2585,Z2585⟩,⟨Z3617,(R Z7124 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z876,Z5215,Z876,Z876⟩,⟨Z1954,Z5670,Z1954,Z1954⟩,⟨(R u56 Z2881 56),(R Z6554 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3801,(R (R Z7375 u52 52) u98 98),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7463 u98 98),(R u1 Z13 1)⟩,⟨(R Z940 u23 23),(R (R Z5257 u63 63) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1997 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6616 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7683 u52 52),(R Z298 u69 69)⟩,⟨(R u57 Z1239 57),(R (R Z5359 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z5964,Z2256,Z2256⟩,⟨(R u126 Z3206 126),(R Z6832 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5017 u117 117),(R Z7828 u52 52),(R u76 Z584 76)⟩,⟨(R u87 Z1581 87),Z5465,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2459,(R Z6226 u52 52),Z2459,Z2459⟩,⟨Z3472,Z6966,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z5121 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z5577 u117 117),Z1836,Z1836⟩,⟨Z2659,Z6448,Z2659,Z2659⟩,⟨Z3675,(R Z7191 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4051 u84 84),(R Z7527 u28 28),(R u1 Z38 1)⟩,⟨(R Z1046 u23 23),(R (R Z5291 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2083,(R (R Z5767 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6668 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4947 u90 90),(R Z7717 u24 24),(R u1 Z398 1)⟩,⟨Z1352,(R Z5391 u90 90),Z1352,Z1352⟩,⟨Z2279,Z6011,Z2279,Z2279⟩,⟨Z3328,(R Z6857 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z603,Z5045,Z603,Z603⟩,⟨Z1653,(R Z5495 u117 117),Z1653,Z1653⟩,⟨Z2497,Z6292,Z2497,Z2497⟩,⟨Z3525,(R Z7007 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z796 76),(R Z5150 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1879,(R Z5613 u117 117),Z1879,Z1879⟩,⟨Z2723,(R (R Z6496 u24 24) u28 28),Z2723,Z2723⟩,⟨Z3729,(R Z7244 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4467 u63 63) u127 127),(R (R Z7580 u24 24) u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z5317 u90 90),Z1107,Z1107⟩,⟨Z2140,(R Z5819 u117 117),Z2140,Z2140⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨Z460,Z4967,(R Z7749 u28 28),Z460⟩,⟨Z1392,(R (R Z5413 u90 90) u117 117),Z1392,Z1392⟩,⟨(R Z2320 u46 46),(R Z6062 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,Z6880,Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5073 u84 84) u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z5521,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R Z6342 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,Z7078,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R Z5195 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1930,(R (R Z5642 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u62 Z2790 62),(R Z6524 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4707 u63 63) u127 127),Z7618,Z259⟩,⟨Z1127,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1127,Z1127⟩,⟨(R u107 Z2222 107),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6785 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4989,Z7791,(R Z519 u43 43)⟩,⟨Z1497,Z5436,Z1497,Z1497⟩,⟨(R u126 Z2386 126),Z6151,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R Z6899 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z693,(R Z5095 u84 84),Z693,Z693⟩,⟨(R Z1790 u43 43),(R Z5547 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2607 u98 98),(R Z6408 u24 24),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3632,Z7140,Z3632,Z3632⟩⟩,⟨⟨Z880,Z5220,Z880,Z880⟩,⟨Z1966,(R (R Z5686 u63 63) u127 127),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R Z6562 u28 28) u52 52),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,⟨Z3808,Z7392,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7475,(R u1 Z17 1)⟩,⟨(R u87 Z954 87),Z5263,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2041,(R Z5739 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z6626 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4931,(R (R Z7692 u24 24) u28 28),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),(R Z5365 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5980,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3210 126),(R Z6838 u24 24),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5030,(R Z7844 u52 52),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5469 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6240,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,(R Z6980 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z761,(R (R (R Z5126 u63 63) u84 84) u127 127),Z761,Z761⟩,⟨Z1852,(R (R Z5586 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2663,(R Z6464 u98 98),Z2663,Z2663⟩,⟨Z3691,Z7211,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4229,(R Z7541 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5297 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2100 57),Z5772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6680,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4953,(R Z7723 u24 24),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),(R Z6022 u52 52),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,(R (R Z6861 u52 52) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R Z5050 u63 63) u127 127),Z620,Z620⟩,⟨Z1657,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1657,Z1657⟩,⟨Z2502,(R Z6308 u24 24),Z2502,Z2502⟩,⟨Z3534,Z7027,Z3534,Z3534⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5165 u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1894,Z5626,Z1894,Z1894⟩,⟨Z2740,(R (R Z6504 u24 24) u98 98),Z2740,Z2740⟩,⟨Z3737,(R Z7253 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4585 u63 63) u127 127),(R Z7588 u28 28),Z160⟩,⟨Z1112,(R Z5322 u90 90),Z1112,Z1112⟩,⟨(R Z2159 u46 46),(R (R Z5827 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6743,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z466 u12 12),Z4972,(R Z7760 u28 28),(R Z466 u12 12)⟩,⟨(R u76 Z1430 76),Z5419,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6084,Z2334,Z2334⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z5077 u84 84) u90 90),Z657,Z657⟩,⟨Z1724,Z5526,Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6360 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z7097 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z854 65),(R Z5202 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6532 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3778,(R Z7349 u24 24),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4905 u84 84) u90 90),(R Z7628 u52 52),Z269⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5344 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u107 Z2232 107),(R Z5858 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3181 62),(R Z6795 u24 24),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4995,(R (R Z7801 u52 52) u98 98),(R u107 Z535 107)⟩,⟨(R u126 Z1536 126),Z5444,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6178,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6918,Z3443,Z3443⟩⟩,⟨⟨Z700,(R Z5103 u84 84),Z700,Z700⟩,⟨(R u107 Z1805 107),Z5560,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2612 u98 98),(R Z6412 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3641,(R Z7147 u98 98),Z3641,Z3641⟩⟩,⟨⟨Z884,(R Z5231 u117 117),Z884,Z884⟩,⟨Z1974,Z5696,Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3826,Z7418,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7504 u98 98),(R u65 Z23 65)⟩,⟨Z973,Z5270,Z973,Z973⟩,⟨(R u56 Z2049 56),(R (R Z5746 u63 63) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2959 121),Z6640,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4938 u90 90),(R (R Z7697 u24 24) u98 98),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5371 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2271 107),(R Z5988 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6844 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5035 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,Z5482,Z1637,Z1637⟩,⟨Z2482,(R Z6254 u28 28),Z2482,Z2482⟩,⟨Z3509,(R (R Z6993 u28 28) u98 98),Z3509,Z3509⟩⟩,⟨⟨Z773,(R (R (R Z5137 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨Z1862,Z5598,Z1862,Z1862⟩,⟨Z2695,Z6480,Z2695,Z2695⟩,⟨Z3708,Z7222,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4305 u90 90),Z7557,(R u65 Z62 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5302 u63 63) u127 127),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6692,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4958,(R Z7727 u24 24),(R u65 Z430 65)⟩,⟨Z1369,(R Z5401 u90 90),Z1369,Z1369⟩,⟨(R u76 Z2288 76),Z6032,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3353,(R Z6867 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R Z5057 u84 84) u90 90),Z631,Z631⟩,⟨(R u1 Z1666 1),Z5511,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2506,Z6324,Z2506,Z2506⟩,⟨Z3568,Z7044,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5632,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6512 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3750,(R Z7267 u98 98),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4671 u63 63) u127 127),(R Z7592 u28 28),(R Z165 u12 12)⟩,⟨Z1116,(R Z5327 u90 90),Z1116,Z1116⟩,⟨(R Z2183 u98 98),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3116,Z6757,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4978 u63 63) u127 127),(R Z7765 u28 28),(R u76 Z479 76)⟩,⟨Z1461,Z5424,Z1461,Z1461⟩,⟨Z2344,Z6108,Z2344,Z2344⟩,⟨Z3412,(R Z6891 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5082 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,Z5534,Z1734,Z1734⟩,⟨Z2579,Z6368,Z2579,Z2579⟩,⟨Z3613,(R (R Z7118 u24 24) u28 28),Z3613,Z3613⟩⟩,⟨⟨Z866,(R (R (R Z5207 u63 63) u90 90) u127 127),Z866,Z866⟩,⟨(R Z1949 u46 46),(R Z5659 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2828 56),(R Z6542 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3784,Z7366,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z290,(R Z4909 u84 84),(R (R Z7641 u24 24) u52 52),Z290⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5348 u90 90) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u107 Z2237 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3198 126),(R Z6810 u98 98),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5001 u63 63) u127 127),(R Z7809 u98 98),(R u76 Z576 76)⟩,⟨(R Z1547 u90 90),Z5452,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2405,(R Z6190 u24 24),Z2405,Z2405⟩,⟨Z3451,(R Z6930 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z704,(R Z5109 u84 84),Z704,Z704⟩,⟨Z1820,(R (R Z5565 u63 63) u127 127),Z1820,Z1820⟩,⟨(R Z2635 u52 52),Z6424,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,Z7158,Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z6594 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3830,(R Z7439 u24 24),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,Z7456,(R u1 Z7 1)⟩,⟨Z921,Z5251,Z921,Z921⟩,⟨(R u7 Z1993 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6608 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4916 u84 84),Z7674,(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1210 87),(R Z5355 u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2242,(R Z5923 u98 98),Z2242,Z2242⟩,⟨(R u126 Z3203 126),(R (R Z6829 u24 24) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5014,(R (R Z7817 u52 52) u98 98),(R u76 Z581 76)⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5460 u117 117),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u107 Z2428 107),Z6212,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,Z6954,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5573 u117 117),Z1829,Z1829⟩,⟨Z2647,(R Z6442 u52 52),Z2647,Z2647⟩,⟨Z3665,Z7179,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7518 u24 24),Z35⟩,⟨Z1030,Z5285,Z1030,Z1030⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5762,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2964 121),Z6656,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4944 u90 90),(R (R Z7708 u24 24) u98 98),Z387⟩,⟨(R Z1312 u28 28),(R Z5380 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2276 107),(R Z6000 u98 98),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,Z6852,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5041 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1649,(R Z5490 u117 117),Z1649,Z1649⟩,⟨Z2490,Z6272,Z2490,Z2490⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩,⟨⟨(R Z781 u12 12),(R Z5146 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1870 u98 98),(R (R Z5607 u63 63) u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6493 u24 24) u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3725,(R (R Z7240 u24 24) u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4365 u63 63) u127 127),Z7573,(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5312 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u121 Z2126 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6713,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z450,Z4964,(R Z7737 u28 28),Z450⟩,⟨Z1389,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1389,Z1389⟩,⟨(R Z2316 u46 46),Z6052,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z6876 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5069 u84 84) u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5517 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6334,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,Z7067,Z3579,Z3579⟩⟩,⟨⟨Z833,(R (R (R Z5186 u63 63) u84 84) u127 127),Z833,Z833⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6518 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,Z7303,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4689 u63 63) u127 127),Z7600,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z5334 u90 90),Z1124,Z1124⟩,⟨(R u107 Z2216 107),(R (R Z5842 u63 63) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3121,Z6775,Z3121,Z3121⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4985,Z7782,(R (R Z515 u12 12) u43 43)⟩,⟨Z1490,Z5431,Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z6130 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z6896,Z3422,Z3422⟩⟩,⟨⟨Z685,(R Z5090 u84 84),Z685,Z685⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R Z2586 u52 52),(R Z6394 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,(R (R Z7126 u24 24) u52 52),Z3618,Z3618⟩⟩,⟨⟨Z877,Z5216,Z877,Z877⟩,⟨Z1959,(R (R Z5671 u63 63) u127 127),Z1959,Z1959⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6555 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3803,Z7384,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7464 u98 98),(R u1 Z14 1)⟩,⟨Z941,Z5258,Z941,Z941⟩,⟨Z2030,(R Z5734 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6620 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4921 u90 90),Z7684,(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨(R u126 Z3207 126),(R Z6834 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z585 76),Z5019,Z7833,(R u76 Z585 76)⟩,⟨(R u87 Z1590 87),Z5466,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2461,(R Z6228 u52 52),Z2461,Z2461⟩,⟨Z3475,Z6967,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z723 7),(R Z5122 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1849,(R (R Z5580 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2660,(R Z6452 u24 24),Z2660,Z2660⟩,⟨Z3677,Z7198,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u63 63) u127 127),(R (R Z7529 u28 28) u52 52),(R u1 Z39 1)⟩,⟨(R Z1049 u23 23),Z5292,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6672,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4950 u90 90),(R Z7718 u24 24),(R u1 Z402 1)⟩,⟨Z1358,(R Z5392 u90 90),Z1358,Z1358⟩,⟨Z2280,Z6012,Z2280,Z2280⟩,⟨Z3333,(R Z6858 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z606,(R (R Z5046 u63 63) u127 127),Z606,Z606⟩,⟨Z1654,Z5497,Z1654,Z1654⟩,⟨Z2498,Z6294,Z2498,Z2498⟩,⟨Z3528,(R Z7009 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z797 76),(R Z5151 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2729,(R Z6500 u24 24),Z2729,Z2729⟩,⟨Z3732,(R (R Z7246 u24 24) u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4473,(R Z7581 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5319 u90 90),Z1108,Z1108⟩,⟨Z2145,Z5821,Z2145,Z2145⟩,⟨(R (R Z3092 u52 52) u64 64),Z6726,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4968,(R Z7750 u28 28),(R Z461 u12 12)⟩,⟨Z1393,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1393,Z1393⟩,⟨Z2325,Z6068,Z2325,Z2325⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨Z652,(R (R Z5074 u84 84) u90 90),Z652,Z652⟩,⟨(R Z1706 u98 98),Z5522,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2535 121),Z6348,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7084 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),(R Z5197 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5643 u117 117),Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R (R Z6526 u24 24) u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3763,Z7327,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z264,(R (R (R Z4719 u63 63) u117 117) u127 127),Z7623,Z264⟩,⟨Z1128,(R Z5340 u90 90),Z1128,Z1128⟩,⟨(R u107 Z2224 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6788,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4990 u63 63) u127 127),(R Z7792 u52 52),(R u76 Z522 76)⟩,⟨Z1498,Z5437,Z1498,Z1498⟩,⟨(R u126 Z2388 126),Z6168,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨Z695,(R Z5100 u84 84),Z695,Z695⟩,⟨(R Z1791 u43 43),Z5549,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2608,(R Z6409 u28 28),Z2608,Z2608⟩,⟨Z3633,Z7141,Z3633,Z3633⟩⟩,⟨⟨Z881,(R (R Z5221 u63 63) u127 127),Z881,Z881⟩,⟨(R Z1971 u98 98),(R Z5689 u117 117),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2935 57),(R Z6568 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3823,(R Z7393 u52 52),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7490 u24 24),(R u1 Z18 1)⟩,⟨Z958,(R Z5264 u117 117),Z958,Z958⟩,⟨(R u56 Z2042 56),Z5741,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2956 121),(R Z6628 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4933 u117 117),(R (R Z7693 u24 24) u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u12 12),Z5984,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3302 126),(R (R Z6840 u28 28) u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z589 76),Z5031,Z7845,(R u76 Z589 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6244,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,(R (R Z6982 u24 24) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z762,(R Z5127 u84 84),Z762,Z762⟩,⟨Z1853,Z5587,Z1853,Z1853⟩,⟨Z2664,Z6468,Z2664,Z2664⟩,⟨Z3692,Z7214,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R (R Z7544 u52 52) u98 98),(R u1 Z43 1)⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6682 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4954,(R Z7724 u24 24),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5397 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6024 u52 52),Z2285,Z2285⟩,⟨Z3341,(R Z6862 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨Z1658,(R (R Z5508 u63 63) u127 127),Z1658,Z1658⟩,⟨Z2503,(R Z6310 u28 28),Z2503,Z2503⟩,⟨Z3563,(R Z7032 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R Z5168 u84 84) u117 117),Z811,Z811⟩,⟨Z1897,(R Z5628 u117 117),Z1897,Z1897⟩,⟨Z2741,(R Z6506 u24 24),Z2741,Z2741⟩,⟨Z3738,Z7261,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4587 u63 63) u127 127),(R (R Z7589 u28 28) u98 98),(R Z162 u12 12)⟩,⟨Z1113,(R (R Z5323 u90 90) u117 117),Z1113,Z1113⟩,⟨(R Z2161 u46 46),(R Z5828 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3106,Z6744,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z467 76),Z4973,(R (R Z7761 u28 28) u52 52),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),Z5420,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,Z6092,Z2336,Z2336⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z5078 u84 84) u90 90),Z663,Z663⟩,⟨Z1726,Z5527,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7098,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),(R Z5203 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1943,(R (R Z5652 u63 63) u127 127),Z1943,Z1943⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6534 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3780,(R Z7357 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z270,(R Z4906 u84 84),(R Z7632 u52 52),Z270⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5345 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u107 Z2233 107),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6801,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4996,(R Z7803 u98 98),(R u76 Z573 76)⟩,⟨(R u126 Z1541 126),Z5446,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z6180,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩,⟨⟨Z701,(R Z5105 u84 84),Z701,Z701⟩,⟨(R (R Z1814 u67 67) u103 103),Z5561,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,⟨Z3642,(R Z7148 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R Z5234 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1975 u98 98),(R (R Z5697 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2940 57),Z6584,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3827,Z7430,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z7512 u24 24) u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5271,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2052,(R Z5748 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z6644,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4939 u90 90),(R Z7698 u24 24),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5990 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3317,(R (R Z6846 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),Z5036,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1638,(R Z5484 u117 117),Z1638,Z1638⟩,⟨Z2485,(R Z6256 u28 28),Z2485,Z2485⟩,⟨Z3512,(R Z6995 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z774,(R Z5138 u84 84),Z774,Z774⟩,⟨Z1863,Z5601,Z1863,Z1863⟩,⟨Z2700,Z6484,Z2700,Z2700⟩,⟨Z3710,(R Z7227 u24 24),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4307 u90 90),(R Z7559 u52 52),(R u65 Z63 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5303 u117 117),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6700,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4959,(R (R Z7728 u24 24) u52 52),(R u65 Z431 65)⟩,⟨Z1372,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2295,Z6036,Z2295,Z2295⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z5060 u84 84),Z632,Z632⟩,⟨(R u1 Z1668 1),Z5513,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6328,Z2507,Z2507⟩,⟨Z3569,Z7048,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z821 1),(R Z5178 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5633,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2777 62),(R Z6513 u24 24),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3752,(R (R Z7270 u52 52) u98 98),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4677 u117 117),(R Z7593 u28 28),(R u76 Z182 76)⟩,⟨Z1118,(R Z5328 u90 90),Z1118,Z1118⟩,⟨Z2185,(R (R Z5837 u63 63) u127 127),Z2185,Z2185⟩,⟨Z3117,Z6759,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z481 76),Z4979,(R Z7771 u98 98),(R u76 Z481 76)⟩,⟨(R Z1470 u30 30),Z5425,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5083 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1735,(R Z5538 u117 117),Z1735,Z1735⟩,⟨(R Z2581 u52 52),(R Z6370 u98 98),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,(R (R Z7120 u24 24) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z869,Z5210,Z869,Z869⟩,⟨(R Z1950 u46 46),Z5661,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2831 56),(R Z6548 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3786,Z7367,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z291,(R Z4911 u84 84),(R Z7647 u28 28),Z291⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5350 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u107 Z2238 107),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3199 126),Z6813,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z577 76),Z5006,(R (R Z7810 u52 52) u98 98),(R u76 Z577 76)⟩,⟨Z1553,(R (R Z5453 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R Z6192 u24 24),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,(R Z6936 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),(R Z5110 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R Z2637 u52 52),Z6428,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,Z7159,Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5246 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z6596 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3832,(R Z7440 u24 24),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38280 ok38280)
