import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 882809986475393086) (lf 57349)) (node (lf 2886000675) (lf 14630469686) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1008922871206674486) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007715) (lf 1130512369127571492) (lf 1007715) (lf 1007715))) (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199679471754) (lf 15301689444) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 116561655185492) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 1130512371275055172) (lf 2056381) (lf 2056381))) (node (node (lf 10805715085) (lf 13422911594) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1144039658134208552) (lf 3691421747) (lf 3691421747)) (node (lf 1126020317460381850) (lf 1103463281693196296) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277077) (lf 666609716570521612) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462601) (lf 9371783742546483036184) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117039) (lf 1116998268757737524) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577781959) (lf 1130534358286712852) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 6494019610548032061466) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 1144050653250650166) (lf 15503777987) (lf 15503777987)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 24740152582149) (lf 9060122664) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915728511141) (lf 1026915279751708712) (lf 103915728511141) (lf 103915728511141)) (node (lf 12470404363979179180050) (lf 8486457149184428113996) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17114783983) (lf 6051198663690790535176) (lf 17114783983) (lf 17114783983))) (node (node (lf 14161191059) (lf 1144040758250029158) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 918828887084285996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2089179) (lf 1103486371437723656) (lf 2089179) (lf 2089179)) (node (lf 3277089) (lf 6051207677487115059220) (lf 3277089) (lf 3277089))) (node (node (lf 10404369013426501148682) (lf 1143997876692402200) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421857) (lf 981901273039798324) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030211084363) (lf 1130514567211335702) (lf 61030211084363) (lf 61030211084363)) (node (lf 3211601) (lf 6272640672762163413028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 1026904286984699928) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546787) (lf 15302459492) (lf 30239321546787) (lf 30239321546787)) (node (lf 113813212455107) (lf 9371864826031473524794) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 138000118513706) (lf 8121147495) (lf 8121147495))) (node (node (lf 647175) (lf 116557292929076) (lf 647175) (lf 647175)) (node (lf 3154468903) (lf 126450682740776) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 8412724220483030745172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 720650713075810312) (lf 3195139) (lf 3195139))) (node (node (lf 954846693886673028) (lf 126454038577176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 7822338316140471222316) (lf 105016045559979) (lf 105016045559979)) (node (lf 106993846205060452603936802) (lf 1103472078054785036) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3440941) (lf 7305649324896429572116) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 11543150636) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 139646433312820) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315497005) (lf 1130514567479771162) (lf 7315497005) (lf 7315497005)) (node (lf 3473755) (lf 855785095276511268) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 126458065109076) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315496973) (lf 109964048547904) (lf 7315496973) (lf 7315496973)) (node (lf 16712130745) (lf 134703463465030) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433759) (lf 7113981963) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1026943867457142880) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 101164197281800) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 837753097467363352) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 1144008871808679980) (lf 12953559213) (lf 12953559213)) (node (lf 15369789637) (lf 1103512759985618956) (lf 15369789637) (lf 15369789637)) (node (lf 3473719) (lf 6272631657866327261206) (lf 3473719) (lf 3473719))) (node (node (lf 87046201075363972919787536) (lf 12885426228) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 112163608428598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718439) (lf 1130514567882424352) (lf 17114718439) (lf 17114718439)) (node (lf 3359083) (lf 1071957877524906022) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 868406) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1035947767908483126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 679987) (lf 1103512761596231716) (lf 679987) (lf 679987))) (node (node (lf 900803497552822404) (lf 15301959780) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 24741897609229) (lf 136354877866086) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 1117012567778066522) (lf 1695943) (lf 1695943)) (node (lf 2007277) (lf 1130534361507938372) (lf 2007277) (lf 2007277))) (node (node (lf 11879587985) (lf 1117004866834595916) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 837764092583641132) (lf 12550824099) (lf 12550824099)) (node (lf 6510321749) (lf 1130488177992351752) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 1008916277895102488) (lf 101715631349897) (lf 101715631349897)) (node (lf 864796144299262110) (lf 119860189937716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892581) (lf 1130493676490096662) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 855768597501820954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 1138695) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 864793390150582330) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 137999850078246) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 116557292929064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 102258474123304) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099734106302) (lf 7010429355525432049672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 7084387488397454164012) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465285836958) (lf 1130514566271811592) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3227943) (lf 7010438369321756573716) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 12482723880) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744801) (lf 116555346772020) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076604459) (lf 1130491477735243802) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342673) (lf 7305658340891777351716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 1105960) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 17047289982) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 9150566947541339553850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 1103486374122078256) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 126452897726516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1026922976333217832) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497220) (lf 8486529211176512684116) (lf 134154714497220) (lf 134154714497220)) (node (lf 3285391) (lf 738665111585325064) (lf 3285391) (lf 3285391))) (node (node (lf 116558434312324) (lf 774702701744554008) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399583387) (lf 9371864818334892130348) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504007363) (lf 1103475376589717516) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 828753600833699860) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 13423181868) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 918836583665713206) (lf 5570601027) (lf 5570601027)) (node (lf 15906676941) (lf 1130493677161185312) (lf 15906676941) (lf 15906676941)) (node (lf 3490145) (lf 1071957877390688292) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 123159932829786) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 9150566950839874437184) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040507) (lf 16443179096) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 981886982677020730) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1008922871206674472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549304248956297240) (lf 1117018059967381604) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 1008889885857579032) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956091) (lf 125351036895284) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 1103472078591655956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 747680007421476886) (lf 3440955) (lf 3440955))) (node (node (lf 123705863905425) (lf 14630469684) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953868503918561476612) (lf 125357748158518) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114718383) (lf 1103473179177041956) (lf 17114718383) (lf 17114718383)) (node (lf 3162479) (lf 101166478983210) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 13423296570) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1035953265466703926) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 1103478676869480486) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 868363) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 139654620758136) (lf 59926403915789) (lf 59926403915789)) (node (lf 184723188580368) (lf 1117015866312949856) (lf 184723188580368) (lf 184723188580368)) (node (lf 2089087) (lf 134703731114058) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 1008900880973856812) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114603739) (lf 1130493675550572552) (lf 17114603739) (lf 17114603739)) (node (lf 3162395) (lf 7453223273088327909388) (lf 3162395) (lf 3162395))) (node (node (lf 828746454143238280) (lf 8412670144302153367576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019871287591070) (lf 139651399532596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892553) (lf 1103478675795738646) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 7305658338692754096160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 83571943735320) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 126456722931776) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 1008916280176803898) (lf 58829174317131) (lf 58829174317131)) (node (lf 958565) (lf 134702523826218) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 125353654517800) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 116553870114856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1026932872340865100) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 666607517547266056) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 8412553061706957799468) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401323098144) (lf 666609718516678668) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457321) (lf 6051252713483388846100) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539877081226) (lf 14227767336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1144034160575987764) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288167125515646877738) (lf 1130496975293464602) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 9371972912422530613306) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783975) (lf 1103492971191943216) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 13422878774) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 954868679756480552) (lf 12819243183) (lf 12819243183)) (node (lf 1728711) (lf 1035944469642133588) (lf 1728711) (lf 1728711)) (node (lf 3449251) (lf 747672310840082440) (lf 3449251) (lf 3449251))) (node (node (lf 10256524826167014998022) (lf 954846689523728408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816351084699) (lf 954857686116761644) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162520101) (lf 134702523580428) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797))) (node (node (lf 1302679) (lf 123156845821996) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 102261695397942) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 1103478676466827296) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391845) (lf 7305703377987562766374) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 1638539) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1116998268758081600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089211) (lf 138004682702958) (lf 2089211) (lf 2089211))) (node (node (lf 139277) (lf 1008911876090232839) (lf 139277) (lf 139277)) (node (lf 11879702701) (lf 1117009263874179112) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 137999045009434) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 1143997876691959832) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 139646432886836) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219110) (lf 101165002874900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244351) (lf 855785094336987158) (lf 3244351) (lf 3244351))) (node (node (lf 1008894837821472912) (lf 868404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 139651399532598) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958065) (lf 1103478676735262756) (lf 1958065) (lf 1958065)) (node (lf 3309935) (lf 1071957878195994672) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 126450951569462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 864785690750451752) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 136352864600170) (lf 1728595) (lf 1728595)) (node (lf 1720444884832141374) (lf 138004682096728) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5570256915) (lf 1035953267681312868) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680295) (lf 1116987273641361452) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843359) (lf 1103478674856214536) (lf 1843359) (lf 1843359)) (node (lf 3293467) (lf 882806691430170636) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 8412724187497681911832) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 1026932871938015284) (lf 175926223028272) (lf 175926223028272)) (node (lf 16711983305) (lf 1130507970141470742) (lf 16711983305) (lf 16711983305)) (node (lf 3195211) (lf 855785095008075808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 864774695634010119) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 13691846732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 8412634134196832010298) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 1026915282100977708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 139646432870440) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 9371981929517390020684) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105569) (lf 828744803935240200) (lf 2105569) (lf 2105569))) (node (node (lf 10182981059645284720658) (lf 116558433779736) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11585104751532957909034) (lf 1008916279237279788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 1103466580496564236) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 6125057704176870785044) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 15435874344) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1117018059967332404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742797) (lf 1130507970409906202) (lf 7315742797) (lf 7315742797)) (node (lf 3342681) (lf 7010555471708161441828) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 442375) (lf 11074117765) (lf 11074117765)) (node (lf 126455515504774) (lf 139651667968076) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710789) (lf 1144016568390074426) (lf 59928551710789) (lf 59928551710789)) (node (lf 1693419988264583256) (lf 1130534360165761072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 123154362794038) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 1630359) (lf 1026940568922259546) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 792708307113869320) (lf 3178761) (lf 3178761))) (node (node (lf 10268893331) (lf 774702702281457688) (lf 10268893331) (lf 10268893331)) (node (lf 9224218816401005428890) (lf 9371972904725949218860) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382426148) (lf 1130512367516958732) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522869) (lf 855765298966937620) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293657) (lf 136350985551916) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1026926274868150326) (lf 14161600707) (lf 14161600707)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79790579942186610048679940) (lf 14227767307) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 15033253984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647239) (lf 1117004871196672076) (lf 647239) (lf 647239)) (node (lf 893021) (lf 1130514569895690302) (lf 893021) (lf 893021))) (node (node (lf 3288604689) (lf 119860190306394) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1026943867054456872) (lf 11879686289) (lf 11879686289)) (node (lf 104576584816600607743361050) (lf 134703328747588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 83569997692952) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608856825886) (lf 1144016568389681204) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007335) (lf 1103489670777962516) (lf 15504007335) (lf 15504007335)) (node (lf 3408193) (lf 6272631660065350516762) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453030032) (lf 12885426230) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840344261) (lf 1035940071326974006) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007735) (lf 1103486373316771876) (lf 1007735) (lf 1007735)) (node (lf 3391859) (lf 104465953390654) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 891817185730150462) (lf 90117)) (node (lf 3422871587) (lf 15033172022) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 1026937269984591926) (lf 117111747289221) (lf 117111747289221)) (node (lf 1007667) (lf 1103492970386636836) (lf 1007667) (lf 1007667))) (node (node (lf 684626317392527492) (lf 15033171979) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1117009269243183188) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 1103492972534120516) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 136352864723064) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 136347495776296) (lf 3959857203) (lf 3959857203)) (node (lf 6510321755) (lf 1130484879457419272) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 8781316788803793485836) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 7822284261949826400280) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117023) (lf 1144019866924613684) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 1130488178931875862) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7010528444612839030810) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 8043645209526441345082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056371) (lf 1103492970520854566) (lf 2056371) (lf 2056371))) (node (node (lf 42334217707533) (lf 9328558120) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 954875278302806092) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 6124985639985762959368) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 136348770959466) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 954857684640120876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794207) (lf 1130507969201946632) (lf 1794207) (lf 1794207)) (node (lf 3195173) (lf 6124994653782087483412) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 11543085096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930565173291) (lf 134700241453078) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244369) (lf 6494001601647080685604) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 1035911486239457304) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 15436677222) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 8412670162993851039802) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 1130534359763107882) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 119855827861556) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 136347495350312) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 8486511196778003169364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 6125057697579801018376) (lf 3227907) (lf 3227907))) (node (node (lf 116558434312338) (lf 10201415704) (lf 116558434312338) (lf 116558434312338)) (node (lf 105016045559963) (lf 8412634126500250615852) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 738671708655091732) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 11543167020) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1144050653250650164) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 137999044771866) (lf 1941733) (lf 1941733)) (node (lf 3490139) (lf 891813892295540772) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 12482723851) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 14227947604) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 1117002671636545600) (lf 59928551661581) (lf 59928551661581)) (node (lf 17249018041) (lf 138001998348358) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695903) (lf 136348502523958) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 9150612004428334268512) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 1071957875511640072) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 109961363750936) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565801365676) (lf 13422215220) (lf 105565801365676) (lf 105565801365676)) (node (lf 15369789605) (lf 1130534357749841932) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 6493992586751244533782) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 1638452) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 116561655005238) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 134700912541728) (lf 16040911055) (lf 16040911055)) (node (lf 3391851) (lf 7305793449980110340134) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 16643981366) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1026943867054456886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 111830139851395718072385586) (lf 1130534359360454692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900803498022609030) (lf 15435874311) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964965) (lf 139653412798566) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 1144034165542338650) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 1130514570432561222) (lf 2007229) (lf 2007229))) (node (node (lf 792721505079361672) (lf 1117004867103031372) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824083) (lf 864785690750517292) (lf 12550824083) (lf 12550824083)) (node (lf 6510321741) (lf 1103469878763061256) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 6493974566855176880140) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 109961364193304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1144019871287689390) (lf 123158724870196) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16711999717) (lf 1103473178237517846) (lf 16711999717) (lf 16711999717)) (node (lf 3162439) (lf 6272631663363885400096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 9060024331) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 119859653066816) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495625) (lf 9150449853951027707962) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 1130534359494672422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 116557561364520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 105557411659816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794259) (lf 9371927886321861476428) (lf 1794259) (lf 1794259)) (node (lf 17249067257) (lf 7231790284410349322248) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 900822191598682156) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 134699301928968) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 675621313871790100) (lf 3260711) (lf 3260711))) (node (node (lf 837756402512576650) (lf 12885426216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557171377) (lf 1117009263874179124) (lf 106115557171377) (lf 106115557171377)) (node (lf 58830516477995) (lf 1103472078994309146) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277139) (lf 7453232293481722200100) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 327691) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 116561923440716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 9371927876426256826426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114800375) (lf 1130507971886301232) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 136348502523956) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 102261695397928) (lf 7449600047) (lf 7449600047)) (node (lf 134154714497172) (lf 1026937270387376212) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293443) (lf 828753600028393480) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 83566373699608) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8265096202707324796972) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 7231871355800711905300) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 112161729380396) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 981886979388424246) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 1103473178908606496) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 7453340379872779288612) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 12885426187) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 125358956118106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049668) (lf 9371927879724791709760) (lf 129756131049668) (lf 129756131049668)) (node (lf 1007723) (lf 12349038680) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 102261695397895) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1026937269984591912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1144039658134257764) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 1026904284635496472) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 126450682740788) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 1103473178103300116) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7231916392896497319958) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454617) (lf 15033172020) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953940561512599404548) (lf 126457259802678) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1144045712428351662) (lf 1130494776941264932) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3211631) (lf 855785096081817648) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 112162668904506) (lf 15235080355) (lf 15235080355)) (node (lf 1468216364241534982) (lf 125351439925302) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 94561490010152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256589733904) (lf 1144037464077221984) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 69826975227967) (lf 138002265997386) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5570207763) (lf 119856096428122) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460461703188) (lf 1026915279751774252) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101288607) (lf 1103473177297993736) (lf 15101288607) (lf 15101288607)) (node (lf 3195163) (lf 828753600296828940) (lf 3195163) (lf 3195163))) (node (node (lf 828750302635278472) (lf 8486457120597125791768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019321196232862) (lf 954875276826345524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16711999689) (lf 1130500273559961622) (lf 16711999689) (lf 16711999689)) (node (lf 3293511) (lf 7231916398394055458848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 83571943833624) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 12885770304) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829040083011) (lf 109963645894714) (lf 58829040083011) (lf 58829040083011)) (node (lf 958549) (lf 138001058709546) (lf 958549) (lf 958549))) (node (node (lf 112711552835717) (lf 126450682626059) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 123151745187880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 5903633718300100444168) (lf 2105593) (lf 2105593))) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 837764095804915756) (lf 1531963) (lf 1531963)) (node (lf 17181712544) (lf 1103463281961631756) (lf 17181712544) (lf 17181712544)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 14630469672) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1026943867054456884) (lf 141300197695665) (lf 141300197695665)) (node (lf 109412288176132714901618730) (lf 1130500273828397082) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3178841) (lf 7010528450110397169700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 1105972) (lf 11074084997) (lf 11074084997)) (node (lf 95668720124038) (lf 126457528238156) (lf 95668720124038) (lf 95668720124038)) (node (lf 1679437) (lf 1035930175990972474) (lf 1679437) (lf 1679437)) (node (lf 2089207) (lf 1130514568956166192) (lf 2089207) (lf 2089207))) (node (node (lf 1695889) (lf 112159246352438) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1026926274868150312) (lf 16040468655) (lf 16040468655)) (node (lf 1728663) (lf 9371981933915436531796) (lf 1728663) (lf 1728663)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 1026904284635398168) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227824150620029098) (lf 8412724198492798189612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 55531981545509) (lf 1130507969470382092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424565) (lf 792714904183635988) (lf 3424565) (lf 3424565))) (node (node (lf 1564831) (lf 125355869110316) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 1116994970222805046) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 1130500274231050272) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424613) (lf 7453277330577507614758) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 13690830859) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 139652607492186) (lf 96218878664867) (lf 96218878664867)) (node (lf 129756131000460) (lf 1144019866924957760) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056411) (lf 1130511271360757822) (lf 2056411) (lf 2056411))) (node (node (lf 2214731785) (lf 112163608428551) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1144030862041055272) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 138000118751274) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233353) (lf 837753097467379736) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 954865381221548084) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012120989734) (lf 138001058529300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277119) (lf 101165136805910) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453079192) (lf 16643981364) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311491) (lf 954875276826345526) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941681) (lf 1130500274499485732) (lf 1941681) (lf 1941681)) (node (lf 3342703) (lf 855780692129726512) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 1144040757645852726) (lf 13490512067) (lf 13490512067)) (node (lf 2023635) (lf 1103486373450989606) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 17046757502) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 918828887084204072) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 139651399532650) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884832075838) (lf 5460866824533992112136) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1144008871808237612) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603727) (lf 1130500272620437512) (lf 17114603727) (lf 17114603727)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 8486511163792654336024) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 112157300195380) (lf 175926223028256) (lf 175926223028256)) (node (lf 2040009) (lf 1103489670912180246) (lf 2040009) (lf 2040009)) (node (lf 3244363) (lf 909828290536620064) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 109961364430872) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 14228717652) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 1103492970789290026) (lf 2007253) (lf 2007253))) (node (node (lf 918828891447050372) (lf 9060139060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719399) (lf 116553870131240) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 1117004865827848268) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105537) (lf 7010438362724686807048) (lf 2105537) (lf 2105537))) (node (node (lf 117108257235091) (lf 119856968712216) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 1026930677746794540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 6272631656766815633428) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 868392) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1144039658134208564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742765) (lf 1130511268944838682) (lf 7315742765) (lf 7315742765)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1105974) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 9372062984415078187066) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161204) (lf 134702926594110) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302663) (lf 125353386082358) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1144019866924613672) (lf 12819226791) (lf 12819226791)) (node (lf 2023575) (lf 9150612001129799385178) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 855785093397463048) (lf 3211529) (lf 3211529))) (node (node (lf 10671562903) (lf 6862963498122637312024) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 1035922479409578028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604253569890156580) (lf 1103492968776024076) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359031) (lf 6272586621870053474326) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293649) (lf 139649520484396) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1035933474257109046) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 1130507970812559392) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359079) (lf 891813892429758502) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9739988966106397196292) (lf 14228217940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 136354475212896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 909391) (lf 1144026468960944204) (lf 909391) (lf 909391)) (node (lf 1711434936395595868) (lf 134702925807678) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 270353) (lf 123158725189728) (lf 270353) (lf 270353)) (node (lf 12953460881) (lf 123152416636968) (lf 12953460881) (lf 12953460881)) (node (lf 14698569931) (lf 138004682154094) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462613) (lf 1143997876691976216) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251522628260181950494) (lf 954868679756480564) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577847527) (lf 1130512368053829652) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 6493992588950267789338) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 1638454) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 112157300195382) (lf 112713432342661) (lf 112713432342661)) (node (lf 974947) (lf 1130507971080994852) (lf 974947) (lf 974947)) (node (lf 3424627) (lf 909834889216999492) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 1071961172301512766) (lf 155653)) (node (lf 3422904355) (lf 15301640246) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311429) (lf 1035944469373550646) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 7379382255801213173892) (lf 15033524320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 139653278580836) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 1144030867007455316) (lf 1695947) (lf 1695947)) (node (lf 2105581) (lf 1130514570298343492) (lf 2105581) (lf 2105581))) (node (node (lf 10805715081) (lf 139651399606398) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 1144050653250650152) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 1103464381204840456) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 6493929530858903093260) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 9371810764144247308312) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551866543) (lf 112163608428596) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 1130491477466808342) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 7453250302382673575962) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 29139809902597) (lf 13423345728) (lf 29139809902597) (lf 29139809902597)) (node (lf 13490512069) (lf 8412580091001303466042) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 1130514568285077542) (lf 1859795) (lf 1859795))) (node (node (lf 42334217674757) (lf 3624206347) (lf 42334217674757) (lf 42334217674757)) (node (lf 103915728511117) (lf 1144008871808172072) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 17114783935) (lf 6493920521460625080328) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013723795) (lf 1144050653854679160) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184537) (lf 1026915279751790636) (lf 136902151184537) (lf 136902151184537)) (node (lf 2089167) (lf 1103489669972656136) (lf 2089167) (lf 2089167)) (node (lf 3227941) (lf 6493929535256949604372) (lf 3227941) (lf 3227941))) (node (node (lf 102815008776339) (lf 426024) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389089) (lf 1026937269984591924) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930564976683) (lf 137998776336406) (lf 59930564976683) (lf 59930564976683)) (node (lf 3260753) (lf 828753601907441700) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 1638506) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 8486484160886587736122) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 134702523875376) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 125353386082356) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 954865381221548072) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 9150593983432754987092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3252619) (lf 828752500516749320) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 136349643374616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 918828889097732140) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369789635) (lf 1103473177566429196) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8781388850795878055956) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 102266124582956) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 864793387331960886) (lf 4765294659) (lf 4765294659)) (node (lf 1941709) (lf 1130534358689366042) (lf 1941709) (lf 1941709)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 12483387450) (lf 188423) (lf 188423)) (node (lf 1333091880732491784) (lf 136353669906516) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871749) (lf 9150503900445091135552) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410315284664) (lf 134703731900490) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695919) (lf 918836587893719098) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 112157300195368) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 855758701897170952) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 954846689523826712) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 116553870131252) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1103464382010146836) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 828752501456273430) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454623) (lf 13690830900) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 119860189937718) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911023) (lf 137999447425056) (lf 16040911023) (lf 16040911023)) (node (lf 3441003) (lf 1071947978161979430) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 17046683702) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1035951066443415606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023669) (lf 1103475378334548006) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 16643981418) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 1026943873765376096) (lf 1958095) (lf 1958095)) (node (lf 1941693) (lf 134703462678598) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 102266595197074) (lf 918828887084269612) (lf 102266595197074) (lf 102266595197074)) (node (lf 6241820749) (lf 1130491476527284232) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 6272631652368769122316) (lf 3326231) (lf 3326231))) (node (node (lf 720660063086346376) (lf 1117002668952191000) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019871287689374) (lf 126457259802676) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504023753) (lf 1130494776001740822) (lf 15504023753) (lf 15504023753)) (node (lf 3211591) (lf 828752502127362080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 10201653272) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514207752328) (lf 954873084648259642) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007157) (lf 1103478677137915946) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270329483268) (lf 123154362794024) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 13422198824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1008918473831350348) (lf 1728707) (lf 1728707)) (node (lf 2105599) (lf 7305577260705321746440) (lf 2105599) (lf 2105599))) (node (node (lf 7748434236364146507923) (lf 10200973336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 7527109346167288709164) (lf 16644513944) (lf 16644513944)) (node (lf 53332555800609) (lf 137997836812296) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 7010456383720266088468) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 1638440) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171361) (lf 1144030862041055284) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261609034) (lf 1130493676758532122) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391829) (lf 747687704002871332) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 1138728) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 119860458373196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982156300426) (lf 1026922976736215098) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130791) (lf 1103489672657010736) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 102258474139655) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1116994970222805032) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 9150611997831264501844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 83566507917336) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 1035953273856082082) (lf 1103478675124649996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 7305658332095684329492) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 6644392003) (lf 1026922976333217846) (lf 6644392003) (lf 6644392003)) (node (lf 15906480301) (lf 1130494776672829472) (lf 15906480301) (lf 15906480301)) (node (lf 3309923) (lf 828755801064947750) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1237127) (lf 12886040640) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 126458467762266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 1026926275271098432) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007707) (lf 16845832280) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 102263910383674) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 1035944469373550632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 9372063007504822370404) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 5903624713299868942348) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 1035911484024455192) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 7113982004) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 7305703369191469744150) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454609) (lf 15301640244) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342723) (lf 13422641206) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958125) (lf 1103475378200330276) (lf 1958125) (lf 1958125)) (node (lf 3244399) (lf 909828291610361904) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1117018059967332406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007219) (lf 134702523793446) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 94561624227880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 184724396556304) (lf 125357748207716) (lf 184724396556304) (lf 184724396556304)) (node (lf 1720444884832141422) (lf 1130534361910591562) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127763) (lf 1117012563684425818) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1035922479140732972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843407) (lf 1130494775062216712) (lf 1843407) (lf 1843407)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 828750302635262088) (lf 954846691000483864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581121) (lf 981896874993221684) (lf 1581121) (lf 1581121)) (node (lf 2040037) (lf 134702523662358) (lf 2040037) (lf 2040037)) (node (lf 3342663) (lf 7305703374689027883040) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 83571943850008) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 136352327729216) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1117002671233892410) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 1130507971483648042) (lf 958517) (lf 958517))) (node (node (lf 774698310208405636) (lf 94567060111404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 125351036878888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 9371972922318135263308) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 6124994647185017716744) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122309) (lf 13423018008) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115739) (lf 8412580083304722071596) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 15033172008) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1117015860944044084) (lf 141300197630113) (lf 141300197630113)) (node (lf 1941613) (lf 134702523695130) (lf 1941613) (lf 1941613)) (node (lf 3227993) (lf 7453250307880231714852) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 425995) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 13691076684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996997) (lf 9371981919621785370682) (lf 5167996997) (lf 5167996997)) (node (lf 2023655) (lf 134701986283568) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 112159514787894) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1035933474257109032) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 1144030862041235540) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 828759097586614280) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856673923078) (lf 1116976278524985368) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9224227824150620029082) (lf 1026915280154820652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162274341) (lf 1103489670241091596) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 891813891221798932) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1144016568389681206) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324303) (lf 134702523744288) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457381) (lf 792724799788285990) (lf 3457381) (lf 3457381)))) (node (node (node (lf 22541129293829) (lf 13691347020) (lf 22541129293829) (lf 22541129293829)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 1130512370872401982) (lf 2056379) (lf 2056379))) (node (node (lf 3288473609) (lf 112163608911948) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 119853881704488) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696388745191374922) (lf 138000521404464) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421454868) (lf 864774695634255896) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216672799) (lf 1026922976333217844) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911075) (lf 1103486372243030036) (lf 16040911075) (lf 16040911075)) (node (lf 3350935) (lf 855766398478565398) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 17046683700) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182403) (lf 1008918473160097846) (lf 125908377182403) (lf 125908377182403)) (node (lf 2105521) (lf 134702523777060) (lf 2105521) (lf 2105521)) (node (lf 3482023) (lf 1071953475720118320) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893181639) (lf 136347495776310) (lf 13893181639) (lf 13893181639)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 17046683659) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 954857684640038952) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933443) (lf 1144050658216755320) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 5534689829625983565832) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161703) (lf 837764092583657516) (lf 65425170161703) (lf 65425170161703)) (node (lf 17114603679) (lf 134702523547656) (lf 17114603679) (lf 17114603679)) (node (lf 3211553) (lf 855760900920426508) (lf 3211553) (lf 3211553))) (node (node (lf 10404224882845061103626) (lf 9371954879332323426328) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 1117004865827602484) (lf 175926222913568) (lf 175926222913568)) (node (lf 136354878750920) (lf 1130512368188047382) (lf 136354878750920) (lf 136354878750920)) (node (lf 3293515) (lf 101165807894560) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 14631370842) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 918836585679126586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 1130514568553513002) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 13422878772) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 123151745204264) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 9150566961834990714964) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 675614716802023432) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 109962706370604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913024067) (lf 1103469879031496716) (lf 6913024067) (lf 6913024067)) (node (lf 3326251) (lf 6493992585651732906004) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 126450951569460) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7315693645) (lf 1130512368456482842) (lf 7315693645) (lf 7315693645)) (node (lf 3391835) (lf 7453277329477995986980) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 442379) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315497029) (lf 954873085050912832) (lf 7315497029) (lf 7315497029)) (node (lf 1693419988264583256) (lf 138001461477438) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 125351036895243) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 136352864600104) (lf 16040452263) (lf 16040452263)) (node (lf 135254024700054) (lf 1035947768177016922) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 8412490000317058220056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559227) (lf 9150620983040286703660) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076771388835266596) (lf 1130514566540247052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 828750302432985110) (lf 3408183) (lf 3408183))) (node (node (lf 10625612834976808763408) (lf 442420) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161633475) (lf 105560230330422) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538449985582) (lf 1103489671583268896) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408231) (lf 909828290939273254) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740061023700435124228) (lf 14630469643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654346) (lf 139653010145376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 1008922878186094676) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 138001460691006) (lf 2105595) (lf 2105595))) (node (node (lf 401425) (lf 125357748445284) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569883) (lf 1103458883646619656) (lf 14698569883) (lf 14698569883)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 7084387477402337886232) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405487) (lf 1026926274868150324) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911047) (lf 1130514567077117972) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 6272640667264605274138) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 13690830902) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1117004865827602486) (lf 125908377215173) (lf 125908377215173)) (node (lf 974931) (lf 1103489671851704356) (lf 974931) (lf 974931)) (node (lf 3473779) (lf 111063023157322) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 15435874358) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 116555346772022) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 134701180977188) (lf 811059) (lf 811059))) (node (node (lf 900799099506311300) (lf 15301640203) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 15435907174) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1026940575230492762) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 134703328460868) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 1035940073541779532) (lf 11879456905) (lf 11879456905)) (node (lf 3959840787) (lf 94561624293420) (lf 3959840787) (lf 3959840787)) (node (lf 6241869901) (lf 1130485978969063432) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 6051225687487578062860) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 954873082366558232) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866527) (lf 116561655005236) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 1103472078725873686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 101165405241370) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 112163071557696) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514274869385) (lf 8486367067296275890234) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 134701315194918) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 13422878760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 3624304680) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 17114718399) (lf 828743704423596040) (lf 17114718399) (lf 17114718399))) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 14161207443) (lf 14161207443)) (node (lf 12886417560) (lf 1116987273641377836) (lf 12886417560) (lf 12886417560)) (node (lf 2089119) (lf 1130512367248523272) (lf 2089119) (lf 2089119)) (node (lf 3162407) (lf 828744804740546580) (lf 3162407) (lf 3162407))) (node (node (lf 120409073901723) (lf 442408) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 1035944469373550644) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801099) (lf 1130534358420930582) (lf 61030076801099) (lf 61030076801099)) (node (lf 3293521) (lf 7231871364596804927524) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 1143997877296545816) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 16644636792) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300482) (lf 981886980462428218) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523800631) (lf 138001058758704) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 125353654517812) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 981886979388424232) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 9371954912317672259668) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 139648178307096) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 9150503889449974857772) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369789603) (lf 1130494775330652172) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 6494001592850987663380) (lf 3211569) (lf 3211569))) (node (node (lf 1319071) (lf 105564659515436) (lf 1319071) (lf 1319071)) (node (lf 5033730115) (lf 109963645501494) (lf 5033730115) (lf 5033730115)) (node (lf 1941677) (lf 1103472079396962336) (lf 1941677) (lf 1941677)) (node (lf 3440993) (lf 101166076330020) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8412670166292385923136) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056315) (lf 138002266783818) (lf 2056315) (lf 2056315))) (node (node (lf 7600842271574581133446) (lf 954865384912748602) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1117004865827602472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549291054346960920) (lf 9150621013826612281444) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3195149) (lf 1071931485487562760) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 981868287690702872) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 123151745204276) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 1103469879568367636) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 828753600967917590) (lf 3391803) (lf 3391803))) (node (node (lf 106113677861009) (lf 14227767348) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 123158724870198) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718415) (lf 1130534359092019232) (lf 17114718415) (lf 17114718415)) (node (lf 3457387) (lf 828759099868315690) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1117015860944044086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056437) (lf 1130496976098770982) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 15436177510) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 17046683754) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256589733904) (lf 123158724952160) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1153058959936815292) (lf 1130534361642156102) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 954857684640104492) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843419) (lf 1103472077786349576) (lf 1843419) (lf 1843419)) (node (lf 3522841) (lf 7010501415318493364236) (lf 3522841) (lf 3522841))) (node (node (lf 828750302635278484) (lf 1144024266716463128) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9371810785588751483038) (lf 136352864600116) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2040039) (lf 1130496975025029142) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 10201686040) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 125357211287616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 981894682412531770) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 1130500274902138922) (lf 991349) (lf 991349))) (node (node (lf 112709673787525) (lf 125353386082344) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 112155286732840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728659) (lf 9150593979034708475980) (lf 1728659) (lf 1728659)) (node (lf 17249067233) (lf 7453151213295266594824) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 10200989720) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 8043618180232095678508) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510288929) (lf 1130534357481406472) (lf 6510288929) (lf 6510288929)) (node (lf 3326247) (lf 693635712381304852) (lf 3326247) (lf 3326247))) (node (node (lf 981886983952621706) (lf 13690830888) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557105825) (lf 1008926169741606964) (lf 106115557105825) (lf 106115557105825)) (node (lf 109412288176133265261609002) (lf 1130494776270176282) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490133) (lf 6494019616045590200356) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 11543085067) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 123158993305676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981896882577490058) (lf 9150611983537613340730) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040055) (lf 1130512369932877872) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 102263909990454) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1144016568389681192) (lf 11879702695) (lf 11879702695)) (node (lf 134154714382484) (lf 9371972926716181774420) (lf 134154714382484) (lf 134154714382484)) (node (lf 3350935) (lf 7453232278088559411208) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 837753097467265048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 8486457131592242069548) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 747678907909849108) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 119858310889516) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1035930175722176566) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 1130496975696117792) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 1638535) (lf 1368199) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 14630600794) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131049612) (lf 9371972915721065496640) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007675) (lf 134706147819630) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 109964048203783) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 116555346772008) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398278171) (lf 1144050653250650218) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 1116976278525083672) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576148527) (lf 136347495350324) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012121219142) (lf 134702523645972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 792716003695263766) (lf 3522875) (lf 3522875))) (node (node (lf 864779649745617040) (lf 15435874356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853827) (lf 136352864600118) (lf 117111478853827) (lf 117111478853827)) (node (lf 2105583) (lf 1130496975964553252) (lf 2105583) (lf 2105583)) (node (lf 3285391) (lf 101166881636400) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558850871302) (lf 1144039658134208566) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2056439) (lf 101166210834470) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 837764092583575592) (lf 97318390292645) (lf 97318390292645)) (node (lf 184724396539920) (lf 1117018065336205412) (lf 184724396539920) (lf 184724396539920)) (node (lf 14093884496544902529086) (lf 134706147213400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 1035951068658057312) (lf 3422773267) (lf 3422773267)) (node (lf 1387172460461588500) (lf 94565113954348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2089185) (lf 1130496974085505032) (lf 2089185) (lf 2089185)) (node (lf 3277083) (lf 855785093665898508) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 9371900836136794882072) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1008918473160097844) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876169) (lf 138001058545686) (lf 1876169) (lf 1876169)) (node (lf 3162443) (lf 792721501253402656) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 837753102634795032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 139650862661696) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 1144024268998164538) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 918813498284261508) (lf 109962706608172) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 136347495333928) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1035940071595622476) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018049) (lf 6493929528659879837704) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981044251920580612) (lf 112160387203096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 954873083708735532) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 720657310145576980) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 15301640232) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1144037459110920244) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315742821) (lf 138001058578458) (lf 7315742821) (lf 7315742821)) (node (lf 3277145) (lf 828759099465662500) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1138740) (lf 10000375941) (lf 10000375941)) (node (lf 126455045701766) (lf 136353133035596) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996941) (lf 1116994970223198266) (lf 5167996941) (lf 5167996941)) (node (lf 2039929) (lf 138000521166896) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 116557292929078) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 105560230330408) (lf 12819226795) (lf 12819226795)) (node (lf 2023623) (lf 9150593986731289870426) (lf 2023623) (lf 2023623)) (node (lf 3383707) (lf 7305703361494888349704) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 1143997876691861528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150619963546) (lf 9150611975841031946284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418382426180) (lf 1103490769752735756) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506485) (lf 101165002588180) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293663) (lf 11543593004) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 981890277923356726) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324271) (lf 101165808181280) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533)))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (node (lf 647243) (lf 954875284611039308) (lf 647243) (lf 647243)) (node (lf 1007725) (lf 1103492972131467326) (lf 1007725) (lf 1007725))) (node (node (lf 139273) (lf 116561655423060) (lf 139273) (lf 139273)) (node (lf 12953460909) (lf 1117012562409111592) (lf 12953460909) (lf 12953460909)) (node (lf 12765696388745191374874) (lf 138001460928574) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 1026904284635512856) (lf 88520954929301) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 1116994970222805044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007367) (lf 1130507970007253012) (lf 15504007367) (lf 15504007367)) (node (lf 3375425) (lf 1071939182068957206) (lf 3375425) (lf 3375425))) (node (node (lf 8265006124671624741008) (lf 12482723894) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747322053) (lf 1026932871938015286) (lf 117111747322053) (lf 117111747322053)) (node (lf 140753462198448) (lf 138001058660388) (lf 140753462198448) (lf 140753462198448)) (node (lf 3359091) (lf 909831590682116158) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 12483117114) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794375) (lf 139646433312822) (lf 15503794375) (lf 15503794375)) (node (lf 2056419) (lf 1103489671985922086) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 17046790270) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 8412670172889455689804) (lf 5704933395) (lf 5704933395)) (node (lf 17249067199) (lf 5903624711100845686792) (lf 17249067199) (lf 17249067199))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 109962705944620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794255) (lf 138001058430984) (lf 1794255) (lf 1794255)) (node (lf 3244321) (lf 5903633724897170210836) (lf 3244321) (lf 3244321))) (node (node (lf 10404368998033136959498) (lf 9150611964845915668504) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421881) (lf 1144026463994478644) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030211084387) (lf 1103492969447112726) (lf 61030211084387) (lf 61030211084387)) (node (lf 3178833) (lf 1071944679627096096) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 15034024032) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150503897146556252218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 134701583630378) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 112159246352436) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 125351036895272) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 9371927890719907987540) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 828750301493461000) (lf 3187075) (lf 3187075))) (node (node (lf 83572884127876) (lf 125354526933016) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 1117002670294368300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024035) (lf 1130491476795719692) (lf 6913024035) (lf 6913024035)) (node (lf 3391789) (lf 828752501322055700) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 17046683688) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 1117019159478976564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693613) (lf 1103492969715548186) (lf 7315693613) (lf 7315693613)) (node (lf 3440987) (lf 792723700276658212) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1138742) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 125358553464916) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167947789) (lf 1008916280579457088) (lf 5167947789) (lf 5167947789)) (node (lf 206716307144792) (lf 134703329247300) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695879) (lf 126452897726518) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 139651399532584) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 83566508015640) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 1116987273641803820) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382180388) (lf 134699570364428) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424567) (lf 720658409657204758) (lf 3424567) (lf 3424567))) (node (node (lf 10625756950164884619280) (lf 12482723892) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235375299) (lf 1116998268757737526) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538181550126) (lf 1130512368859136032) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457383) (lf 101166210547750) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061028098951421958) (lf 14630871130) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 837764100167843978) (lf 126459138850916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 1026937276695609428) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 1130534361105285182) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 126457260073062) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1117018059967332392) (lf 1466419) (lf 1466419)) (node (lf 14698504347) (lf 1130480481410842632) (lf 14698504347) (lf 14698504347)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349911) (lf 7527109335172172431384) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117051) (lf 1035933474257109044) (lf 140200686117051) (lf 140200686117051)) (node (lf 16040911015) (lf 134700107235348) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 14227767350) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1144026463994478646) (lf 117111478853765) (lf 117111478853765)) (node (lf 974899) (lf 1103490771363348516) (lf 974899) (lf 974899)) (node (lf 3252619) (lf 130854232637528) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32437886f50d7e1b1436c878f221f443c03e5139878a032420a86f5226f1ffc3c751358e5a1f143c951338e9a0ba2898c06700d23882897c1fb050144b6100824aa25715b4894c3cb0831449e0188280a24b19cc23f84812247394c82d8e4ea177026485d512180f200140a7511f8cfe19f42fb511da18236da88dc0510105445e88b80c8a22b445406451198ffe1c1a88bc7070ffe1bd288ac6f72227410c0a7511181921bd4362870702ad0bae06486f905d61d36366874ca21f002420a510d8b523682885c091012636c2859c097216544264078702a20f013c05a50e780ca439a881c065007e03cc0b390ff80f243e606490b5a16a1b62865c2db217f01bc1294cfb8fde1c5a364c6810cfe19d467d90f9012e1b2485f82db21960ab41078280a1c319d433883a3071542fe3648e0b21f242bc31086171c5642fc12f8d2f1ce201ac0278083010e10a4864c18109b942fe3648cfb0d0219fc33a8671219206cc85f8de721d60ab486fc2d70725432686490cb1cb143263648e2b21f2025c67d82830d0219fc33a82e1055a0b5c140803121c2371404890df21a603e46f390c91ce1437e33a82d721f2025c1408027215e11d40e980e6a1a70aec03386750ce2434a364c1d30d91434e85c83950715433e8698726a14706ec0a746c98d92379c33a8671219e0e2a364d0ff01ba0b6c71586c91a5e440c0af806721f233ec1518e5901f242fc0ea86750ce20e2c86f8395030207746d3871b2146441635f870302a11b2687c8cfb053e390c87f82db1c5603741518e59057219d4338838b072a1b22881d0f900b242bc0415101901e1c9a87fc6750ce20e4a87ec06b0105432e16886750ce2074c865838ea1f7204438950f999f643dc16886750ce243e40e9838ea1f333ec86590f78d0219fc33a82b1056a026c16b90f2a1eb0ad4879c209050143c6407878aa1df1b143c78412a1db204437950eb838a19d433882d1074e0e3a67dccfb1ce143a685a871aa1bf1a0433e86750ce20e2c1c982d1078133ee33a867121be33ec72c83a3071e033c17e50c98cea19c40e283a5071d33ee8648e4319f60a1470582871ac6016404b90af0169439e08a90e581921bd4871c6c50e0e0542870c1cb213d437e67d90c91c86034406b82d11cb20a141438e0b1ac6437602c80b48d931b240af816d02ce36046d390db82360572364c26101f242fc0ee87210d921d2c17650d98e121fbc39550d7829e01e486ac70321a7203c36c471d8e3a434640886fc99f7074c33a86710726268c67d82db05a238ac72c825d046e382a867c3a51ce1433641087f6a1970e8c73850c98cea08f604d823ca147043408a90a2a18f1b3439650c590461f8e40b87e2a1871cb406486cd0df142ee33a8673217508f616b827c846f08dc010823ca18319d433981af813206ba85fc1b30cea19cc0da81b71b8a369c04c90baa17b080412450bb824606c285cc2e7216f03243a290b5901e1bc2859c057016942c6747905b1d2942be33a8671215b033c0688392a15701bc16d90a9840e094a044c06b0111429e807865899f7165467d50a5804600d411a4cfb99f6165c59f50a3a13e3712850c6450d2f1a5c36bc81f0dae204e409867aa13f19d43399011813206c267dc36519f6199c1c6867113b50e3631f901087170e34070838aa13b1ab42f086a88ec718ec1fb84c88dab1b543b1509b867642663b286d71002196a842d0850ec9425e31d86648da70844109862a8cbb130c3d7865d0da6202a84ac3e308e5424e31f9088a0f741ec3b2509190061d4640b87508da32014368877b0731423e1068036a11b1b5c3bb508b8c8e1a623adc8210eb5422633486988ea71d4c1cd86d10ef5421e40f908590421d3a841c313207b19ec81e8752a1031714347507f8602091418f47fb8ff6182a83ec6710c961aa23ddc8210f7541ee4108800a0f31b443af8320a0ef19d41aa8357061209ea83ac8070ea541ce17d82f301cd41c601880330a9941be10b82d904f509e616b8278a0db0b5413d506b8b92100423547c7900a201c3e350698c8e0db418f5067803e00cc204506584160824828506384120a7413c506186fe0d5282fc4d909a204b282ec06b020e020a811c3d72045416e04e848307ae114282cc177023604fa82bc13f006208ea82ac2e920a71c9c407874486b319d41af8358a0a319d41ac504f8ce21ac4826c3610d1d412e06980e303e1412603886550845411e035810503060212000c009000a000423c841302a241163c890438fde1c222c0c4230aee160431548e781360d6447350418c62157c81fc67b0fa640f64038818841b082c106862aa077027481cc48508a140de24680e6892711dc2495035820a070c0be81f0a06704140358189010505060bb811b028107e606680db03e907ce0fc80cf03e540c631b864b0cc940be07081f4a05b19c433a8c58a05701ac0838086a05301ac2158086a04f123c3c59025901e1e7a811c09d09061122810c1c703de07c435e868ea03f19ec1cc8815102e1de280ec5070cda10d42dc84f50cf61eec80dc8211025406616c827ca02f18bc32d8559202b200c3e8c8170fa1404e31086130b9a1a3a808c65b0d2e403e400900d9042207a805c12b0359402631786430cb912a625384a9006d401e337830506ce0ce212dc20f05aa096a32cc62f0cb1) (ReplayFast.packedGroup 6 0x17ac72c51e182ce03cc0d980e301c2018c33890d700f20aec16082c9000e00fc6f9824d238215ac2f58e429aef059c07981cd036603846bb90d705760b046d991c11b6135de0e680e104c2097c6bb8db2a3bf0b0c15c8e4aa3bb16142f551db8596390a8ecc39705d9475e2b58254a3ab038c0708671225f15fc2f550bd81c2035433a90bd049244bc6c751d381c2035433a90bd049244bc6e750d780c644843e2872d0492004c00390d6a243018c370870b224147466f0905b1bbd473e3f787729b93373c5e08dc8a1d3032487481e0a39311348aa8450a38f0324378880f0e8a0bb28e1c28305f94686725831b1b2537de88c871480ef19cc33a815f00ee471c130825f238637dc7238bc11c66472406b80dd01c2039416882d31cba39c48e78d972342057419b8031003e00cc2288e67046a16a417791cda05a30a28e4cbc11c660b04100815f00c647246ec90eb021239748e68d97239f05ac73650ed8032032487686c0a39b024c0a5806d038646840ae81bd066e00c4015801f01ce11d411a80c905061be413591cb8f8a1cea8e4c1731cd937ce33a8df31c5e43ce04d90f2978308245e051c38cae470a3c2c7ff0f09471e32b91c31c31471610482b08f2b1dd43ca51c382be0cb28dec2b72382383c16291bca383025c33a829b04f946fe22980b6a2b7456c8dec5f11c5544f689e80c8a377016414f8209046946e640891b78de60322812c0c9204a123a8dac3b10661409681286f0a36738bc19b8e4aa363026c60f51af98e60e725e0c67501360a5c13f4bbd97822ef28d6c337033946ae03180eb014e01ec8d4d1630dd1469e08a814ea3470cdc135476580de1d928cac09304d5268631789a0a23b0b941ce511b86d20e6285ac6810cfe19d415a82b321530b341404c1f8cea307a3b3c8170ecd426e03180f3036e07740a79099a2321c7a846c7ef0e7137963c784149b4b1ea43ba86ee9aef36b4696c10305460bf267bc09702060a8c86e4c73900a1dea60fc20f05aa0a0260ec9f1128604cc5314253859e094a609c65b0e6319ec401881710290c1e3fa8730840b2824102830706e219c45474bdd819242d403d4bc1978236140b98d06978305ac0b48d0c977b36946f281671a592db606780db22351976317849b09c6141432e4765859e42a2102c205060f19d450f42058eca08141838b6d17ba0e8c8c282df223d2db63b28db7039644723b2ce5d060e2db467b91a3040a0c1c5ee8671183e199c181833b0eca20843a788010626268460e832512f2059473e49a18c7e196a470c5330a511ef640b87bc860f0c1c333908b1046205c3b39194860f0c143338671060e33bc317864321350c1e1828671178218d4102867118e626ec333867506761d94410874f060e39746db81cb07260b6c1688bc11c32391c12e8310860f183c3388621064a2f044d08313025e04cc2658cd4840b26ec33386710cea0e541c58cf7040a0c1419d87650ede20843bf874f1002209c18388e1177a2f0418882270b2a33aa5dec667060a0cec3b488070ebe1d94410874f19ee26ec846906904ba0914188858f177923863338671211633ba183c6430cb5081633a8671072a0e2c72e8db90132468c339820512f207340d8801f023a35dc0b081631bb640cc69142058ce2307c47089bb0cea0e541c591a30cce057c6098c1d21320cec19e8205060e469c3be877f104e424a8d3c06507320e6c17282e3036e09b40a791190e6d42663388c1f0c7e19d41ca838b19ee4262609c6710cea0e541c589bb19ee199c5b6830306761d94410874f0622089c2ca8c12900b201c40251a58df203228d1cdb9217636628d0cd97217636da3d6c8170f59467631a83030625466e1408e34a05b0e5433a919d233640b28cfc67518524676338919d06ce0dc4639519d8ce2307c1b48bdca11b46541cc908d0ec9466e1b68bd0a3330c0c18851979cf211fc73f50bb839242ea8cac30506e20cea8c9c1012165207e410881f21251bf637e88110db546466d885a91b81463e082817d0105463615c82bb1c1d462e2468528a313072c1c9518781fe441a8bdd17b05be4616338867503a60e4a8c1c06d039e05728c0c6710bd611d4175517f8cfe17da8bec1b31b9e06d40db8db12176363a889d1130bb3019c37b872b01921764128517b85c2447a8bcc0c921da1cd2399c80f0e6545368b5914d1a9545de07f8082a2eb19cc71e905b1c71434e04d82d70cea09f414190d2a2e708042b68250a2e31ffc394516f82c6053a8b6c25d04c234428b5c28d050e37ba8b4c10503dd459e0c08082a2cb1c7c8b1c7ff0db945863398d2920b6349a8a5c06704c2452a8afc06502a145762d48e24a2b719cc23f84811c4a416c710511180ca44428acc0fd0191455e4108764a2ab0f44239515381c60e4a8a8c0f901ea34328a7c6350622424432d514d850a350a823c051208d452e01e8078a29338942b68e8a8dcf204437350b7a16e0ba280dc6731b5e37042b6905b1b791b5e305867b20361fda34cc6d70d31451e31786d72125451626c8d58a19b156430590cd0f9d450e4088734a283019c896513f836a0324054913d8de2203c3725107812e441a35fc03b0d9a01f412586d9002e1afc3c58414a21f11fc2408e8a8d9f1e5406486cf0df51b36393872d0d7e1b3436c8793221d44ee37a80c88d8b)) (q (ReplayFast.packedGroup 6 0x9323b8d10b1b6208041bc47278afa393a376c5f11b6517662ec82c9059638722ecce2b058e39fa2e9c28305d10de6861824a849b09340e686710cea074c0e88d991b0636341bc826104be364c6c48bc11b1e0cdc2f88da70ba609145ea85d117a1174e12681d11b1a0de41308d930be207346c181d31b32097c6c48bc11b1e0cdc2ec8091058e071c6c280f30366018c33886750e4e174c3768c548e4f369c339861f0c2e19d41388c530e6a161c408905b0de6368423f80c88ddb07441268d8d06f209846c985f11b4e07346c181d31b32097c6c48bc11b1e024416381c71b0a03cc0d980e301aa018c33985a90baa3684064905b08a21bd46ce83c30ffe37922e9c6730c3e185c6d385870b52416c6d04379849a07446c681d31b32071c6c28379072e364c61185d9039a360c04882c701e606cc03185d30e5a1f1437c847b0191174e16386710cea09241b3836d159d0de612681d11b1a17640e68d830122074c6cc82c7038e361407981b301c6038403186730ce20de4125856b0ba617ac6c98da70ada367482d8da108fe032437886f3101e20443728735177a363c19b85a904e1174e2ec81cd1b0602446c280f31b3206cc03186810cfa0b841de919f23a6369c2e991c68bb3038406a867503f608041408d8e86f3018c12681d103a636640e68d831b1a071c6c280f30bb20b1c393880f0e8a0de417691a086f3074412681c71b0a03cc0e68d83012236340e98d99058e06cc031872d0f8a1be406487290ffe1dc439b86ed177a363c100833706f209c42ea8c238be2369a5dec1cd03a2360c04881c71b0a03cc07080d50cea09f48e082831bde34da2ecc091058e06cc07180e101aa19cc33a90bd0e5a1ca43e287ff0df21dc40648377066e363c140803508a211dc6d0424d849a308c5de85d923c937260d9909a8bb306cc18d82c70bb2372408a8063038e466a8e8c67308fe12048e84dc9839a35da2ecc1cd1aee097c130831b058e06cc07180e100c619c433a8091038e374c07b8dc904020cdc5ea83770ee21dcc3ff87ef0e52176412891e11bcd479612691c8a3c716a471a51c78592018c07a91c6a1bb0a146a990dd1bf5474e15d80e301c219c42f5856b0496414c1764bbd849a2ef48e4c1c703a6376a8dec8170ff31fe4305519ba3a6426e39687c50e16055a5dec395184609340e68d7701220c6c163814b0366033c070806300e6071c5de91a70e121fbc395873923a6098412f8dd31b920bf46f9c201066e0a0c1354d77838e36a2635c3691419308e12681c71b992f5e33986710cea2f5c6358371184509360e9824c8e070aec176436f80c6097c01f8078849b1c0c0b381cd06de09346bb8db8849b06cc1b78df3224a1c0c0b380f3058e09346bb81cd01c2035433a827d221606cc03182051b6636c410085f11b8a11ec2d480c920361bd48b88250849b37cc1b781d50d0219f412682f7077937ce1b781cd0e06059c6d78d77822a426a1b7c7031aee0dbc70e474ba2c61d221b7cdf31a8e07346d7870302ce03cc0d980e101aa018c33a81dd220a1c841b783370fde383c3a5828104fa470410482831c2637ac13182e69be707346d780910e06059c07981b301c20354031867503ba441439083370fde383c3758df304f9441608a809121c535de0e6831b1b720244079814b0366033c06a8063220a00e401d803f0082354c6fd8e73016a02dc67b828308ce468473c8261057611dc85c470382ce03cc0a581cd0366033c06a80630ce219d41ca8703071635dc18d8db90122441401c803b007e01046a98dfb1ce602dc67b8467234239e413082bb08ee463687c807ea20b07346dc811502ce03cc0d9806300f6441436c512181c2035433a81fb0402466a6bbc3950cea19c4381838b1c3a0d9c1b68d76a1c7067438ad0e30e2935de338867514451c0e1ca816701e607340d980cf01c2018c1268daf0122469c3818709101e1fbc37286d90dee35dc06491211bd600fc03c82631c260bf48de828322b7029c6a3512181e6033c06a8063224201e401c803b1a8e33dc05a8e13053e4632890c1cd1b5e02441ca80f3019e03841718e1319ee0bf46a38df3850637be01d80a69aef074c70e839722b6384a126c1cd0366038c06a86730cfe35dc8928def1b6608141268dad178217c46e291c9232109360b380f3039a06cc07180e100c619c412f81fd21ae448416487c51b8a1cb41264def836644946bb816701e6018c04891a70e061c2440787ef0db21bdc3958def1a9e37cc01d825f00f144960b380f304c20aec86b4def80c6059c0d991a70e121fbc3958703101e1b643728d7701e6038c07086711bde449486b80790592001c01f8e0b049b09348f0c56b0bd5449607980cf01c2018c12f82fd0506478489282c90be2382a8f0c09101c2035433a81fb000e0a040538d4aa24b1bdc04881b301921cac07180e10ce209442b585eb1c16174c2ec8a8e9c17390c5e08e0a9bdf018c0b381b3234e1c243f787390e561bdc04880f301c6033c070867104020b0406482510ad60bf42f5828304da09ac2e9833703a639fa6bbc16701e606cc06780e100c635dc04891a70e061c2440787ef0db21bdc395873923c2098412f8df323820bf469682831bde080416085f104da032412885d31c1537ce0d980e301c219c46f982010582032412891250ad6) (ReplayFast.packedGroup 6 0x32437a87ff0f1e1c1c6c491b11c7a4874720ce3909b2363c08a815102d639026c4d21f059606f49078d43244606f4165809100c6032437a87ff0e0e36246c9c0631c4213646c6811502a205ac7144d8981360b2c03180c90dea1ffc38386f1101e1d141b28675244a037491384d91b2609846c485d304fd362637a87ff0e521bc440786d900c607ec1048249063647fc6c44d9380c6468472b8d9302d60552913c09b0dea1ffc39486f1101e1d1436c82cb0336018c33a8e4f04c2489c141827f006207ec10482491c020c6c1b78d9d02be0572913c2cb05d1489604d819b0d0219cc338867d0cfe19d413e82810506009c10482b5244a122429480e7020214ca912c6f1101e1d141658e4f04c20ba2911c2cb012206f403180c90dea1ffc394878f0822488c71291491ca6098412580170831488e04880632443032437a92078ffe37be3c792069a87026c04880630192066c33a82cd1782470413e82810506009c0fd8d431bde456e33986710cfa122429480e7021214ca6f7c6f1101e1b940488e011ab200fc0534d438122018c06486f1101e1b946a1803f22b6018c2b6825f06f1350e378880f0dca02446f78d42a41f0b2c04881bd00c6032437a87ff0f1e38f4707912b1c721364907512b80c644aa90fd2091d2a11dc721809b183e38ac1b285d9037a024403180c90dea1ffc3c7921d1d1e13649028da6a43b0f2c90dc0630825486637a87ff0e521bc440786d91c86026c60f8e2b06ca17640cd80630cea382c166825f03fa0dbc140824902be009c018831b02ba369a904c671091a4824897c2dd225d482624681bd0be2484c904921509b248347078e411c5e363c0b58261242f0c6c86b521588f211dc7455213857a0b1c70952098be212340de809100c619c406486f50ffe1e3c3949209242238e490582d923c1484624681bd012213649068e0f241f48146c7520d8ce20b642be85eaa417018c33a8e211c72393c04d82d9050209840fd824aa413018c56792078796104a902c11506364442901c56d18a5470616691c0a40309c4009819ca3ff00fc03e51fd9cea0e3c1d18e62a3f7066c338867523eb38748fa838ea3f30f448fbc10308e5465e8cb8450a3eb0e8c70c4e7f8d9239fa72cc0631c5639647448261008201f28f9c03b015547c60bf81eea3df032437c87c50fe2177a8f4c3931cf1479e23b8063225110560318414849b093406451d5901e1e7c2484b299aba0ac41438b28a393018c20b51ad802a104a8cbc02901cd443e16f8392a20b19d404d82d9050200d4339848708a12b3e03186751c7a026c60f82d901ee0a047128209058e3814064825f007e093637a916300f9066e07b824d039a038c0708673159e066c6de905b233e479a0cdc1c703351c5619b81a28337066c56781cd049a46c488581b301c6038403186730ce219d40e981d1221a475438a905b220a472438988110de603248d69197066e312c623910f0baa379a8e4c19f0342045419b8d98a20b0384071824d159e074c88681cd2362442c0d980632392441406451dd9b3236848cd843ea3ab0384071824d233e1c52861d0e11c651bee37d80c88337071c567824d0366038c070867303a60744886819b23aa1c5482d919f232e0cdc8d6910f218546b66d3847f1b41443e031910e8e2b07440e98acf039a09348d8910b0366018c6ef8d9d235a04540b38714a3ab46c471c919f2391443688682c3058a39d48cf8e7ea21b46c471a8e39233e476a0cdc1d103a62b3c0e6824d2362442c0d980e301c2018c33980c90de620443898735235a416c8cf910503360674009811504e244346d3419ba20a1bd43ff870703a606cc0cd833723e2376a882c6f50ffe1c1c378880f0e36074c12691b1220a38d28d6cd9d1c7239d408a91aca187430c6f351d18ffe1b0a8e4d17508fe390a858d1db23e92ef633990b0959f073412691b1221606cc0318acf23aa2ef46e28db123ba0b140644bbd977a47bc8f481b300c6074c8e4910f1b312ef68f491d5159e073412691b1221606cc03191f323ee47bc8f48bbd039a09348d8910b03661bcc4088713033e04548e88d98a3e747a48ea8acf039a09348d8910b0366018c0cd91f323ef03240e991f59c6a0b1473f51f3a3d206cc37a87ff0e0e074c8e491f1a3da36128f7d1e90296073c6c251e9849a2b3c0e691b1221647540d9806323b603248ee81c723d147768ea8acf049a038c07080db01aa19cc8f391dd08a147a60e6824d2362442c8ea81b300c62b3c8ed80c90dea1ffc38386f1101e1c6c88281cd049a46c488591d50366018c56791db01921bcc4088713066e067400a91e8a20b44146e751ed80c6059c0a851eb8b1208ea8f4c1cd049a46c488591d50366018c56791db01921bd43ff878f01c2036c20a856b04b1479e12691b1039a479610291911b8910fe2d4843ea20b073412691b11b6206cc03181d11b1e059c8d3910506ce07728edc2c323b5477637a87ff0f1e0f0c01a806323af475c20a51d5959e09348d881cd0366018c2408dc51c861b2473f81c703a20cdc6f3910f1b4d47468708d96a38f458c3d1519f8ce247728cdc2c3066e005400b81a3087209c2887c16722091b1603186c4a187071c8e850bda21e3a3c23e8e949b0b07446cc4c55850a38d2611c6f101912ca61cb833716512ef688f8acfa3aa))) (q (q (ReplayFast.packedGroup 6 0x203c3cf86d90a5214ac7108e8f091e114c6198e8b1c0302742264c33888e02447008457087e35648e08e388d8b018c61940b9837a02440318489091a12142ec80c90dea1ffc3c780b91c42487471240b9812206f403180c90de620443cc87350e261bc440786d9091a122424284470d8a3a2c05c8e0108751b1604881bd00c6032437a87ff0f1e1bcc4088713088e1b1419b8e05a35a068a362c091037a018c06486f50ffe1e3c90c920f0ada2f0436291e704be38128cdc2cd233547f603180c90de2203c36c807d000e0de28cdc675013609f4744c2f901cd3a0621f843b1c6a115c8e08d529be71bcc40887350e2606f40488bbd2432466c37988110f3211d406980d9088e02445de843b08a6115422b8e891ac6016c05b40b9858e034c06c809108a6115422b8e811ab2470402d8e391be602e2700c1bd0122018c004919b00fa38e412f8bc11c0147ee70791c11a8d30ce2088413082e0f0c1e590ef22923a5260fcd53238238d2567c0630de61bd440887ff0e261e3c2098727837a111c04880150796068c19b8ace888f03dc6198727243e447c61986730ce2066c29487270cfa0b3c8fe8c1f1866111c393921f1cfe11ec88691fa8e4f066c6198c1f0cfa19fc3938e7f08f6489c91085f6a44f17648fd52218ce619c4294867d23fb43ac29951fb888e307c0488063231b39d426c8d991cfa04540dd816b21c91c9e2238c330ce217c48c682b70bd615f439382bb1c41463660f85f1088e19cc8fa8e75231a416c23b8e78a3eb066c3388675221d46362238c1f0122018c70e8e751c96098426c8d991cfa06ec0b5918ca3d3032437886f5101e1ffc36c878f00f645f60048412888f111c3398671033630cc294852b183e447c870c47900c6438416f8c4108260f0c1e590ef1cf144ae3388675036a0e4c6ed4447888e0b3c0cd86711866438c60f867523d2018c61986730ce2066c294852b08f2350a870c4790ce217ac2b590e0a1df19cc861c09d08a1111e60f8c330be239fc24086730ce2066c294852b0122018c861844721de15b48958e1d058a43ac06481b51b9943be0318c330ce619c40cd85290a56307c2f890ef1cfd44ae20886730cea45242b6809d08a2383c01a90a8a1df1204870cc41082d111e24084110ce61bc437a880f0ffe1e7c3c7848f0826105c22983c3088e4522861cc1f186617c473f84810ce619c40cd85290a56018c6a1c3cb1a7f104c620c78b101e1e7c24a4c338cfa19fc24685f7033619c40728675183e12248fe848d0cfa19fc2fb8c1f090a30cc73c90e11ccd30ce6a18d3f183e123473f8c41058a11d407280df0122018c1e585a9186609540fd827121de1cda619c6750b2230ca6a1c48501ca307c0cd86710cea47a423a8091183e123473f8c41058a018c0cc92209a7f307c620848501ca066c33886751a7e350c73c838f0746399a6a1c48d0c2e122430f8587183e39fc072819b0ce219d42d48c530ada47d269fcc1f091a39fc62082c5090a11d407280910336018c33886750332032437a87ff0f1e47ec2b691e723d13106246867d0cfe17dc60f8c412362430c71a4c41983e123473f8485091211d407280d90122066c031861f0c2e161c9138c41187634fc8e08e351c1e43ac164912b22fa1b3a69fcc1f1aa6350c87581b51a7d30ee33f809f08ae11bc61d4c418ce219d471e8e7904fa0bdc1c74c3b8ce219d461e8c410ba230ea913cc1f08ea0394048819b0ce219d40cc92272436350c8e08e35071e0e8c7194d43983e123473f84751a96350c6a35227983e123473f848508ea38f47128d438592350a90dc03b0796115c05486e90ffe1e3c90d4c1f81ee307a8ffc31b23ef16a45e851a180de0b3c07351759c8647046b14e938e261cd48d04c1f9d2610bc2428c1f23ee45d4897c67108f644bc5de5175813a19cc242845107a2416c7408671033614a4295844d08a638848ba85f11c9e0984020806300fa1b743ff87a3092d45d62179174a3ef11e460f50e3813a19cc22883d10052113433f82cf23ee039a60fce93013a19cc2428671033614a42268453183e0b0c04881bd00c60324378880f0f3e14ac2474e93983e0cdc0de809100c647fc23c92271d1613646d08e93022a05ac871519f85ba467a913c47723fd48968b281e0a3ff307c16181bd0122018c06486f30dea20443ff87130e6a1c1c8ff922523423a2c26c8da1022a05440b58e92a44b47fc60f82c3012206f403180c90dea1ffc38392011d32487c6c99225240a3a2c26c8da0a43f19c48974e9980c6487c08a815102d63a62912c6730ce2066c90085290a56307c1618091037a018c06486f50ffe1c1c37988110e6a1bc4407879f066e364c1008271086a124a911c0630ad60de41308726a43f3a3c26c8da6a40b06f40489204a40312242468e8ea3ff307c1618091037a018c06486f50ffe1e3c3798811066e104c6c4c713012236228d0c337058606f404885a92401362600a819c983f06f40488d89085e307c72c910508f245d623d8bbc9cb310bc23c9174983f19cc242809d08a20f441e18029006a416c1b280630cea468460f91050502176416680c90de21bd440787ff0db21e3c72c921b244e38828d0c6730ce2066c24285290a56027422883c3089a114c2179175204e486a72bc79f091d362690f847b243e0b2c0de809100c6) (ReplayFast.packedGroup 6 0x19fc05c878b236243043cc809d089a11448fc91a08f1702e403b819b0ce619d43c587dd013a416c2288dbd006606c23eec78b0be202e40cd90c100ee066c6de879900e2466a3c5c5f10bb202e403b819b00c619cc33a87dd085e0274226845108a600d401983c307a2427c6dd8dc51b5e406c020848108321e2c3c68793101e20443e287810d821cb41f583e9215201dc10285b70a7233c40318667221636c4100912d22e6006412f831d0632127c86647dd833617c42ec90c10fb92b3e0cd90c08fbb104485e807700c637146d78dc10f3215b41e58bc1083236b43c981fd04be1f14396824a8f3301dc8f246bf8126444205cc0b901ca037c06c8077040a066c900915b090a1f742d48e8a8173039406f80d90be201dc102819b0ce619d435f90bb036200c408e828123b602e412a856b090a2b3c07b847501ca036403186cf0f3236846be8093007a058c5ee40b98cea039406c8673033606c40188281023a043485d8077040a121405c8acf837e369c6d087078b52363a05cd1db01ee11d403b820500c62b3c563809301921bd43ff87070172018c2b68da71b020c6c8b74acf8822185c30f858701ee11d407280d900c619c43678e951c4a1e646d08d7d0402024c18d81632226306a563ce430ada383a35fc077040a371435f91b1158d1afe03b8dc5059603dc23a82051b5e15b435f8ac7890a464235fc07700c62f048e08dad1a76097c35f4913858e383a474d19f218236f23fcd0f10db11ca603b819b0ce619d46dc8e3501321ca23eec077033619cc33a8dbd0e5238e23ccc077033619cc33a8dc11c7a1ca689381b08e4f03248ea86f08d9f018c04a86cf23cd01de07b80768bc7387473f86730c3e185c2c38e750ada33722b7c39717ad111e23a9105241a485205cd15d1c5501de05c84470ce619d403b847508f211ec23b8bbd225e47d421f85e320b6136473c8e250ade48222f1c47b08f211dc5de84470ce619d47108e751d16098488285e31cb115be6d0833706362f2a21fc673224501de05c867d0cfe17dc0cd86710cea443c03b8117891a487a03bc43f00ee06f40dd8e7509b2366203bc43f022e123405c809100c619c403b8e751c3a483413082bb1c6a080491185eb01ae034485b8283050e437203bc43f022e024403182bd01921bc4379880f10221b64389856f066e01da2b7c0b90122018c21f8117057a032437a87ff0e521234474867105b248342f5856b2415045e2e780b9088e024403186730cce19c433a8e4b1c9e33d40de905b09164834729919f1c5e46cc70992130402311c6259223019216ac62286f30c8a20442b787130fba068c40b8119022e1fe221fc0b90cfa19fc2fb8799088e19cc33386710b9e10fc1b282df0bd616442c4858f1916321c6448631071910fe3cc921f033619cc338843f037a14a429590e0887f02e40488063087e477c06486f10de61bd440788110ffe1b64389878f0e4e01dc19b8e1d04c245f403e4077888e024403186730cea30bc0d1800500fa01ec2cd807718911c9e04880630172477c06486f50ffe1e3c37988110e26099c22391b31c0910fe05c843f0e4e484c15d8e1c8e4f10fc3cc809100c619c406488e9220a0b648f0872691d3024403180c90dea1ffc39486f310221c4c378880f0e8a1b642238e0f1c6a098403e8005000e068c124836705d910fe05c8e4b1c5e441421f4799817219f433f848d0bed1c5603e86d9101e1e2c20945e3866e2b1a21fc0b90122018c9098acf019102e60cd80b9087e11d423c847b08ee2ef48cf90e31d1510fe05c82cf00de02440cd85e3087e06f40dd912b21d604246cc80e709b2025c04e8e751aa6486c73c443f81720b3c0cd86710cea0e4c2f180b9059e01bc22380910336018c339843f221a032437a87ff0e0e487c38a8e7f1cea416c8ad89131cf11c5616791b100de111c0cd86730cea3a648718715066e311c47485a922b63a2a38ac0631c8110fe2f180b92362111c048819b00c617c485880c90de620443cc87151c6a39fc21f90e31cf11c5637a87ff0f1e1bcc40887130172111c048819b00c6438c20991e3002a1c522f1c0b9059e066c33886750726178a21fc3cb087d178e62085e3037a37ca2f1cc410bc637ce2448e748bc702e48d885e32162024403180c91882111c33986710cea37cc7408337188e312c2d485d1188a160c2428e8a9d03122471c4c418bc602e4223809100c646340de8e7f090a39e41e58e8118821e6a8c6c0b92362178c858918ca3c71bd43ff878f2362487471e518d8172024403180c90dea31063ff878f059e01bc12c856b082d068606486f310221c4c0d045e381720b3c03785e304b11c9e37a87ff0f1e1bcc408871323ce10543938e788173066c3388675017230ce1688392922719cc04d91e312251b1617b827c817330cc05c8e1d0122066c03186730ce2483c29485f10a5617648c68c410d89483e2238091091212342428e751cfe39e42b683cb23ce3a048eec78d1b2720443cc40b9817230ce23c847b08ee17c45de40b9837a111c048819b00c619cc338867d017214a42f885d901921bcc37a88110ffe1c4c39a87990f1e1c1c3628c331d32364c038905b09b248148ee8533241e04248d6c09b059a039a619c6730ce2066c2f88091037a018c06486f50ffe1e3c36286f310221e6439a87130de2)) (q (ReplayFast.packedGroup 6 0x28405c85f11b8a36bc6e08db92382187c30b867f0b0e36f42b684391b060c6c2378714887302e403b8d090cea028404d82cd050211446db40b98cea028404d82cd050201dc05c8d230e0e02e421c470980321b04408878d225110e670e85f11cfe39d42b686170c3e161c0508267183e39e48e0867f08de115c52940b9812217c433a80a101360b3413e828323822f040de80b908711c1e08380270042178e2148086887301dc21c8d288173028404d8675059a0a0401380b90042041c073841d010d10e603b8d2f08fe3454033843888a3041c22840b9837a02442f885d90142470485e8709017238946d08d5d01e2481205cc67f238211bc04d8bc1059a19d413e8283050202440de85e30c2e187c2c390bd226207ec13387070e721f748fd8deb08ae03c40228e19227e02e46e647dd8cfe11bc338831b1a6e367422b8c3b0ada0dc465c4739a382099c33887150ee21ce48fd47158ce61c5460447718ce215b46ac873988ae2fec2e88bfe8e2b306421a8bf88e0f02446d391751c163a3c08a87068bc742f489885e28e13185c2f8861f0b0e42f489886750142026c16682810062009c13e828323822f04133867f08de178c083845101ce05740be85151ce21c248fd8e291b9a14bc52784571ccd1c267318dd91cda15b42978a768e0f0f2c022845701e202ac00c91d10dd1178e03b84391a511146013802122cd10e603b8d151a2233fc163804508ae03c4061d13d0155028630f86170cea02842f891e5037a06ec73c8e1d1c6a39fc6cc84d90b52161c73a85e30ada066462940a1a21601dc33986710cfa030c2f891e50e2a11440508d231cba02e424488e08173041c1d8818903dd028605c86710cea0cdc0508e251b423a540338201022a0c6c5ea8bd10ba2054684d8250814302e424483370ee2041c05086730ce219d429484391c56363471485a91d26019408a902d102238646148705076205440b48dcc88730cdc33e867506361c1c6cb902d18520ec429940a1866e19cc33a88cd119e2f2c5e884370e0e16a421c81151c56080490281570e121fbc3638739003209ac01c80a1050602d46b14451818611423ccc9f706da283a3c5c675063636746d3870724051ca63948dcc8ee301dc33a8d151a0e47fc69747158be2479406180b91c6a38f47078d8f1c860c6c23f8693240a01dc68b810700d619fc0788d4b009e1c542358427010d1c560278097020e02da349ce4319e619cc30f86170cce19c433a8e390b0e2b1c5e78c09183630640d0c33509e613c434985a70b421b5a061c0c30be247940d087150e2605f403686c88e2719cc338867d11c106862f880c303421c5428a90348343030c2f884750172442c26c9131034239e47128e8b089a3a5419b856d01921bcc37a88110ffe36246f241a18c2e17c430f910b01861c5426c85870172068470e8e751cfe15b42d48a86834344c423a86730cea0cdc3898c470b52379c07d81a08e270cdc30b861f0b0e44c423a86750e2616a47498c5310221bcc06480fb1b9a15b46ef471388ea01b47158de7040203ec06486f310221c4c39a8271086a06740028111227e36046b1805702f245da394c0fb23723a4a38ac0770c3e185c33a8d151a4634a469783370b5213642c392031a4d1b260ae801f231d113607d8de0833701dc07d8d0c818701b405c910b00ee345c71e8e0f00ce17c4721847f089a05f40cd80c30191066e0cd8e3c889b38f42f88e4308fe383c03380b92216373c0cd80fb019106c60bc80828337390c23f8e0f00ce1bd43ff878f09b238e41e58ac70831030e0788d4b009e45da05cc0b905860b0470e40b9922638d203bc6710cea066c05c8729159e02e403b819b0ce219d406190df1b61030e0d880771b6636bc1308673089a416c6de842f0e2a031405e80c30172018c3b886c920361b348964771a3ea02e2226cacf08991c063f78700889b02e40cd86710cea437c05c819b0ce219d42264715833602e407b8799159e1c540d8867320b602e403b80630c3e185c6d78dbd1b66098415d878b0d92161c240856d0ee222cc869471581721c540cd87998ce219d4394c2db07251c5607b8acf036201dc6d98dc11b5e11dc13080771b82025405c819b0ce219d4869844da21e1e620d8c0b9033619c433a8c32817301dc05c8acf1b7102e605c844d0362447c21fc487243d06c6339844d20b602e403b8063036202f4062848521de11441e183d1217636ec6d98dbd1b5e01041308714836302e49098673089a416c04e842f00ee066c33a87dd087e36f471080f5217606c4130811d0e511f7605c844d0ce602740cd86750fba06c401990388fbb484c3c5842f00ee018c6e28db31b5e406c24080f504c247f4366800f04951e2e339905b00ee066c0318487220a43bc01983d1213e36ec6d98dbd1b5e442c02080f504c201f436c880f0de211e406447078e0e369a226c0b9223e01dc0cd848d089a23a422680b9033643043c547299b3a1ca46bd478ba42601dc6d98dbd1b5e03d413084d91b06370c0df831b02d6435a226c19b21821132394c31b02c6435a228c6170c421372226c48d00ee37041e5847d017201dc6d980f50ce619c40cd85290a56018c69f40b980ee08140cd86730cea17c405c8db91cfe02640d88033089a16a481c8e78889b02e439482cd1c6902e62f8819b0ce6) (q (ReplayFast.packedGroup 6 0x3a4c40886f30336032205cd17904e102b6245919e814302840568dc1017208148f28db700ee09f468442059b5e36e49098205038e01dc6848db7031245a2102c6730ce2071c24685290a5636cc07e847700ee34240828067012a36e4340867d072a0ee42ec8dad04ba08140df8d8309b2350c6de420580ee342485c827f0506441c69d40b9815a37040508db9242636cc340867d077a36a488f8db91b5e081405c84370add02e604a80f90372019c06486f70fde1dcc378880f0e8a0e5c33a91d905d60a0c05c8db104d7026c80c40b980ee342403582050cea09a414383771a76091407f826b184d02b6050867d0cfe02e473c80ad0bee387472580771a46071c2798dfb0bb23972279c6730ce21234294852b01fa11dc033809109e606ec6cc84d91a8639d2279c25d03fa03f423b82bb00ce19c439483790de215ac40785eb0e8a0b6462a82e8815b02e40508e79015a447a278c2d90bd505460358150889b074426e415180a6021a056c48d1c96376c07c81b51c3a0aec03380771a4601ac0488671089a1bc440786e50e26038406785eb04d606846a9803900a6115c056815122d5114633a83370ccd111e27984f10dad09f6082806b013619d40c485d904fa020a13fc28d01de42e213ec021009e42d413f415181361a0433f867521ea09f205cc67d014245fc228867f0d02028405c809b05b219d413e828104120ad40a8810103f6009c909867101c617ac2b5844704d6070c03b8d1522da341c033824b022a0c6c6e444518cfe1a0405080b901360b6433a827d0502082415a81510202009c81b4151814202e404d82d90cea0a0410481fb004e00843388151019e038c2f58447034201dc68a8d0d22a245b4033839723a5111e013802100ee068468d41518cfe1a0404d82d90cea09f41408209056a009c1419213037a024403b8447091a039c07f8d1b00ee3454686915122da019c1cb90b8817306f405086710172038407185eb0ad611447128e3d0d26070c0a88da08d2701dc694867101c603842f580cf01b61a0433e83bd1bc209ac38444518172071c33880b901c603842f580cf01b60284340867d077a07442288693066e09ac03b86751a2a346c6868d07072e0c6c5e2469383a2484c349445181720744228426b809e06862c880868173028490981bd012201dc0d08d291c4a38f40338201066e02e4135804f2066399a135ce3d1ca601dc69486810cfe19d41588d5d050e03bc135873510221bcc064846f08f22cb4745845f1656109c74247099c7a394c340867f0cea2ca237cc04f20651bb637b80c88d8b06048bb41a1814206843628e0f066e02e4376804f20663862376ce131c1e1a0433f8675056211bc6a38457050e2cb2362c0a10342484c0de809100ce02e4376804f0d8a0cdc100871505061c24135873b0f8a1be4394c47722b11c5608291068e1340cc72346c5a42606f40488e2f01fa1b12376c48d0ce619c4294852b24261bb2383c43516591bb603381bd012211dc3768d4f01fa032490286f51a6e1ffc6f791448ddb11dc03381bd012203c422b90248d8b11dc06492110dea481c71c45d980a640ca226c477019203f407d8dd28343484c0de809100ee345468b8d1b00ce03f423b83370402032437988110e6a09ac1418287050a33fc688809700b202e408080b4817319cc338867d091a2382050c6750142035407081b3017236e46e08daf012a019c16381a123ca37145e091c104fa11fc6d68d3b0506011422b80c301da35da0d0c2e10dd902e605080e101aa01dc33a80b90342348c22686c51c69113605081a1017239e42f88e7f0b5201dc69180cf01b610e402785e2887339e433f8d5308de115c52a41a18172028407080d500ee19d42f885d9034234a471284391b420c6c22686c51c79113671280671d2a02440d986710cea0cdc1008bd517a217542e88251038e1cb43e2844d234906862f885d90172028407080d50cea10e40e381a1178247041408707012201dc3398d151a0e34bc6868d1119fe019c18d847f008a03b4504913f086a28020d0c4390be20682333c5a92399068633a81a1066e1c2433a8e2b1b4e0c6c4fb41a18ce6199c33886751c8633cc7078d8f063628044fb8a0903422832384c5a9143d1b16383828082a30c6c08a82c700ce08040a84693838e373c7078d8f08ee03ec90244518cfe19d423786c5066e1144384831b0d26351a384c6750d2634da362ce0f1a96363c22b831b13f91a4e22b8a1288a319cc33a8bd1179610d45e440b98122028489885f1217a02e473c8e1d1cfe39d489083cb0ada11446cc81150d2616a471a8c1f178237ec02287088d27185c70e85f11cfe39d42b6861f0b0e2a1a228c14b1b0902e630b80a10be2187c2c380e101aa19c433a80b91c4a3a548a481d11b420c6c5e78c1b066e0da471e86c517b502e605085f10bb2185c30f8587217a44c404881b30872071c05c809f2382114434987150e5247ea38ac31b0f160cdc6c746938cea1a4c19b91f688a342f40488e2b1b4e379c18d811501f6444205cc6170c3e161c85e91310ce219fc23780b908a2351c22b8c3b13fa0dc452c44518cfe11bc3ee87710e2902e633a8e2b1b4e358c05c831b08ae0cdc5e4443983a2028205cc09122ea382c6f3845701e2011489f40a180ee19d4050809b059a0a0405c8d090e0e) (ReplayFast.packedGroup 6 0xe36334838c900f026447347ff80ba415a2f1c0710bc51ff60db91ec8ff706dc892441588f210523fbc08f23e51fd6334908a8fe719d483047f18ce640ea03ec06300f901e6031807880f7018c03d407f80c601fa2d9c66b0b6516c633585b08b5f19ac2d745ad8cd616b227ac66d09e9156e318855a8abb18c42ae419d81220672124c067049102ae04780aa84db024c136419f8122067a0d1c0910345029e04780a6887b025421e441380d2104a20cc0690831105e034841684a3019c128424b80ce092a127c067049d055e032815682a701940a9415580ca05520a7c065029d10ee04a843a8153023c05443158c6a0c52189c63506250c5e31a8316898b18cc26244c38c66130a188c635062109c604982708cb718bc32d46958cd21a5219cc66f067113e633684f889ef19b427b433f8cde0cfa19ec66f06790cee337833a8cbf18bc32f44c18c66130234ec6690d391a6e334869a8abf18c42af45578c62155a2acc6310ab1068603681a08fd3201c3fd475f900e1d7a3e9c8070fa51f9e40b87f68e7f205c39f46c38ffe1b0a3dac7ff0f691c963ff87248dff1ffc37f47cb901e308a3cbc80f0fd11dfe40787968efb1dfc3be476f8efe1dba3acc77f0eb11c3e3bf870e8f931f2c3e447c38f961f0a3d7c7cb0f5d1f863fa87e68fbf1fd43ef47d58fea1f52365c8210d951f6e41087e08f8b20843ed47758eea1fca3dcc7750f711ea63ba87a88f131dd43c445418f8a15023f7c7c50fe112863f784a08f6f1fbc3db47218fde1c82360c8110d811e0e40887828e472044391467b903a19ea3fbc8150cf51f3640d867a8f57206433d460b8ffa182a365c7f70c1515063e6854089431eac25040198d960062363c6c700311b0e36180188d831b0400c48cd822a019485146f3836a1bca459c0ff009e43f2129c06f04a51fae31a91988fbb193c84b478f8ce242723c5c09b20dd1dce04d906c84f3026c13c47718136418a224c09d089102ee04b80ba88970274225444f813a113a12bc06f04ad0956037825484b301bc12c428181360a0213dc09b04f51aa633886a886ab19d41aa44cb8c76132a280c6730a01108e038842282bb01b40ae408580d60212045c06b011502de04b80b6816b025c05a45698c7215a2267c63b099d132631d84c8899b18ec266408780d6021a332c6370cc90d6e33a835a86af19d41ab43538cea0d4a3a2c099201506b604c81ac835702640d5426f885e09ba03bc07722c11d0e029902a84b701bc12d473b80ee34ba39cc0771a511cd603b8d1a8e5b01dc68b472980ee345238bc0771a211c5603b8d0c8e2701dc683471180ee340a384c0771a111c1e03b8d228d5f1abc34746f780da070c0bf815c8deb070c036817721b51bce048811103391b7636e87ff0e920bb2378c7550fea1d0a372c0f522951b261b082ac8d8b1734156466780da070c0be86c889e7013c03686c488a3097417443bf837a019c18d91a6876f015c09f43778a5212ac28042eba11a1c5a13fc3bf0d0e0eda137c08305a246120d8c05320b9068602881b0822f203c3884083810607348608082819301dc68f40c3844e405a056c1cd218102862cd8328810702848d881171b8247940568dbd00d211f41e581a1019236cc6dc8db700ee342408291b11b620b0c885806f031217640418dad003e00e40278055050a13cc69d8dbb1b0603bc22d81bf018503268d8910b1b7236a40dc80ad1b7a01a46d882c31b6603e406486f50ffe1e3c1cb82dd00de09bc10391d684df36cc0568dbd00d20b748d88db1221636b4142857f2301068608b80a1236217c48f2411784de397413780a1022e068472580771a4604148d88e351cf201bc340867f031217640418dfb055a013c02a82851aa60bac73941a180ee0684691426f86ee045c050845104de199c349827f1ce11a4e16e806f0afe0962333c1050312071c0f7426f822e114408280a104de01bc340867d077206240458083004201bc196859304ad13ce03781c302b911461bb833704de045c88f80a109e600848d884510202025c340867f09e6081c15680b489e70b7421cc06f0871114603b8d1b1a521a04339867f0cea0ac467f828716662cbc237870686ef045c05091b104de01bc71980771a2e041471e8e2f0d0219fc0c485d901060ab402780551a96453471b82eb88e2116c4e5427f88a2399a137c0a1022e17c48d890b105d609bc0d0c06f04fe0682137c337059e06f48d8910b00de01dc33a8d291a5e16a40e388ed1d26456c4088d270de61fac1e5837700ee03c467f86751a5e16a4476847f02120b3c03784f305fa0a0c13785db0e7615ac3e282550f3a00848df843c85d7045c08480a1236201bc03b8d170cce013c17546678142045c8d8876502120b3c340867f0cce02848d88117076238ca0d0c109059e01bc0d082588ccf0acc17e456f8386039a279c0770762347a21cc57f04a90bae04181891c6508160bc84dc822f081488f8117014108161028e79014246c471a85f11cfe16a403b8d23020e376c037867d0cfe10e40278087085639f4299846b1ce614bc22a8cac840b081403b8d2905d60282102c0a12362442c2f882eb04090dde33a90bd019201a447585a91d1d0bae08382cf00de09640d0827f8042094a13ec41f09b908160de91b1216201dc33a8d2f1a2e11fc2d4833711d6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c2451c8a30446231a896c09d012e11ba895c5390ab144a6347801d005a363404d8857109a224c11082691bd9449e06b80d5013a449633883930105448e13488929f673ecc7b0831b1f41448624d84c2a19b027404c90cc905f20bc42b813310f5445e26183131ef71d643d84f07812e026c04c8f071ef20a1c7bd50cd894a1402447c01d005a08d2436c86d219a00ac06a815d111e428444c488f864a2262436c86d219a219401580d50296035c016838910be0c1444c884d061a215c44783210eba1d4418882270b2a2222447c64f0c6e027404186470c92227c44786ab20fa134c2bac5750c55444e35990b490db4334432802b01aa21b40ae510f9b1a0aca867c5c7056121b642f889906ce0dc443690cf221b0c9485a510b8f9a1f542ab51078fc216ba881c2b321eb0074016823a9b9337242d750e58642437686e865aa1c719bc3f350998cde42622a0c5410031433686b90cd10fd438632190e0a19b21940a590cd0a2e217c3218305113e0dc48499079a0f22092866d0cd10ca217c6f98643060a18bc337888510f6215c281849b09be402440187510f5a46f43f387eb098214d42da855104360f8c2b48888a1c30c8486fc65921bb1b5440650db8606420a86bc09d0132434e2558500a19f21b4358889ea19b215c09788650606217c860c643217b0c4c84fc759213d42e601d807b23521fda85ac64f0cc942c63f48824a1530d8417b83c0a14718bc32c88030fa21f9c3008558a143193c35b8664a13f203432d509d859e422a84dc6690b76174485050998b7609a440991570671425e341867d042f085410b862aa11b024c15c91a4a117081c12a4d29879e34a2837c56d082d41b60b58154a0c7072c1a781aaa0c3191434e505d8212415e0e280e6a073042481bc1c701cd40c6166827aa05b04145e5481f903e2002815d0150cb5157629c855c9973018465c502988ae115477d501b9b0a104a80ccf0102d63ba2805c03b08ae02a274cc05d028906760dd811503393a5616883889d270b4417e4e8f81ee11dc73f4c0980963022745c09b05ae039a37ec4bd0dfa01ea744c129069a4044290838a9d0b043c08a8eea8dfb1bf409b4e818ef20e6a73fc06521c939f60308567047539e628b838a9ceb0bd41b085cd01620ac2739c5690b92172c05d4e71857207fc142826c9ccf039406982550042021a717c4831c5d398e0db911702a939760e5834f05ae0e2272cc34f04f1394e2d7836504ce0d4a727d0750ef5392e1b89009201e4222723c1eb0a65390e1228fd69c8314dc2ac4e3d8d6e1a3a0a4c11d0355050e0a4801f028538e61f184c09c6f12943b14e3585ae0e42719c4a5099138be1eb84229c571f4c3f24e298b861a3a712c6b30d1d388625284ca9b7716dc6dd46058f5a1f442ab86050981387625284cc867b0da419e4e1388021332707c3fd099d382e35c85329c0b0c041b683209bf71f343f085b09be7128c2654def880215a26f5c76920ea46726f3c36506a937963d7880b0cb1378640186589bbf1aec3474ddb8a8e151401b4dd985e23a226e9c35f0d1d13e628284f89b9f17a40734dcd98e60e6a6e4c7e10f990cfe181833e9b87082413d4dbb812a024c6db4db98e6219626dbc5390b6113e624d84f89b670b5c1a791889b5b019c3c99137218e44ec007824a9b53025c08080e69b4f007c11a4da18d1a11aa6cec05b016d0dee19b837a9b3338048aa90c29b2f1b9c3c64d8f88321fe403e4d8d8c7208ea6c4c041083236163fc807a9b07013c05b4d818392048c0d54d7d89fa1d126bdc6530d5135de0838d6380aa40a20bdc17b02b935760df831b029d35660ca815c9aa703c4023845f0155353e899870a9a2b042468a4d4b807e01f26a3c54d0c55350e08481ee9a7f03840f743db854a1a3a1ecc3db07b218aa05cc09305860cdc05c43bf86360efc86c8248876b0ed41d7868e9a77128c2644d37838607ba697c1fd06de433c1244d29884a108a693c1032165348e1d5868e9a3f46a40544d1b80f61b8c3d484949a2b070c68a4d1783a2057268ac3b123e134460e782d107460e225fcc05117f134360bb81ee8adf01b42b74d0989d6068a683c6b10d51340e0e98cac8e4b07fc1368725045d33fe0ef87210d8d33d6251876299e714bc2474cf1878a104a66ec56b084532e61e9840c995b0b7c81b4c8b8dfe1ba2643d0d1026d31562b1862a98a70c0c19c4c4588be02a2620c6d9187744241574c2f86221d443bc8398985314bc0ef4c27841a08ea154d0430d8d0a9e15482a70d1d308e3e586fb0db21e5403e8c1f8012104a60cd09922bd302625e813697f3061c87e4bdda2be37dc0cf4bdb8e021b1a5ebc15f03dd2f468b1807c979f1b2c3a74bcb80a643f25e4c3a5064d2f0608d815c855f06ec08a915e85570abc34682aa977b0f3c212840c9667016408082a701692cbe35382df07212cb681f855c96570ccc1ca838896530f3c2064acf8cf61df41cd43d387aa0f4c3154ac788f61242489c6ab20611c96392873691db0414475c18311d3014487e472b8e56410c0ab48e7823623860bd813e919b059c46648cfa232055a410d1350831207608a815686f3019c1bc46998cd21a622c0c0710b011b3e23e86ce8d9b01a4366481b836e440a40cc0932345205e07b848e902b0b1c90248118cd2451a407c08f2355) (ReplayFast.packedGroup 6 0x45162b691448983141424d84c0a14f429c34a514b83fa452a8f6c12f1be5479627f81ac8ee30d043b851df836e477a8f1c2350ad1306660c81dea3c346548e5908c983306dc0878c18990f321c38251df81f239fa8edc6ad0d1d47660db91d7821e457a8eac3690e8d3eee12f8fbaa3a701c400d80271b1a37fa360c09304021b021a1c0db004a0d0c0d54c8b808603b464546258c4a13323fdc31b0ff502ae14680aa9a47202432f43db8bea0f6a1d9c3b31a4547461349006a39b1d6418b51c1a1220c4a8dfc0f504c20aec8dcc7cb1cfe1b640028078a36708041bc514185824502697c25f1a5d1d1e40f89a0845f08bc17487230e8d46ae8b8824aa29709748a550efa13e10c239cd0ef04df09bc39c51218a0a44828d3c5ff0625468e32c86cb1001467e3c89137208644ec006915ea33714e42db85588c33189430c84dca3330d846ef5191858e485a8c7c6551221463635d8f5aa3131d4418b4e298c7238a28c2c1671e5546062518e12a2b718fc34a4e6386360b1c731510d86d2424a873c025003604fa7f1c3cb08753f460dd90e69f4f200c7c8c75106213b0e11387ea991702a464581369b1f005c0038d8e8abf16fc2af48d78a061a62454c8d711513ad636c90f10825365e6cb80a8985f08ec456c5cb0d1d20c641888ad22fd23ee1b786d9048e1f2a456c59500de006c013823b22b63eb42cd88bd044e23f2418d17f115a1adc886864f1d6a45d441848ad8b3622b247cc301185d22b645688d1048a23de2c788fe915b01c40378029003623dc25a8ec3115a3f6c193859b11f614bc7c881851e9a12f47f18595081922b62cd847901ee18cc25a807100da2344456864f09ba12ac24c8595117a01bc014801b004e08ec47e840d11f2089c7d38d89878a3622761c06f00d6006c013859b0b2a22f411d88fd044e3b0a47bc59b11ed3ea67d482631fa123de8ba88f6979f01c403684dc91f3192445e88fd11f20c0411385370cda2f3c188517f8b36229a8adc58f0b36456a8bec25d04be3b628bcc829062145de3a582e8a2e7037c06d807100da45cc2944eb79d6e059475251758c9e244275ac025003624440a289171077166c41d491780de01b403589171d6a05c4791491780de01ac0b581651d452446038806d11b3128c26e48319062164c41d88ad91ee138447d4831906222b446c84e111af244412288d691b323641228916915b22b427088a891731e0c1f44831906222e441a5173895613728b7cee102d23ae28b6c1611d7145ae8b5816702da3c9a8b5cf3502c63d72395c72b04a145a61b687f50732459e3be88269173091442148b586fe0d741de48af915e20b2450c8a1116a088411388b89ef73dec8ce516184c2097c7db515d914e456e468824511fd45661bc80170831443e345910ea2ab1b7c3c8915188264536004807aa2970aec1bc46cd8d9a092a8a4c6250c5208628a3c35f06a94516164824a97a32f443d1513f809e03fc042513d8f0a1e6a89ac48b084544ce2c1908aa25f119c896c3d1089144a60688521072513f627e9010a24f0dfc2909010a2471b4c85f479d887a176c3f7879c903b06ec40e5117820202d2867c4ad07be18aa84dc4ff2045413616082509f7306fc0ab4fb3837604540b08bdc9f5f03fc0434fa184da1cf43ba85da873f0e7c2ed4f8b8c56121c1ef844a9f0b1f343f085ac9f0736642374f818fb61d3a7bec9ed127e04cc52f48af90a604cc43b48a1914222bc11088c4914308a411188a09ef301bc12a802d01cd3d8640187d10aad3d6e33a835d0d1d3c5635e904c9e1f014404448d58a72155a44fc5fd0bfe445a444c1c51d1522161b6839a814718d4051487f9f9a3f742d48fe090cb10cc046c08d10c91b5e324853b0dad1e3e328878e85170d94354408d8516023444c4875851a3c522afc2230abd217e319909a90a300b485f408d811a4282145c85f10a20a2c866887f11aa190c317866f1e1a21d42838c1290f7200c32d428b90a20a2c442887b1112224e786887491130c14317850d112642641b8889f0a2221fc24d901c90e31ebc260428b90a20a2c866862f0cde21fc28188d50cf61d64438888910ae08a43f54871a19a21fc281862f0cde235433d875910ae46740978e0f10e123562dd88928517023442f86430c5e19bc04b809b10f6142426f88570cb2200c3a887e70fd60a441458f14811b023446a4f0d8b8a44b2784c3131e0f1d64406865891ab10cc42848b18b9e1aa2451c097003a026c016823b0565223e04b809b05620aac2e590f4909b1564414c7d50ea910ce1b0809701360bdc867443186020c4a046c08d10c909f632a827c873f1fbc8d24241a0ea1faa052c62f06e20e32046c86d011a0e941d888b0814740f43f5408d90da0a0c893801d005a08d446a839f111e448c06b802d217e027404b808d01361aec89485c50b86224c4518faf1f6a3c347d08f8b1ec20aec42f8829109a21d42188433014602940db8115048243b246ac39f2246035c01690bf01360ecc1d191290b86228c7d9885e918f200c3a887ea911f448c1cf80d7005a42fc141809d012e026c04c8f091eb63df47c2888f1ef20a347c083b3074644a47c185c50636115c46a439f873e0eac458c283003a00b411a80d7217e025c04d885f109a215c1108f071f660cdc78782871f71228e45182210452)) (q (ReplayFast.packedGroup 6 0x4c7609784caa63729f42858a58a63327ac28589e49bcf424c0cb8de687bf170c1ef501f85ca407a98bccbf0a0e329a6e9c5c71ba54c562dc85b7193d4c4e31c85c3231949b6936827aa4bf170c700844f090e497c1ef531184524bf2987c5c724bd4c369868a5a8da31b4432d530d8a062972815c5b720562352862d247218a1a52438c5bf0fcd1f5e43887d6953308a41138a98a07f40fc46a530b84524102984d0bf0b0d49b62a3926c995714142868caaa46f48dc9234c1b8c82190c60d46958ba2191434a51a38602468a983c3e70c094c161119016a60714142848a68a59704cc44f4f4589be4b2a7a0cf391e8a15b47a05301806209ea97fc4df18154bf61108aeaa5f7089c55252f98a12280a3e2c7c510014bde29b8641202d4bd618086490d954bce2c48a30a5e346842fb52ef821234fc17e52ed826624d27d3c5d70baa043c8ef47b19f4e4022387c50913d505d63d8870f02e94bae42692dea5d3190432d52e785c24b962e785f6a5c70c0483452e184524b7e1808310a39b473433d4b438b6e2d0a1efc03500460f7a923c53b0ba216b25aac5bb0b722c325a2cb550b7e16f45a24b5596aa17046584b438b7616e45a151e3859a491a1efc3df07a2478a96ec5690813165c20452dba5b2292c2858a5ca5b314342848a4ea5af016405b431590520c5296ac2e105594b4e26f8a02a47b137c44fc89f24794b462c489eea5070db494152cf8ba24a5a966c5b90b6e32ca965c6330e614b262dc85b714a14b1e29d8a42a58b112c961c4870bed4b061138e40a57f16f47b04a7f8b2229fa95ec6351b714aee1eb848308954ae624385eaa56f19ac29c85b7256b40fc2ac4fa786023e9a7c2c66b0a7216dc7c252b38a864ac632a862a9ba719d46e952a98ce24aa2957d19d06260c045e652ad88021322955c0e307211f1e29887c70cb14aa6329862a9c7b0d8471e47d38fca1f4c46a52a7823a04fa952c62f0c622ee2951c36724d14a861b69268a53f00cc0118144a53b04bc189529b82660c4a32ec63f0cb946be8d786588cbb04cc32e4db78b6e36da94cc3311be94a5e323836d0d394a56321865aa52737642fb52918caa161a43dc66b0a7619048de887aa1b718d486d528fa33a42444d0528d890e0b641408035218549969328824991f137c647528b82b200da944c1c9250f048c0d6523d8cb2200c3a887ad24794a167d3865ea5071d4c218525d8cd2497291bc63f246e1f92940c8030cbd469e3f387ab100641d48d3865aa4ff04cc4a35189a312200a93ec037061649ee257862aa4f304cc4995277853e11ca93ac0fd0e4d389631b8e24a4e7008c11d52718af613c2937c4872419421601380dd050138f631b8e3c867f0cfc84287ea903f207c32c45b38a7617442d9526d841215a2935c759062549a66e69008a4cf10141198568a4cb20144d052638c5e18cc5d552618382039a92fc2f7241949763f3925b9006268292cc1331279495e26f8a46992f137c64b525584760ad26fdc6311bf5494e0ec892ca4a3083c16a8280a49f03440678281006206aa926c11d028d492e0e081f4a493082411d524785b217da6fdc66b0b6e37ea91ec4c30c120c4a6fdc5391bf548b6334863f1b711cc6398865ea4530ca4734521589be2e3a4b7c4df09c225ba3cec47f0f39392e3238e4a9ab307446ac40b9837a02e2905c0f72439443e344910ea2ab03dc8aa4e8983a63a221bdc2c306f50efe16383be8d9f03dc36752078c4e48b2656c109245102ae04b8cac808b011405546c180ce1b02837c48120dd31160788c44a0bb0b4482e481985862062407c03b101d0e36317838ca3cb084412b512580c24852882c477241542a60e692069b8b07348f24dc18d7642a22aec5b70ab936f61b687f4965f074c5974db1820e178a3fbc0eb0fed1fce1ae87f29b5f024433980951b82416c6de80931b6246c46d791051b8a187c30b923ca16b19d406e80db005219cc06f90c3224913f60e684fc8ee30b5c3b84faf8d6a42d2027c04f1f5d491619290a09afb07346be507d8d5641f22d8c53b0b61490e2b686cca4830244049833ea47f123416c80e6a47b15b42c3888ca47718d433787cca47304bc18b5237900a196a91ac207217d48ce11185bf1c8148c61678258a45f00c400f823aa3d347a400180112035341e3298d06a45b0d541ad835f0f1548ae08d801f006637cc2065229876207d2913c20704ad363e07a86cd9b1e1b32911c48d03a61a9c294504d84024132910c05d028d487e282850d149913f609584fc995b01ac07f8caca43b14bc24a521ba1b2055290cc1fd058e09226c1c0ff1b05485614b92138ace082411c5211839a0522907c62b07a6152e2a58036a14f18fc853520d8d7617da905c3c708aa10ea904c39307220d7482851358afa44d23b9c20f0ee5449e10b82809f77072c1a782d702460e248938db29f533ea41308fba9a1b070c0808d0ca40f121427f8528a40b481490389c1044e274a903c221044627b2902c9a3136e08a44d25203804604fa900c1cf072147fe02d80b4a3fb117c02380f108f20f14678878d226e1e0c3d183e909c2123a876c091022a06ec87651fb878a11e46a986e9226e104a8fcc055085602128fbc1f11e2a07ba8fac5bd0aad3d8632085371ec2196a8f9c5bd202d47c629b865b10061f448de86770aad) (q (ReplayFast.packedGroup 6 0x1af4723519f80ca467a410c56d104245129fbc04100f5406e0b3915520861ff400a800520353f460488fd090e3014c84742f58c6221c2177c2f505de039a9fac5070f554d9635482d926ca0d5c09481ac9b9b373432d4dcf8bce373a9f9c2d320710e0e1c1838101cd4fc60f683bca7174e2c9e44c8f8a1e32066478c80a7df3d5c77081631ee54fb602a8088a7d7025c04e8470a7d3026404e8500975f4f2c26e412d8c3618740964b95972a2eba875d0eb01054f9e87d86da98eb17445d3497386d225ca62dcc5b18e93cde2a38f36a7cb3b542fb53e385660ad41788280a7c3071471a516d84d20a528b5d16b1d7e45b4753532f89464cba7c0c269237e3e042d753c386064f72112c2250fd53166337866b18b1312e336866f189549ee32a927a9f7b026404d90509f6b0da49e14f119e223ef41438fb49e6f170c79b48759fce21d47d84c31813a30c29efc1d306a94f761b4833aa2f71cd48bd8082a7b7039406982fc87bf0f7c8614c45808e31129ecc1c90246057219fc269067d369e0188da698630f4401b4c2d9862137c6165185889e15141e885689e6f008401a92dc9d7b3af479b91851d614f5e574824519854f568af800d0f953d7e17b82b49d7b3b0475e816d1ebd3b060b081631d814a2e0c6806d25154f4e2d4826ca7a30f7422447538ea60c42931c63524c54f3e16d8254a79b0b7c2f553cb8912108a702c6471c09316e62d836718414f261b4839aa7874dd472787eaa2c311142354be397c62f9c26f8bee9d8b4f247ac4c2ba78630aa5e3c369178d318e6318ec522c23e928dfc2210fd52ce606880cf071d2cde59c84df166d3b5606880d30bd521ee317887a98c7318c76a4c9d85ba095263ecc9d130e139463e4c9d89c6137c4c44c8380ce46fa615cc2b06e22f7a270c4e11905321626d818c98c7098c12e8eca98bf32749e58c8498bb318c62e84df18bd4f2e26f8c92a7934f247ba498186ce26029e4c1631dc93b567e791611da94f1e18683d2a3d301a48f453c580be05129e1c36d06d22f4a9e0c75f10494efe08f81210c550f8625683e0918f231c4d053bd848a41a298bc62b19cb049426e4cab95fa09146724ca9995232ac932d26522b532ae6559316888311bc6cc844120754eee18784c4a773345c26e535384524d4a5cfcb9f0a0e2ec29dbc0d1019e0e422d6c5390b59465e2439196a76b0b441c853b386da0e629d8c3e31ec132f66c987a0995332a42828507194932a665e850d19514ebe1c285e90d514d961c2936506a54d3e35d83bc8abb0c049a7431584520c542ae534f899604bc841454ba69e15622a4c6550c5615242a553058c864c126f3c80310021ef48068de709ed4c1629c85b726094d1635d8801101640343e490930a620d940ea9344903f18fc40f4d239a4615628bcd1790ab94eb61b28acea7570c0432387e8a7531714239473f8e7e1de29d3c5bf0b6e2d7a9d2c0fd09214e8e35686a89a471f5469147d38fa64e4a9d0c20123c30ae48f0539f81fa0afc85b51a38c86468a5a8c5bf0b6e2d42840c6ad2101465e04e9196a5370c0494d52fb84524bea9cec30b267d4bee97d8b1aa737058c7b75399a36e364c88253979b7a421c96f53958b8a38929c9c5390b5d4e4631a86990bfe420a895c227225540fe335903e9297088c4a5512ba5be20a4895538f84524e368bc912a99b319b43358cd8a20f1f3429c9106a717393c1894b45848a15c25a1cb4316894e2631892b6a70f015c0a253638cea4d8a916c62f24594e162428e009c6b414471a8354a7070b948b453818a1614245c9536786fe4d9a9bfc6690cd633ba9bec7e710461a6a9bdc48508954de633587e6a597190c5b54de58602420a651c1ff0d861cdc8ca4b9b89c64b2a5aac66b26b12d063218de509812c5e58b85c10b722d4258bcca30b762d024c6cb5517362c5a270c4e1131932463218641180913862708c90998f331c2728996a6ef0c04321831ea6eb0b941cc5215971648545c35373a6d60d4a5cdc5c117352e56285850317294dc61aa835701364daa9b7c09901360d5a9b6c4a325514dae184830b006d3a3e04a8e8ea6d3151c10c536786ae0d5404d861d26cd420e31a9082a6cf1ac41bf907706ae4d9616c86a8a6c70d4c3c5862aa3b718e42e191daa53b18fc78450618c7219d418485470c55394e29d85d11ca64182304c6090b7216ec5a3460996be170465d44998932182494e536184420c429afc77306ad4a7694e84cca6bb083411a535b84424b7a9acc64325794d5e33a80370612483a9aac3d1089d4d4e4d09351a02e200c3038f90a69f17fc8bc534d8cd218fc9a5c5bd182546268c4865ea693089c4dd53478a0629ba91cd2391c4139064148e40a61716fc9854cd7950216fc4eb4a9f8452089c54f4caf99ae141c2818cae99af335c2858ca8a68b0cb41dd53438452089c551534194f6140c5384baf972e141c5d7533fa0a20d5416b827a8e6318bc398533d93d6140c4f4533b8c7617148c64c138c5e304a99cca2b0a0628b26dcc62f1b71405680a8658a66f12942648e2107a24cd602f840aa66704bc2184c1b8c7e306a998c22115f14cbe32a920ea65b16dc2dd89d2a6570f8c09784cca653295c2858a7aa63b4c74218532786da4024400900d0fe94c9653a850b14a14c8e0978e20a64328b498fc50b144d) (ReplayFast.packedGroup 6 0x375227bc33509ee138c5e784e5105e1a2c3448965116640b4082895112c6071ca4081ef01ca25a417782b492d318e4902496784462c3a4b1c6390c763304574822717452546082808b12a2258a4b2c33502e2347431b832c92c743f481680551bf92546459902d1a8210a48fe8dfe89ef5194a344335866a18dc4a243358c72185434586370c7625444b2896f12d625a425e84b70976145c4b189710c7e143c4b3859112da26843a391f11006379c3de8961066a13da4a8d485131618ec4a88227132a263c4c949958c764bdc2db8994931f16444c3498b897a5214a43898f0c7e40ac4c55487a90a521c25b84bd290616444cd5487897612dca4286150d16145c2878929128e24eca2d89a11bce24c2a42c6390c763df24c7c63b18fa145c4c747f98ff24d12a29c5bf28a5520e29b86410cb647c4401830f0fa2156aa40c51501cd519631b84e328c951fe15d824aa8fb02c415a547ba1e21e02a3cc479204f409c9a2547788ce103aa30c6390c6e51845414d9781e24d1422b8d96a8eb18e431b8a82a8e70f0ca38c479082551be2128d24a3af06fc8eb510b8a6e442aa36c4251cbd51ae07b93f6a07f0db464b4dcd8b6e40fa5c3c63b170d325e3218dcc985b30b461a4c8d991a325c63f4cc3998613944c954698c6e18ec532499b89be138c4cd546794ca519609989f2905f18ec417546382b6071c0c654618c7218ec52f84df14e9517e31b8898a8bb1854345945c979f18343098bcea8bb3ef4436516580964592a2dc227118d2d163248b44a8b304746e252d586ce401c1cc826725a90f761ee84fb2185515e1bf83b8a8ab4844280428b8b9e0a2aa29c2290a9518163028de0a8a3161c865c6d32195513e13b8358a89b089c2a553f3891a4fca9efc1cd27bd186e122861a85cf50bc13182e6a6a718fc2df9352a89718eca24c6730d1d44f61e3843d227a0faaa23cb311612089c54b48e1894637cc47084c89683137c5a054458c7e40aaa21cdf300be132282ac371060a0ce2077c28d01de4152127c2c7049d490e2409242a88303ac03e46fb837203ec37d543f85b20a028b3c649048a4ff2442d167110950f657f8ab704522a8a5dcc22104462ee2a1dd43b16d20884592543b844e088c58349018b522402428c85101cd50be01f942ea2df00fc03d4f73a2de05cc0b38f72a87300c409f54378076029a470c11b00be2382a1ac11b2867017c09f5431890a13fc8964439841e10e2173c74b05cd15e62bc862aa85f098c03c542d815a1c22a15c6df0f6e139aa14c03b00f5509e182833aa84b07340d553918cd24e429e3c03500664f1a3c4c7890ddd508e53b894103b228c2614c0fb1851508610782d5217d2db608d8b6d02b9339e02881449993337c66484df19cd507e008801706f1507651b8a7d03b2251aa0dc3d126f5504e032806706451b262e386c885530c8ca0980650551506616e8258a6a304bc947454ba6a217ec2a55351a6a2196aa0bc0f522ee01f28d1c6352345505623b8490a14718c485185fb0bf24ad2a09c31f064606fc8af50b1a1624222a08c9d5083e2722a07c5cf261d503625784dca7f714e43ea87e127f615629a7c36105ee4d3aa05c0611861441e3189106a813171c8c64d8f8576363a83cc64720f21fd2a03d2cd19d232ee2de8cba849b018c12654058da6095aa01c5831a514f9e01e811101e6067c9f3807aa80311e4678534588fa0f2c20951c1822206d40cf51998246371237ec03d0df90e861d483a10d1d45961e284bd07d12106420877883bb06e40ee50878b8e413a7b0c0f500f9248636f807a9137142491e40df8c9e037c0fc88811136225427284df004a006c490813f1be620fa490c06d00d60ca40c9491ba10e4672484cdbd22ce4f22483c3291ff1226e44d940091eb142c3f3489b81be21a4329863d0cb22004806885b1b7a226a420c767106920de95f8840906b0c0c19d461b860a0c7a0eec0f303ba459403d40df8c9e20d430d88cb0c9e238c18088810ca6249433480df01b6240c67a8df3121214a4097850b1c660ff448d85bd2105186e41a86530caa186c44080df01b620dc47a892111be23fc3348cf5120e14a42858e3307fa24642de855c91eb186c32a8653106a20dc26486532382241433488d11102183430d8f6111ea142c2ae88f50052006c20580cd0b6a170445b8361016e159c7af4f6187c642d420088fd1ec216fc2da9199116d470632980df01b633d46f98529025e38cc1f183fd268a0c048e092e8a68b234c95f88da906f037c06d88c90a5238cc1f188bd19ea0ff445f92bf118920d644094012806194c327863d280a20d441f88470a12137c40f865906e220dc1ae9344a80b5014036806b004a006c0a3818ca80b075431e87c790ee142426f87c6a8072204a0080db019a01b403580250036057c272814503e23af2a00c64f11294ffe3a8866f060612643654edd9d9615b476e53fd860a0d9c18f53fba61a086c13382aca7f318942b453af8c5213728aac47922a90dee0de837aa3b305848ec53938d5a4eba2d6c5b70b594c362db9392a3b719c48ed5303a6064c32933c5cd24cd23562db88d49bdf17246f740ab83a602aa022c0ef0089312e3348c4a98b319a462c52a58c6a4a9247dc06711f51b5e33586d6888f19b422351f18c6247c2731c0671cc5445603291149c8f)))) (q (q (ReplayFast.packedGroup 6 0x2b162e38e248c4b10043128dee953f16dc89547d991aa40ac3ec85ff24d52a7615982b5210a46b24caca190a1228524c9c0330962263ea1285009317405446a497194ca142453d496f8cf251324b6c50914bd25a650b850514291abe33886ae92a3285c2818a18921f0d7c455827726e522ae01b81a926e1224e1598841820602da403c547046237ba372d34714f118461b488412791183e24484dc8b3f185434586890136025c7de82b101190cd630a868b005a026c00e80971f7a443c04641dd979e0cd4097860d0c26167c30781dd032208fe21484dc83bb08fc0ee8611038e32b2308c60f0b3e18343098611083a13722a5c5bd0a9518460ee83350312183c2cf815f0c1a1a0c3448613038e137421285f70c2251bc68284bd0096043c3728d21190e475a372c6370c761a241b282df0d4e36a467e847308be32943a38ca68c23183c2cf86130c1a137420f86830d1217dc19a815f007a03dc03d81dd066a057c31b832928320e541d286e50c211c0e1d28b2e8dcb1b6437091090e9a475c6c58d9101ee098438146119c92386c07a82610dca0aec36e460f847e18ec4a88a3a840707f410183108bcb1364216459f83ba0cd40bf817d1a3a057c01e80f700f61b8c3d486d921e21364730847928e64d142488e6509ef114c9bd423f83ba0cd40af852b03d6078c0f48bcf047e05fc0be8d1d007a179425e84e70f6e1b7c187c0f700f508fe306861309ba122428b861103ba0cd45e781e903c607ac31c863b047e0c3c27b8c67199e4e5c60144f7866a07740f581e303d22f3c308860d0c26145c26e8489047e0c3c31d84f70a9616fc2db88070c1e167c54e48078c763352307c6150d16183c341863b0d124994a2d85cf100e17dc6ec8b5089ef08fca34430f8c7218dc31d830f199a089c578430f89ee18e430a868b0c76167c113890f18ce333c073874706ca0da41878c428b3f1854345863b11562b4457980e70e8e0d941b48ac5061f09d41a9423f8a2e184431c84b70976224c187823f12ce167c4d04967950a089c4df459f900618e431686690c7e499492e91bd0b3e154454048938c6e12ec316889328ea4adc546489383ba0cd430686130a2e184425d84b7097a143c26e8bcf03c618e430a868b11262a1453589a11bce231c50d48938c5a152c95b94830b7e16f4a08889309121a0c3448dd90bee15f4543490d8c86427c96f461183ba0cd40f481eb025e18dc30883290322183430984dd0852021c02a8e5f097a2e1a308c1dd066a05f40bf81eb0c6e34745e781e903c607540af863b0a2e179425e8b7b1756259c81f8bac8bcb517428b86150d161794a3694811cc20adc2878479250e03dc8f48db51c6a06f41c58e5a8bcb18e4308860d0d0618dc344859d0a2a039c26c85e525e2161a0eec6830a660772417cab31766088c58841dd83ba243431b89eb09be27ca191ca9f26622d4a0eec969066a20bc48681dd1c160c8ca308227136908fe31b823f28e90c8e31b852b09be518411fc22713790776097818d02b60c04a2e8637032a0ca409a84bd00da052c0af861512da14ac26f925728c23e443ae81dd0bf6191c2ad8a910fb214843ac92890fd61fcc51041dd8c6e26f41ca86390c221a2c341832106460d9411f8245077a07744b88a8892db0c04097818d029606544b68643131643744da832106ca25ba4b6c3010c6e052c53d851712de25b4548498b825e06340ad83010c6e0654194839528ba04d4036814b02be18e4308868b0d06190c86e832106460d9411f8245077a25bc0ee8a7712a225c611b841f25221234177496992d224324b7c6830d1618dc19483bd02b65174036851520e507766878dc703ba37e24b4c63712de14ac4b446078c0e0c424b7c6830a6612dc25e86390c6e18ec5f18c0b181e520c2c88c0c92d34b4c505490d8c7624344ff49678c762d92486c335025e20bc0ca818d1c1625a4486806d0296184430a868b0c6e18ec194945d12de2eac0ad86430cb62004806875b1316259c5d6909306e249945b985cf06a650849488c751751259e341868b077a18ec31c8ba51562183429286a905de259c4b8498b8c7618dc5d5864306ca1d1c1908bad060a0dfc5b9496f92de51a24b8c639091a0bbc11b852f1b8d25be1808335025e20bc0c68637032a0ca40a586430cb6200c40087510eb60c841b292df269e13de4b786390c7613dc54e496f8c7218ec988490d80da052c31c86110d161a0c31b863b121a33146608ba302b60ca460083010c8643741918321047e4f5c1b29291077a12341779453169525b61b2907892d30cd4097882f12c713640c6482f866a20bc25e860d0c26258c214842b2192397a4b1c6830a66254631b9257147d20be19a86390c1a18dc31d86890c2620bc4a88dd503021374214804f0b3a34f42c18dcb12c635dc6ee847308be31da4b1cd3d04361a2c31d86891ba20ad4146825d15392546705882f0a5e258a417c33502be25444178df50302361c8ec870d0f7214bc273482f8e8618e4029823b041208dc41789688e8718e4029823b041208dc3458689009e1d0c1584969866a057c21589650302397c730852f08f2139c67890f10f652596306861309b9254631c860d0c2637546e38181046e014c11d820909ba20be3458689085236c402782b089ef089c5a643358c6e0cd40b784f7065a) (ReplayFast.packedGroup 6 0x1c9c1df863b05f22fe467381831ba92f3e29190228e4f0efc17b8bcf1a5a18ec67387269a5b34b45e782f91a6e068469ccf911cd134de0ea8d2d179e0efc31d818f00a2051a696c63705ee0ca25e7c2f7014e4052393c63706621c9a563c4792439203e01184228c1f381c0ee8d688adf043c88a40a78c6e0bdc19480a685e3024c5e742a388f6346a053c0a7012e0a8c1df863b05f20bc417b860f1aa615bc83d8d371b2a07cc407852b02c600fc68d903908f201c4730480f8a56058c01f84751a3515be0af860f014e025c151803f05f20bc417b880f0ade070c23a90dc901f18ec1df80a71aa601cc0c8460f814e0efc31d82f70c1e4e1c393d07b03ba39a2307cdd501e60a8c053829b1c6207fc031815f0e4e097c70a85f100de39bc23d860f0db245ba307c2c501260a0c39987cb04da06cc2d4860f090a3992393c15f1baa03cc15180a7007e0be403c86e30f521c9c22985f1158e39ba393cd9d016e397c011937b24523992053c2f7014e354431b8328814f029c6964155836e0552053c0f70b8e1a2c151803f0c6e0bdc141815f066234f405386e9226e458c03e825f1c2a17c47c285831cde15ac730844988f6105a151c0f705461c9c14b8dd10c7243d422482f105ee203c69e815f1a7235146aa93f70dc61ea4248847508f2474c81c4d4585461c9c14b8dd1101e0bdc69e8d3902be03dc31c863b00c208ec1038d450be2358423d8bbd0922355c3d1856d226e458c8a684149a7318e431d84531a72356e030840e9a73114c0af80f71aaa11549fb8d5b0db217c48788d61257611ec6788d56901f0a8c39382971ba218e487a8449077e0be417882f70506440c849845f1a72057c4074d398c6e34e2849c0f70c6e18ec85c87f702be1bbc1988e992125440e07b86390c6e18ec030840f08a642e43fb815f0dde0cc49e29093a0f61ea40b184911b2a11d42b74dcb81d642e269ec6370662354269cc3311cbd1c9e1518d4105ee1c9c0af8d2d8506203a393c63725310a8e69680f705460a6c39380b300b637f42f88ded1c124aec23d8e0312cb0f1c4b247279a5a01c407b82a3053637b4049844900c618e431d82f905e2171c05b84530be22ef4704846b08f60b142418727036636a2696c5f1054637fc23c80f7053637b417c8e091a5a34e470185a90796367422986f3092134e602d86390c76424a696c2a3053637b47048dff08f203dc04b84490c6e0be417882f71bfa0f144b28e031a5a01bc06d8de90ada372c6c44d2d890a40e24b2c455245216a4379c7a11b2610f2224c2f105ee112407980eb1b8e34b469e444988920efc17b82830de644ac4b28ddd221e35524b2c2971ba218e431b863b05ee171c1418061081e114c2378d391a7a259485c4d398c72018411d80270c760a5c6e8840f08a60efc17b82832206488485c8d33007a01ec37187a90922488c0628d39207613ac9f35223892211d40e6860ea2573504895880ea3e3017c0a346f3889218e431d82a31bfa016c379909387a251da379c449054637f402d82f71b8e44ac1df863b1c061bcc03d803d028e35a2379c4770dc61ea49058e0688930bc417b82830082424c22482a3225601ec8b186e30f461bcc9148e028de70bdc151912b00f61b6408b829b1bda0efc31d87a9090a47c470084530166125c24881471b8a14ac23d8d691b5638243799223066e37e28f8c4eb09fe47c46d5512b8c6e44aa8f8c1b50c764f9c6b48d5380ae051a224c28305ee0bc4849804107c60efc31d85c708e6354c6a082972206374403d86e30f5247c424692291ab6112427584ff1a7206d49f392211a6548a622a9414a3e3358423d937b092211546ad4d53877e0bdc14180410c6e443c6a986e922c601ec895c15f2531443e40791038c76057c0b68e9920f5424e02086371b8e34b469e8d530dd2458c03d896582be0cc46ea460f8c721a2c17c85c71bb246b404b9102877f18dc17b83290c1e18ec0a1860f0236259417b82f90c7248bc6fa803f077e00940158dd9212601cc0c9509388ea424c0af90dd83ea14ac68d50938c76050a1dfc60f0c760efc0af8142877f038c307811b023a36d431c922f1bea25940398025005600c431d82f1077e41740c98142877f365472d90bf1c2a097c0fe83bea10b164412a460f8c1e0bdc31b92288c1f259403980250056183430982f703ba41eca3181590c1e376283dc637066235ba68dc0f71a353e460ee8d6e92cb007c17c82f71f2241ec6d8815912c941ee17b9014a05b0614816503f830a34ac816c1dd1a01405631b83291a393e4687e8de69b4b36942484f8584b642741594de78c6e0cc468e4dd1806a008c8874dcb8c76057c0a181ef066237540b68d6e9b1739fc8cf8015082534161ac81cb06a525d64a08a61026627ba4b9c97312e933f693f89f4978f2f1c4944ccf8a1226c25e3c9b503b226aa0d5c12903552b4e1b68bc695572aac54c8ad2998b01540434cad820e022a652c4a32561321e04e809b01320d6c314850098cf17246334c75a01241ec8034c6788024faa442c8851b79310e1fe8d3a980319cc06c80d5013a02641bb4bcf858644525d5c289050e3cf25d4c6311f091a5e1b48696970f3e640b38f7096f70c0c9c54b73a26e4d125a5d13708312bce04d809915e52c4604d809906be0d5a579c35d06ad2b4601a80330619)) (q (ReplayFast.packedGroup 6 0x3a6c87e8021217d424e06780e1217e0084849815f21fa432c74d509381c209642c180e104b215fc77e908d28423bcc04981b31e061204162822d21263bb2876c1691e0143762408f02a11b038412c80e1217e081c7778ef7211a163c194508d9d363bdc1318ef507620e8c8468eeca1b342fc77850cb9e0240640b981c31dd9424e07d8d8aa11b3a6c0798ef9036603840319235284209647778ef30b0615fc77e8f0309023e848b1916e919b23347755053a842024c7794df7858a3c0c15c8ef50afe424a6f5d4211de533c656387a90e19199e23c87a3226e33c2116cdf71dfa37ac7819053045a199c7744df7885237da829c5f11de937de0828df6991f0cdc0d144219e0611ec07e856b056e13647748065037e1cac77882d51de642343f785db0b523bfc210905a8e5706fc032831b0e5644ec888917100260942395c00d001e1caa40ec0fd056e0b6c16b8ef11de6105c3b88eef2282414c22844218842323c26c8ee926f615ac27f8eeb103a3bd404982b708a6432a40ec2b7059e0b447788ef904020c6c40e50cb8376019493a481d84a2436440e4c8f9e06120423f8efd1dfe3c0420f905b1be6143c290858f18be17546478c9885d30ae414282e8a17311e4854c4d91df9424e0838e9b02123bb407480d121263bc485c90a904a942e607481071d36042477690931de203448658efd21720952865c1091dda041c74d80e9203542e607481071d36042477690931de242de69a8d33130942a669a8d3308f2261477e50938126059c0db82c104be206c8c8847b1dee3be478183a3165d42160af81671657057477442e785720a141738b2b2329358e0388d62a0f742ac7774d638912074c745834f249d34b60298eef04ba3bd46968ef7020e022c0c48eed00ce008c89a8f0305923ba40db808b02be3c0407d8d630a5e11ec77f8fd11dd6399c247902588a6426a733c7a30f3e44649ea4d6388ee025407d84291ac6022c0439029004644d47818e671de2019c1648ef703023c04774852f036e4092733c4290b06399c211503f803a02740658eff010e10a47c88efca06701ac08380e69f7706e415e87ca9f43024c161913a9f2303ec5b987a3158e3c027c2c5f11e0510e615b82b905760afc7798ef108723c0a78fcef504c603f415f825b05d20a147794e59820a3a6c1318dd1807e393a391c47b1e0508b66e88ef1057604140348d631df60f1477b85d920663bbc01c81fd04ba11e407e940121da1e343c98eeb22861c8c863824906363be411683a51cba3bca6e8cdeb1e060b742bf8255004237426f5c5cf1cb23ba47c28ef51bd63c7a7c2cdeb1aee3bec2408cf10f26431c08281b1011643f477780211f0a0b3c8424f859de20b242b681fd04a23bdc18d83b11df23d760e28d429e3f041487e810523f23bec240802319e244dc07e87a30922114c9bd87269cb305f40e18e591dea350c737c3b11ded39667818481020a05f48fc8efb078a104c89b87a3038603f424a852b03e1393e07b807c9bef022c6f5c1891ded379e3dc84e89ba340cc77b4451850a11423f6c4171de2081c3f69137089215ac12b4d95a46a3bba6c4c2c51f410f7624283dc9b0b109c6624d67812646ca6b0cef31aaf3974775477184ba3bbc20bc56d090203f41a58e9b1dee17647808eed158e105c3d140178ada120489b91710832005c8a2434b81fa0b24130924284f306dc6a241fb8576019c1bc914b216e07ec1008eef05063bcc3b88e5904f20d2c99f4d558fde1e9a6a8ceed021606e46818ef89a8b13647744d3d9dd2406490b47978f2e3be40de81bf1dd646647744797890a13de35393cc88cb11e423287ed0f2e44dc3cf8419274a0f0c27b4465890a027403781b3057e03f423c85df0d22119420c91370f464e9424a84530a564dec85480331dd606f40da81bb1df23bb477482db01ce48040f3815c88cb06cc69a8d3307860f149bd903b1df6119427f8eeb037a06d477c8eed05b60e841c84d3780ea3bda410c2631ddd1b061cb8ef8882f44dc20b407580ea3bb437b817f02463bac0de8bc91df101d60da81b91dd63be49ec815f0302136474d8efd00ea44dc8b1915080eb134c26d8d351a661d2403a90cb1de101d626c8fbb1de63bf49ec81811d36057c03a8f03165e0e541d18ef504c20bb203ac07520de00246c24075890215b41008093059201b40338d351a66208420c826104be1e3489b87951dea3bbc3718075227634dc0af817f1b1201ec7768efb007206d40dc8eeb1df2026409184db09a60e8c1068e8907a600da03ac0f300ea3bb4360810d0ded34de9ec8eeb036a345668a8eec9a5b041c045883583023bda116c1ff050a08b48ca8deb1069067640e8df7033915d62bd857498fb109489a4c6fa6ea393c9b04bd18cd62f42270cc7d09c124f649c893d09be25125a4c5bf0b7a2d22628c4e309ca3302612cc1718de0d9c6284bd99a5a2f641b88c249a5b0db41b48bcc930b134426b86d292f725ec4b949818b0a50624bdc981130925ce4b9897a9a173e7475f816b1eb9316e6158c5a9a0b05ac0b881731e3d311e1af8d04932f33f44cb4bf99256273409989c097a319b43378c468e4f117c22a8efe877f03dc5e89228814f0bdc0538727077e379c685903f014e34741dfc3bf0e4e18dc17b8bf9066206246b381dd1bc52fe67348f91077f) (q (ReplayFast.packedGroup 6 0x3a40848e9b1dda059c0db814f222a048e8218003124102e623d8f030b0a0952033c03104ad005e85480b9002e3c0c16e8ef105b23bcc100801f01a20b4c77a837b02463bac16f8ef9066e04941ad8319024e04340188d351a66424c03381a30e32472c40c82830472136c62a40678172005c78182dd1de20b4c77a8cf100ce444418c81231dd602441388479236d09c627580b9002e3c0c16982df024a048c16c835b1dd63be47798337003e034477a82dd1de20dec8498ef7040233c42408e9b01ca00cc01891430f06206413882830472430c2a785671dfe3bec1e5843500820faa240c18121f90dee13088351d35005e05c80171dea0b3c77880670632048c775809119e20dec6a881b3236d0dee0918eeb0172005c77a82d11df20b347798337059e3bc4100831901ca33c40868033228643ec13881a30b5213ac8618efe802f005c7788125024e00c42bc8256802f02e4068801f002e09843b88e9b0bc63bf21a0c4290845005e6a891110632019c0918eeb012233c489d84d9002e3bf218cc0b901ca03440918eeb19e2009401580bd036a06f47768ef91a0608b482e82db1e063a6c77a8ef104c213649218efc817302e41bd8efc81730d0478180b9005600940aa831901ce03a468a8ef102463bac0488cf10ada12043518eed036a36b48ac46a381d2111e11692431d350dee091812520bd02e6015802502aa0c6407380e901723be468a8ef100ce048c7758091024e049467880331a6a34cc1bd8efd0b0210942148efb1d363c0402082611dee3bd41d1905d276e3bb40da88cd0db21f2c353872286f700ac01281550632039c07480b91df23454778806702463bac0488cf1021a00cc1a08f030ada1dc42408ef52066417474d8eed036a3bdc37686cf1a2233ec6848efe868300ac18c802502aa039c05c8ef9024e049469a8d330aea0dec77985eb024a049c2ba803300621a8c315828104f615341a082f90b8e158c15a437b8246049405c8ef904ce1a9c0aa9208863306cc18c431d890a3bfa18cc47519e234dc24281231dd6024467884751a2a3bc4033848d1e0644ec89b8eff09123bf42b683cb083102e66ae848d1aba049c0928d351a6615d46b18cfb02463bac0de8365024a0434019803101723bfc696903b1de613ac64740b99aba06cc0918eeb012233c40de8d151de2019c0928127217246948e58d63239e33ec1b2810d006234d46988d331a5a17ac77986910d42080419b837b103218ac05c81a3063a0c6429a85bb088d358e0d981231dd606f468a8ef100ce024467890b90dd935760d98f0302463bac0de8d151de2019c0488cf11aa244ec89b84d920de3bf26a8c1250246120482f8efc9a5b0a048a3827a8af334cc69a86550af133c667882b71a2b00c485f4cf1856e0094015803102aa3bc415d82c11dea3bcc6788dd904f533c677882c90de71234781449388f63bfc39384930b520f1c3794bcf8b523bca5a5c1b300f526a60338ef301261b643e58ef711e73be40df8ee903723452360c2611ec1122e77d8efd078a11e4034809d0366055424285f11e06122c776842d00d6041c81991a1235a0b447788ef31df215b40dc8b4b1f41122e116842c85471e5477d82a328023bf2151cefb0a5e10a42458e9b1e0601040b982a2891714bc0ea81b3091601c417084290afa34a474d810b1df605cc9fb86df0dc61c843d48493013a354468186c103c1124e0d98eff0e4e124a00ec48b02aa0b4c819801d1b611cbe77881fd1dfa4514397879520dd2336079817300f5205616293d284f3467c20941c98392093e0118db11dea10e41168eed01f20f5c77f8095079e3bec236872708ee3c04297848f11e61e7c13c87ca83934f2c0e485831de1090e0aa82b7057e093a0e4c48909b23ba426893cb0ad608b477681551a6a34cc0e481b30afa160478182c91fa21cac1218eeb1df234b41a68129010e44a4808424fa0663bd2121d3cb0ad6136477481b704863be40d98d671fa23bcc6b18eea839311ec0e442438636486c12741c9a26a3c0a0e2c22d21da3bb20add3f71df5055678089a91de2056c0e98ef903a23ba40e38eed039a3a140aa8efd08ee3bfc0d9852f02d2357438687a9092e114c5e7415b839206cc0ad81c513523bc40d982c70e55073e7c28ef4836703dc07d910e82b715ac0aa8efd03663a6c214822d1dda055477e89a91de2038c06784231c5e008c77f8085012a057c0ad8ee91cc607260e98ef8836706cc4d48ef1058e091c1218ef9039e435446641b38ad6055477e80e3036634a477d41b3a19626a47788067036601049fb914b0db2091488487cb01220034775814f03923ba20aac155038b074477441559e0211e44d48ef102aa3bb411681c1038a3a6c7758ef901ee20520aac0fb19e205a44d48ef102aa42348955151863648628a6c15f0115435686a807e839f07140e78eed02ce3ba28a5d0cb13523bc403381b321fe024477581c9039634f477c512b86363be2684d0c306663422888c0f901ea443e776822d1d3542360d981cf03964234774510381ea50ba466c1c5039e072c77688cd1dd143d62c18254a1273bcc7778ef505560a1454b508d9d0a457a4d4d08d01c242fca1082111de6074c0e68ef91dd60d6c19b89a8a11b033c07090931dd243d484690bf004220d641a90fca1eb033c070815f2196) (ReplayFast.packedGroup 6 0x9c477882cf1ef202e48d0859112023c0a138c017003a3a6c8f3878d2286080416086cf0be23bdc78188f3102a0b448e1425188f2007474d81b300c63bdc1d18ef911e60c6c7d091712099093e0ab8155013a46847788efd003a3a6c2f88f030592090c12f8eef0be617d469a8d330d1e0a8411b90a50ace11cc9bd4243803a3a6c0d9924282af34d4699824327b617cc0ab42438be60a0c00b84751a6a34cc2f88f030bea1a3c14c82a11de63bbc0ff8d890b520c720abc3b31ded005e2f88f0302ae3bc42b68efd00e2055400b822d891246b200bc1b30be23c0c0ab8ef10ada3bf42b580171c5e3bfc779802f1df607de1e793ca805f11fc4b2401782ae3bc400b85f11e060b242128efb0912055403891ad1de6007474d804103663c040ab8ef108f600bc04e80e709b20b4480c89a900f500be23d81b3003a3a6c0aa8eff0e4e124c1e385a90a5614bc21e8eed0f3607dc8b1815f27ed005e0ab8ef10ad6007474d81550be20bcc78182c90ada3bf4038802f084a3c0477d8041091246b40738ef3002e027424983a70a5e3bb2017c155091200ba00bc01d1d363c040d9847b1352233400b402f80e2039c017842282af15ac918401d82ae3c0c00e8efd0852093c89a401d803a3bd421c81b3045a3bb41388ee91e02004623c81b702d2090c0088d8a82af007477a8439036608b477682711dd206dc032847b02ae3bf478081691cce2b1a121c16904a1055e21482711dd2055c78041c98b06068a00ec22d1dda40fc00e81c91e0500761168eed02aa007414b8efd1f223bfa0e4cd771df6041c1168eed207e0a8c8a6824303923bf2121c47b036608b477682711dd206dc7c883c5048609e2151cd77045a3bb42148efd1f22122c77f42439dfe12141214297890e0b4c81942719dee001c0aa818102b909460db827883f73bf477881fb1dde12343978f0283f7105c37941c5a16e43d20d1cd351a66261412b415b807e03a4466807d1dda098c0848ef482a7001c0af9183203104ae1309111000e05548b1807f02be057480c41279df6010413083bf1dfe1b8c3d486d92212098400384831a523bec26c8ee92032049c8af8dc51d09049e06281bb02463baa05fcee9037e34f205ed0631dd502e616e857f1ef1019e1e78c7c802f39bc7764007800e3bf423c8017024e3bb200bc12b017202f478180bf0366019c77880071dfa005c774806519e20094015822d27e63a6c77a8c2302a61e4c3ca90c70dc6068c0a6807e82a7001c77e80671de200ac01280bd1e064fcc77a812b045a3a6c6c7856b002e3ba46788065017206cc05f8c23268a1e5c77f412b817a3c0c0338ef1004a00ac0938eed045a4fcc74d82611de9049e05c80bd1e0602fc0d980171dd233c408681b7024d02f605c81b3000e3bf400b8ee919e2043400f802b02aa04ac77a80bd1dda06dc80d8e9b2066041c24290fd1dfe057c04a8e7e817b02f405c802502563bd400b8ee900ce3bc40d98cf1000e3bf42b6872b1df200ac1169039074e3a6c24293db20de097c77f87931dde1fbc14b8bcf0bb502f60038efd00ce3bc42b681b3002e3ba467880bd036e111c776412b800e3bf40338ef10ada06cc00b8ee919e21dc405e81b71dda08b41a58e9a8173019c77880071dfa005c7748cf1036602e4781856d0e563be4168881d1de902e60338ef1002e3ba4678810d05be0b6477c8ef3037e0c6c35f406780ce02e4775812b025215e205fc0b91dd600cc0188093012a3bcc05f8efe824f43b473f40bf890e0a040d490c2817b36b4a0f84188173005c0cb812d281a001e0938e9b017215ac00380171dd233c4012802b02a63bc418d8ef91dee02fc05e81b7037605347768eeb09120e9472e905d1de63bd410082610496440436c807e817f005c774800702a63bc477b831b1df2049c74d80bf017215ac0328cf10066007c012802b02aa34d4699815b038a3bd41d18391071206cc348865126d615dc2be862b1e0604ac775809123dd07166789111017e02e42b581271d3609846b38ef3002e3ba4003831b1df207ec0e28091072a355a0e2d11103f60bb400791ab0e91056e16882d71dea3bcc88882611acd054e2c180b8824f02e420f81c9002e071477440bf817215f439140b98066122421180171dd206cc05f8e9b203202e406281bb1dd6109477d93f70dc61ea4248845321361c9a091c04103660efc24890251dfd02e60198017017e3a6c80c81b31dd204348af80b9208611ec36f8f0327ee31f477d40bf806612241a040b9802e3ba4678810d0172457c0918e7e8173005c80c4007891200cc05f84230ad6005c7748cf103663c040ab8e9b024e054c80c8ef50e16410c05c90c70dbe3bc403d800704a1055e11681c902d23bb2093c01719e2054c38590432032431c36f812703463bc205fc01702ae410c36f82711d3602fc77880b91dea4064093d11127ee500c77d40b98062049c16780b8817f09c474d815720861b7c38590c719e2068c0ad8ef5017e049a138c1570e1a08b42138eed1e020a8c77a8127003a1c8a0adc017084a40640ad41a384c21b04003824882af005c7748157036e3bb41168e9b02a7005c774810d2032054a0abc0171dd204340ab4127802e3ba40328cf1021a049c16882cd1df23bcc0df8093119e06cc89d4127802e3ba4678810d004a00ac0aa80e72066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9240a6873302563bd41738ef3049601d477480131cba23ec0dd8eea829b01d477481231dde07f400781570db244041248ef7001a005c074801d1d36018c0b3814d1dda1f2c1d2801282af048c777801d1d3600fc0078075002e03a480c8078824701d400e8e9b2032048a0a7ceeb20c63bca091c00f002e03a40958ef502460e5436e800f02a5048e0958ef5001e003400e8e9b0026053c0a986e30f52048c77e834b165e3c0a091c01700ea3ba40dd8eeb001e0334065801d1d36001c69a8d3309a2055c0918efa82af01841e7803709ae08320a9c01701d2007403f8e9a829f04ac77a80751dd200746418e9a8257003c0068ef70746004c05cc0751dd2005c0848eed036e03a400e8e9b00c646e2007c00d00ea3ba400b80e9003a3a6c03182611dea3bdc08483a31dda059c0db80130f961b6400780051cfd004e04980911ac1003e00b80e9003a01ec74d400d80ea3ba400b80e9003a3a6c0318ef9037e003c77a81091dda059c0098ef1063634bc0068eee8027003c77a8ef9003a3a6c3b28eef007e005c03a8ee902123bb40b381bf01d2018ca108ef31f42458c5a5400f803a3a6c007826304c2053c77782071de1003e00b80e9003a3a6c03180751dd23be40df800f227645c488c80b91de20c6c0a980131f7102e600e8e9b0172049e01f8eef040e005c06890be817301d47748ef9037e007474d8063002e03a400787cb0db20344003815521fe4214776923501723bba007cef900ea3ba400b80d1019a001c0498095001e3bcc77f81271dde0824a058efb029e04ac36c910102a648d47784153863609220a7c01701a2007474d826121b104ae00e822d1d35049e03a8ee91df2007474d826320a63bc418d88a48173396400b400d801a1f2c88a86d9000a01ea006c01700ea3ba4074801d1d36024c0068ef3029e44948218efb0dbe4fda03ac0b900ea3bc49188655024d01d6854807521e202e48378f84824f01d487880170172034400e8e9b1a6a34cc918856b2246135477e90b9239101d67808017003a3a6c05c80751de21b640ad87651ddd01d63d986d9002e02e40848eed01d2007474d812704be3bbc77b8f0102e614bc46693f709ce00e477d84b5224a159c7798bbd05823bf423c807523d1049e00b80b902123bb4074801d1d363c040b9807e8173007400b800702161bdc77b401782ae3bf424481571dfa01c400e8e9b002e02e47788261222205540958ef91d163bcc093856b2282440436c815300fd049e0ab8efd003a3a6c00b80b91de2098488881c5203201fc6948126825704ac0ab81fb1df904ae0e481571dfa01c400b80b91de20aec00e8e9b04c24444003815504723bcc0958efb008208b412686d9012a003c8808eff0492120c7458ef906363bdc774815d0dee258a095c2391de6026c0e481571dfa01c400b80b91de20aec00e8e9b2222018c0aa812b2276025477f84831d16039c77c82d90842055c77e80951dfe120c69442398392005c05c8ef10576007474d911100c6024c89d812b803a3a6c00b80b902563bc2116c0411c9d07ee0df8d448393005c05c8ef10576444400e8e9b04c2071405f8ef902ae3bf4038847b08ee3c0c77f809d1a0507160ab90a8829b001c0aa815f029a2caa0abc411002e02e477882bb003a3a6c130911102aa0d2c0fd84791e06055c779809b05b2039c0368ee9038a20ac0d941c5837e071477c415781723bc400e8e9b002e098415d847922221b342b5834b1e0610440fd815709ee3be20e2c2df02aa34d469981bb1dd6026407385ef0bda0d0c34741b380c6308a0abc0b91de2024c23c801d1d36005c15d82612222018c6118479037e3ba400b80b91de20aec8888d368173005c888801d1d36018c05c82b705ba0b547818ef3012611ec0ab8efd045a3bbc10387ed036615ac2ed85a91dfe39f423291391df506ce00e8e9b002e444405c82d51de608b49138eee82af055c05c82d51de60b7478180e5002e4444a0185831df638bc0178efe82af02e416e8f03002e0b5477982b72222007474d822d1dde07140ab81c91df9055e0ab856b244d055e0ab81b2838b005c0e48efd038a0074208842c845b00fc131807d0dc21d3417441c5803a3a6c1318eef040e39f205cc017003a3a6c0e28efd017215ac2bf8f03057e055c0d982631b2906ce888801d1d36393c01c8009008200fc20a8efb1dde1e4c2b382070e9a174c11c41578db243c422440b9802e0b8400e8e9b02aa422c777803f04c6393c370874d1e3e1bcc7bc40179dea02e400b8ef10b0648c200bcef5017201c40aa8157002e11ec23b8f031dfe0b4c04e80e6802f3bd47c28ef5002e08b477982c10366007474d806304a2024c89d9171209a055c05c807102aa093c77f809d01ce0b4477c831b1a89093e77a8017045a3bcc16081b3003a3a6c031824f04a3055c1168ef304023bdc77a80b900e2005c0aa80c511e60b441d180e70be20bf404e8f0305063bfc2d48d8882af055c77a424f8b52024c1cf422d9dea02e403881550459090e02083be8173055c77e8017003a3a6c0aa81b308f2093c77f91e7226e1e8c05c8ef30136468477885f109223c0c81482c90486449412f8eee81733bf400b801d1d36093c77f8479036602e41388ef1058209443678d371dd109c60ab815500de0b3c42840b9849e3bfc77e815702aa) (ReplayFast.packedGroup 6 0x36f44118825104e1d443af877d042227b2109c283042627c21b7c361145e16dc51942e78a42094c2db8a8484a714845474213842636f441288270ebe1df4108421386da191c343868d0e9e1d4480687790d3a4b9c1cc421186024b7c1b68e0522d20e6c834831323b203e412e82bb1a9d003e255835f0d0e2cac67a800f1be61804a2a858f1c5d003e1b0832906be0d84290838b05ce2cac67a84ab001e057c10884c91c421cac9f682132456178a108c9930b6e27c41b78a8f1376516c50f400f96560d841af899b05ce14845a5838b19ea12ac141800f1be6132428784670422264c2db825286df30ac677425398c22b4c64d42119ff23c5c1088f990306372c76d42118a5e29d42db8a78801f0d841af85210716003c6f987ff1f82084c7cc82111ee2046c68b42138a1e07ca108ccf51e1e3b6c340828301e6084436c86db22121b9c3fe87f7021a3c5c059813e8423440c1b78feb1fae48c412982110426258a5a5c4ab28aa37ca595c2e713360d7c34384ab09923884290812f28aa4cdc21286011656295a300c64f0c021f72595c9e514260c0c94790bd0c862ffa173c99b0d0e239c71984010a420d8417342c3858e0b0c7e642e794ae29641738746958f3674155499b958e3884255835f28aa266c563845309920fd49bd48e7988612ac3278d3b1be61f7420383f511ce162c5d74ac7933616544cd8ac716560d7c2cb850f18592cae563899b0b722cac2cb8c9896570d8428785210b2e31748ea8c5e9237246c886472585721c92563c5b906be0d845638b2b0cbe2004290900d146644345474b2b8b72287a563c5b9151926a62dc89f0933716f42dc8a8093272f6461249858caa193c2ce497d81be45ca4bdc13b027a00da4b9d36f20ed1cbe0da872e8d9b16f436645718c8a15c2008c0fb0021259607d8ac692c718ec6524901888a264a47dc5bb22d923ce23d93a48f9b19a43e648cf88fa3f8a166c6bb059922b62e2846a914b03aca1446c985ee1b2243ac17916d921c601d94408f2b171c3ca48518946510a41ac63b265d20ae1c29364904301ac438481d8b8e4f8a40cc5b72719205623d939e8fdb170c96e47d38b764e3a3e6c63527551e5e0b28ec08f2b0d847af47938b6e1f4a3c4c35d26cd1dc62e2926e8ecb04046ce473380ba423a397c0ed03bd1cae09f814300be38ca393c287286d1c8e27f903a8e3b0b646e1471985b60962302c50b07ce137c302470382f61f7237fc6490c351bce2e792648dbb04f41ff84cc8d9f09dc82846cd8a1a4c1a35fc62f24b91a8e31c88ac8c97016c88b42398c7608e2300c8e109b917b6058844082a70d8435d81528bc72e1c76d40ef84ba03ba2b8c53b0ba215c22e9c1b9103d1616318863318fd160e6d3922087b32b441ec457d89ba046c9dc4579860a42c20b3cf8f1ece059c765417b894637cc264805f081600cc1e784dd03a205ea249c64318250c761bf831c8917089c21044818d620d74a2b44758cde0c148de44658f5a18d49dd91bc817b314c9ee80bd1ce1112623c8490888f011c1f487890151108631a87cd0cf61f543ac8420887316fc11487d10ea21086303855888330da440f441786d218fc844881f104e14b43be93c887d741e441188270ea21d9c3be83eb23391056323836d0c6a1a621f5d3c91f664f721dfc2370476171c8e243bb9f4a3f0418d8f64873f11e480d437b836e077a1a5c13314510d0e2938dce868319048a7431d8d620eec1dc93f30d51072624281c88633027c143887485d7034469f42e793fa29641b68a2685ab05bc614871d18110b4e3d586010aad0b361b085c72895070608e81c103590a8e08082a180ae02da14bd41d03e63e72149c653274509e6328864b0b3909c626f8db884a30d3c27e424f80a60222125c5c504731ae4347422d8b6e441a0fdc601202d073e414855a83930f4486141c58066480a0d1ca5b026627a20adc99b1985055e04e8485206d05569f781551e4e05c475c415582d60594753415385ee0ee20a7cf731a15053625192ac82570a4c3788310824f172c2b441238dfe04da05fd03d26b502f6175819e817309a482a407585be415a00ec46726a9005e08e81ac801f25cc4bd836d06e225f2006c4e11ead001e0078ef100ea3ba40038017001a1d947778df71bd5003600e800d0171004e0c68326801f001c15d82c9039d00360038017021210e477a400780ea005c074801d1d36001c00680bd08f6003c7818ef1017e3bdc3818ef8801b004c77a801d1d3609840068ef0817b007400980b98216005a006c0131dea001c00e8e9b001a2082009c00708f63e12007c4791dfa11ec781858503450036103801701a20954899857f21ba3bf2003c00d001e3bc400380751dd2005c07480d1003a3a6c12c90ab1dde098c77a81090b063bb480d8efc800f003403a8ee9003a3a6c003815f02ce3bdc5e48eec800f005c05e81530db21ccc03a8ee903763bac006800f1de2004c05c8ef501d2034400e8e9b000e05548318ef320f607fc17340bd801a003c7788013002e03a400e8e9b00c6049c87f4013800e024c048814e801f003403a8ee9002e03a4068801d1d36001c0aa800f02463bbc0fe81570db21ccc77b814d02563bd41738ef300260e94776881b012202f2009c01d1d3605540918eef03fa005c07480d1001a003c0ab86d92202)) (q (ReplayFast.packedGroup 6 0x145c0d18a37082a0cae2cd8a248347145c1b08a370d0e0d841af853302be145c0d18a351f5e06140bf8a0f06c2003c08a8a3506be146473c8517189606bc2958211145621ac4fc89e110ce28a44d5832b093614143238635026204d419d9055082e0e3c27a87bf20ea1d7c3f5861b044e28c42c58a2e882f191c2bc438f8b5628ca19dc6470ed21db43b790750ebe1f343e188270fd6186c27a869d043a089c1e685a70a810cae7968f29055e379c38641a386be0d84175874682eb195c194411582ea1a1c29981d50a2e0d7c0078519035e057c1b08e7906563ebc0c2817f031237cc08a81a3144622144fb41a38676068c50683671f123dd477282af01ee00f4821892083470da49e48f891eea3b943bc8777012204440d180f70ece403434d908908f617fc73f82c506710cee1088f58822b06bc5078a3713f20dc47c48f591dca00f407b83710c8e0c1483c9089022a06ec1578823104a410c3b3875f0dbe455419c831f00f251ac80182c104be400482d8e8f1f9601842b38bbc86571a1c29981d50a2e1a341958a0f06762f545e9863f214e4b9c8d7433b910a288a195c1d506560cec1b3926912122a4219dc32b141a1064505432b93f228dc7258a3485d708443cc4213828e0642108c213146e0dc44fc41a3837a06ec7ba4199842225820bac00f06be0d840ba8199033b145c4fa41998d0e277c4f0868b0d021a3420c89f30332050c251852d099106664ef89e106d21a444f4866d10a637cc4f386330a0a14cc28c851503aa0bac6d4838f27922b3c78e877908c21eb44f29095098105d6007835f06c21a2c340868709061a4428c8175167207bc29941758d0e14cc1af800f0a3206bc34386810d160d8424184170d1a0a0c0ea91f7020a0424195814302ea0cec18193c906d218445bd87770ea63b947f980910346403413180630332205434d4175942e25a450a8211033a126c261814b02e90cae0ea85150d0e128c26488511be604bc09f811f0d32180432e832b13ee283c1b68ff88d33128c345868109ae1a64315465d86062dec94e8a34867728ac514834b0675067650782111e563d64797836d0339120e32e84830a2e288a32ec51714e5120e18185170a2a120c53384a3099221446f9812f027e0c4c08d811f0eb2203432e862b11b21a662bb8d288cbb18f432786591521120e67e833a882f24ec49884170a2e251a20bc933082e120c2518d3b1be614b63008851038a109409f8489023e1602241c369060619b431a89390a0a14cc0ea93c9159e1d4c3bc87ad098215542ca893e882f24cc20c894483ff03e40ff433b9ef644820ffc33b067206640ff8cfe882b28ac5148a3513c21974499436fa8ce2512007c50f001d02f61b68746801f02f41af8521001e0dbc20a8a910a4229f45118a670cde14247a2441586c2003c05e836f082a14846f9812f146e0d7c53e89f514462834337919d04260c0c32190830ea23c242968e80882b1484548436f817a0d8420a8a3506be02f451084eb13e60dbc50544158956003c31783610a4219a420a841707d61f9c411915b0b9e148c28f93e90d0e1a344be9292882f10541b0835f141e4c8c20b841506c227841818483263e33d451244838cd2003c8414417882a0d845164415882a19a41af800f13be44341b4882310221a6498c89e719ea278a20ac35f082a120c2858509082e28545098cf51421120e20a8483221a0c0c20c88230ea20c4c09784bb1c422972241c35f1431105600786be82f70d9ca1340bd8a1e14841af80bd001e0d8420a89df06c20d7c00780bd082a1a1c0bd8635132a288c5078669102640346de89f6882b1a1c337817b082a27d44f389e10d32208c6de89dc882b10540bdc64f095634ec6f987dd11ce1804a2a817b0906107c69444158b360c0c31a866f082a4b6405188130cf6420c3ad91570efa28943768967137e28342c5872ba2ce2a2a376c4eb27864f247d98e0513f510565258a67145229744ff850b08291a66319870f0fcd02f61b0835f001e163c05e45e38606089c40c40bd8d0e143c2cd851f1202193c25584eb0846180426e8d8121a610bc05e8699146e0fac31a8c59102640342f1848b146243142ca8c6c8d332e0c5bf90c513e102f6217872b017a27c44f790c513e902f621787ff017a10bc53190c514c102f662c881f017a142453c90c514ed02f61b483030c6a204c33d91570efa1d64051919d2786490488d93c90d324df409881b5238203e41718645017a33ec44585d50dd9207e50f90c514391ffe5338c5914fa1424245859515091cae4df89b9218a26ea2f1cad515b61a5456b43eb9452142451642e78cae1672109c36718d5084650a81331261003e007835f06c2084410982e7141e148428785950b2e28545118a1914420db492b881e85cf084c108835f06c214841c5800f05ce0fac1b8850f0b2a165c1948c5d1ff10fae2908a3685cf084c108835f06c214841c5800f09d60d9c173850f06de165c2ca8c5f120d0dbe1b3830507d636f2173c21306ce0b9c290836f04221654007850f0b2e2ed490a881e86df143c5db42e78a4227d410982110a5616540078597242a36f44128805201227ca109c35f13ee1484506836113f2003c108821306d214ac2ca859714162f8c40f42138a1e280a108c211140a16dc504421186de0b9c14182130b6e) (q (ReplayFast.packedGroup 6 0xa7434386810d160d7c0d1829903fe0cac112859b13f5089619c822501820e3a112c59b148503061b3849b060219b431a864922ce09143ae87610daa1d7c3a88767237a1f7c413877b25be0c4c1129241200e14fc29e853b0fea0e640988e7105c61cdc39e86c30eea030403485dd0ae50ce62cd89ac8657166c51d42c1853a003c1af81a303fe285c53689b31402459c3ae875125be089c2ca8a6a853b049c1b08a3506c20caa14cc64f094634ec30093c7084a4f2a0ffc1ff0b36278a136c6311b9907fe09389f283bf1a347c141a3824e068c2c789f28347049c2c78a0b024e26f42c48a83153e2a320a8c3cf0a4a108a093c15103460c0c3378127001e077c1e681ff13f6310c67a826d0a06142c526426d99ea420c4fe85bd140907fe093815103be003c05e9303247a068c51d919d0eb22034974859114c1077e0a881a3024e02f48ce8759101a4ba453b80bd0b2228fa0e7c62f234d068e05e835f1432003c1af80bd12a2054409381a3039e137c50a41cf86be227c50a41a38946003c1af80bd12a2054450b866d142233d46218a13143616f42ae89f682a302f4007933d06c218bc1af868113c2277c4f5866f02a2139426f892d13c6279c6f9813b1a7633d462189e513da16f43f3875d19ea27941f184a30dba214c42b92bf13de09f441a89dd02960bfc32183670641054600780bd13d60d844f0933d02a209b449641518d021a2c1b0812706be277c00789e913c210644fa865313c2269432b89dd0652190c1b390091006200440687ad0eb61df489093fd0732279c12e84a31be63f1c09e84c90ace309a09cc10502a1049e093813913b9049e09c836113f204bc0ef8df3034619bc09389b1039e2984320865b10061d443f582270b2e297a0e7c00f017a4c0c2c68a5f091616dc5314127801e02f409781df1be64c0c0d1812714d226d40ff84bd0532200c32d85fb0c8229dc2c68a75044e073c3f54299817a1d443f582270b2e29d20ffd28109360c0c337862f0ea21eb43f387eb03fe1302136c1d904d9049e1af800f024e0b0429381af09be068c09c865706c2269c1948f87066e3fa414e829928423f1c7f7825d1fbd0b0609a81a3001e11644d9849b09be1424181866f0cbe4a1439888030ece1eb43de833909821554160445989be077c0d18303001e116494282270b2e29aa22cc4df03460c0c942813503460c0c113849b09be1424337865f0e62200c3b387ad0f7a0ce426082c189ea11742d284772279049e09780bd024e37cc1608a7d09be299a160d1d50345049e32f81a3001e0b0420c8303025e200c3a887eb1be6299c09389668583106453941278936197c942880304361eb426083e3024e150c547887b1515077e007813914020b040ef800f017a04bc6f9930303460c0c337849b0cbe4a14398880304361eb426083e30aaa29040938a450a8621ec52142c1825e37cc09c89fe84db197c40587c90a6107fe1f1821b0aaa29d40938a790a8621ec53b41df817a28fc0978df309be28ea0d1c35f13ee04e605e835f0272068c0ef84df1431077e0d18139001e0d7c05e89511432285c4ef8b410cda126c3d8935907c615548d1821b143614d409341a386be04e40978df31429061629d8b44827302f41b08139025e06146f98a2d09be28a20c2c0bd001e0d8409c93390cde190c0c28a2b13c2126c3d893592346196410d85510a6a200c51787ad1c72049a0c2c361027204bc6f98a2882730c14321828306ce0614804926921c2200c400880d02c2043c0db91d90ece1ef43ad877d0e0a1c2c88c9007284e0c7c1cc914321a21d3438f80931f660b0410080f923be09b40ef84370a0613d424d84510f6204e20c2c367025e02f41b08df3192e0c1432183670cae05bc49e90e503aa04bc0a581158652063a05ec1a3030a045405e84590d0e12ec1b381ff0a6512ee0978df30a2e2a441b7815f110a0d9c182852b22d241e407c81b71831116608a81a3017a0c1428b818508b227cc189874f201a36f45484459822a068c05e8517079a190c32d8801201a44344fa43cd860a4302193c759101a4a5205ec35f0346145c0c28115144602f451041ff83aa325a08ac1a306be003c08a818513ee145c6258a0d13ba07fc48d8a0a83ff2774295812f1be60c0c93183691402217442c8a0b13fe18fc88684e30976126c09881351046209441387e90ea21d9c3de877d062213d49e4911b079a07fa0c2c185064e145c5064327830a068c193851713ea26fc2c7859508b21d7439544598ea2259c96f4327830a0d7c28b859b186d06161b08faf0d0e11646f98327030a14ca22cc1a30d0e116444281d50a6511660d1835f08b20da44fb445986be0454007845913ee27744ff84bb096e28044d384c5201a1eec8ab869b09ea314c2d48a08898b1d3c3f582270b2a281222cc35f13ee068c0078a0113ba46743a787570ea240343dd87af0ef21a6c844911b0c8a27fc15f849b0a0a4e4427a84c50b420f1c22c879c88c7118c6e5452d9d5205ac79444c382d23a72241c2bb01fa51ac130917688c30e6c63989a0882f33f4533438f8b362842109c01b004a01ac10941a386c20d7c0d1838f082e1a1c19d8df3025e145c51a83130eb220344d08a36882f0c041818bc4882b4f2c30c438f86c2278219dcd3b0946180421283cf0b1e4f2a0d1c00f06c2) (ReplayFast.packedGroup 6 0x142c51c477b81a240ba3bcc52501cd1dde3bb845708aa3c623bbcffb08be3c6a3bac3e30edf12648d14593a78e102a2c2c789039a14842c2451d8d6214742c993f10e150d0e29283428b27146c2d244198d52187420c45859afa06b4185936288bb466426e41cb839628ea1d3c82908b9072e28b858514820e9c2c9806b0f5641d44f189ad044e4b7c4fd401b8036072a2a8c01b0aa112c600d84b0863b006c18e453d803614f22d5c01b0b551cce00d87328edb006c4bd42478036091a0abc01b02ad152600d85488687006c1a147618036502a03ac01b00e91d7e00d890e8eaf006c45547538036376a39ec01b24f91cae00d937285df006c177438380360e0a385c01b1b9d1c1600d93f28de7006c61846ed80364daa36ac01b26e11b3600d93568d3b006c907469b8036222234cc01b2071198e00d8e8a8cc3006c82e460580363762300c01b1b5117b600d8d028b4b006c83940e78036039a01bc01b006d12a600d84a88b33173c1b282928b27142451f43e78b9a38f20fcc50d07ce07e42fd85fd0fae47d21e2c6cd1bc10ece00d8f0d0b8a1ab428e8dd90bee17b46e743a78b6e29120bac281287e0b5c3544145824e051405a414f8b8a14cc2208101222e049c0a2c023207501be2df85b7167901b621a85a480d719ac52240298b9211ca013c3f1099100961d38f5c803701bc8bf806f076623dc1d9814f02ea006c014806f248a00948ba8145004e01b403585930b3222a446489190266089c7508f2102d63d0a1d9c14f00de15ac2cd915c829f05d400d802900de49140129175028a22bc0a7417580de00a4922883a804f01bc013801b0476166443740df878a0fa206dc301025e42f2037c06f109101c62e2845880df21bc037897d0a4201bc06f88811222036c46588c11176230c26f900910061eb426083e300e201ac21640db912a216c94a806f02ea25f4401875101b621843f583b3044e190c32088db0b1a237a1d9c8030ea22204036806b233a04bc0c681d50f8d05d6416806f01be057c488806f02e908d612e8d1282eb220444a88af10ee142491e885281b7036c0128521035a194c014807100da4ebc3f9406f805242d435e8175046a0d8417b85c70472181487388af00de01ac30083b31d46097475243b384be098c7a342358cc2006c0ba8025027e009c11a8029216a165c2f988a10cc622bc6b483b31e7d198e01490b50c760ed47054661803605d4012813f004e08d42cb88a10c0237cc457460580520d8485a801b004e3634617460180de01ac79c8ea104c23cf217ecf471d4a097c79e428f9f563f4c1318ece82eb391c014414f80de245c7a740dda7363d4a066c17102d63c92050c28f159d00a643480dd019a006c01380a111a2229c45e8029116e08d417e822105ca053a014c0a111a205d448188bd0052229a0a7c06f00da3d8c47c831b1f4500a60a786630cc221a4038806d0052006c8ba800f0c3213744188517202624149cb821b044e1fb447e45df8cda4fd21c8c5bb0dad084e62088a483f316f430240a18142053a0bac175029f21bc1c8814f0c0207e4422883f19ea34ec8c78c43107a0f8c41b884283f307e4109869910de177c097807100da310c67a8d3b11b2463c1f1863d217a0c0446d88d3257e237a34cc86f188633d469d918f118a22fc1f192bf119107e6035806d0326177c0fc83911196075409788690a2e249494188e28c0318040a78833096a084a300c06d00d618040978191096a22ba32ec0f301ea46ba109c06d042518061c8814f096a01b4300821310891806038806d0c3212d444d88810a2e084c038806f004a006c0a288471eaa3d2430088430ada49920a7c06d00d6053c06d80cd17ad19163228fc2872321a406e80db0b36244c1c8865d0b1e1a641b689048d3301bc47f8e43114d19762cd88d08c8b15b47e446338d7217da30dc5b90e6118461318ed08c0301c403786f325210c761ae837f26de0c722ffc6410c862b022efc06b00da06422eec7df168916ae31c867520c249f22d3c65302a213721a1c34307060a4a2d2c8d50af338ac2d6457380a2021a2aec96d14e90c8e191882e8ab7003c15645558b523fb22a8c09924c112ce02984b3010e0344845820723d513ee27d848527a10bae175901085e314c46aa847b057e177a087c10f05e115061af83528a7f18c43198ccc8a7b25ec26644b380a6081c2cb823a896312cc25880368a6311ec24a42f1837e0bc2090c12124410cee359833a89fb071c29944f5a44247c42b444c580b208ea25dc50b13690d360f4810a85d706b41ad41cb813648fa0d5c1cb069a06aa108c2eb0422288a22ec537044e156a22cc63b0d1d10661bf83cd86ba0d4a1c7d009201e4a5a195d2fb06272ae4111822716350b8e35685f685830154207429d94ca143452b42999756001a123c38b26d638d2112d045055d07fe55e8ac309be2aea0edc8cf23ba4d120d1c4fd2422132a093c46f23fe11aa060c0c1196617045ab40c18b7e16f45a340bda74e2d5c2dd8ce8801f0d7c14180bd024e068c0ff829d044a29ec5108a890606003c5328df3025e46743a787510eb6455c3bc80c103b2076c505864906ce05ec19093fd22ce0e6415782471a9d0306097919d0ea21de41cd83671415003e093822503462a240078a7106be288414e81ff137a030450542258582)))) (q (q (ReplayFast.packedGroup 6 0x200c3a88431025e0e749ad8df317f108be1178657065e0b8c32e92d1071e067232ec6430cb2200c3a884310b121f0c4ba838f0cba145c4cb465da536166628b8a66873b1d443e18929253626c2171c6430cb2200c3a889e10b860b8c1a5c00f0fad0b8e21892790696260a117c6430cb220343be88090fbe195c197822f05c619741ce88db223a0e6c9508589162a0d9458d853b106a2d121cec1f30c861964406877d10061d4432b832f25be16242cc839d04ba098c7c78ebf04ae0084044465d83e62f1c7ce42e38c8619644018751135627849ad89c6845f07cc32b832f045e086c171890d11590b8e117821b0c861964401875125be2782117c1f30b86190c32c88090fbe195c1978589045e050c7ab8f9d12ea2f1c29d82450ae22d147ef941d0b9e48c4171422f8b1207cc2e1854f0c861964406877d0cae0cbc487822f10a6236c007839d0cba3e32429c1f30c861964406877d10061d4432b832f25be166400789108b33190c32c88090fbe508c29d838f048a2d14a0e859910a524461ce865d85c2097415694211f1d08be0f986430cb220343be88030ea2195c1978bc7001e26947c682830c8610c41ce839b00920b8415e82ad056a50844598f8f1d7e07f432e822e921f2784321865910061d44218812f0c4a186e990866b0c36289a484c5970549241e91894190bed0b6e12c941905b60a4a45ec26111791f5e7368238854b190c32c88030ea20a943eb8f7d120710c44f647d78c861964481880289731f5c66042a5920e190c32c88030fa2466c48792050cae190c32c88030fa2466c46a83e3097224242db87e30cd60cbc152849292130cbc484490f8c86196440187d111aa0f8c69d490983e622b646d8f9c854b171c35c88c5115a4ea421788b30b5a03242e785f7054a029c34744b9844e12e44d840198c86196440187d1233623543f185b710021d6c3b387510cd64af497084b90031241e321865910061f44517919b13c2089c4d5490595322aac1118b0a906b173c14946c79f660c821e2c3c5150113be98c8492897316dc80488010cd6190c18084b9257913b698d838f106912863568dd2803301346dd85390cd6190c1808431043e468ca0983c90226006436391cb094213b427785ad1b6e05ec162919492071d443de89ec8ef3149c3bc4901a5da278a46fc5bb0b722c82464c5b913951ec64648a4c8edf237c4fc45538f620f8c2a9876e834b00ac0d2482f8a8620ba1a0c5c5068107e626f81f8876714441d9453181fa14c2393c0eb0e4d07ee2fc81fa91cf03ec473439f81e60e7a3f4d0cd0fd114fe317853e91ff18d49ff40ef857603ba47ec66b1b910b4e31882d291f3018c87f473d8cea1cf2381c64f0e0509c6284827090570384415422d8cd608b20fdc67703f50c66170831888a303e47dd42b9857211423abcc870ead23de31a92f491cf11e467946fd82e21bf2051c66f0145238e59b8b3e8ebf2c443af472ba6de1caa46fca0303b224ba46dd25313d51dd632f88030ea21f4433585390eea235240ac6b91ba50f1652a83c514c51b2e2e382388897204440a844a897318bc29c902b09721b2a41fc67321ae20fa46cc9ff0a0a2802469c6850d0e0ab21c7c5d1071d234655984df1561233e5b384df16c9232e530850914ed23262818a4e905320a453048c593ce14344f248c394c6143452a48c1832a046c0c948bf86be38d245ec2bb282d22ee32186411821069e0d3862927bd069e0d38500834b0d7c019801f0e561b5413a81a501cd22de29380e6915f079c17d8081021522ae337866b15951476353851c9153303426f8c04914f06a49ce48a1935e16e44dd489f93fa16e4504482598a2209244dc655083e128c2be8df2912b4e045d1850d172d12b601984ad2771222e514850d144d222697c89fe897712ec4d7488594be143452842f181fa0bc2440c5bb19d521de9968cd690df27f42858a0290d32d445a685bb199520ee41d89b0908b21146678ae890cf056441748618a76126c8d1485b8b722e1242cc1010561215e2e684588b57214469d83f50b55214e86f93768f5f18ec3d748498eda37ca423ca6b0a0e2942357c6390b921aba422c5091369210e2848a7c907f12ac2a4483390660ab2099c643060204cc2718f08859f096c167470f8e1e279a41ec5cb1e2920ee28689ae859f095416782ac906f27242e08a38906b29dc2858a5290674b5c15848319dc23d5c0b68f9c905f151420a482d81a6038c0fa48298a1a294a413c5bd0b6e32da3f4ce210fd238ca412c99909be264240fc25b21160ab23e4c66f0f9120562428811894a5152405c00f05651ffe25484cb09920fc43b644a9894e12a43b68403099d1ce639c911e8fe7177c52d47ed96861f9a3f4c3ef0ed91f762828a6a8faf142c2848c9e8f9f39ac95e47cd8cd219ac67547c98cd631323e3d29725ce4eca3cec79d14791f0e3a887bda66637ca28dc5b727f51316158820d09890d8e52089ad13f6278c54f8a4486830bec2fb41cb86020d02037ca4706c6146c0e5835f00de0d8c28d81cb06be2cec2dd8c9483971ab40e585b50ce211621b1c6ad039619c428d85b506c619c435685b50f791efe1f1812f099d146e3df8a408767146c1d947bf93c651344d6436386c611623dec00f08b11eee3e787db26191ebe25185488f3b141c51c4799947e) (ReplayFast.packedGroup 6 0x17141e483eb8136025c15943c9801e171432985250a4e4e4c302947d01cd0e6e0a6815f02260696321865b101a1df4400875b201a200c3a8887913ce299c218836d2766118494b8fa71c09044e00791da803305141a5816d0226053c321866b02be0f2400c932d1825044e1a585c50c86051432d880d0efa20048068113034a145c70586b903aa1f1c1cd836714450696089816d069605142e2800f0c86196c406877d10061d9c335815f0792006460985b7143612e496a411382da0d2c2e28113102a145c70586b90a1e185428c80a70a2a07a42fb8b2f117e06940d6411382da0d2c0a2815f0792006408983eb0b6e13bc53a8a8509be4c9a277c00f0eea171432985250a4e4e4c30280e701620ad425cc21b121a27b21f5c15f079200641ce41138cd6124c2db8a5e80331c3c2ae8113003105161a584ef028a05342cb83eb029f1ae4287814e87d7195c62e83eb0cd6271c2dd8730828b13bc1a585c502da12e4705850f03d2051422044ef89de003c8ed86430cb620048068a3722b6174497944ef801e0d2c2e2816d0eea12e470586b90a2e078c28a86050bee173c9328a36897316641f5866b0c86304c2db8a2e869714340b684b90cd6190c317850f0b5a196c4008805201a0d2c288851709de487c2c4861a89df19ac27784928a23190c32d8801201a200c3a885171be604bc2188dbd131a2e7c249434b8c86196c401866b0c5e1fb41a585108c37186c65392cf1941154e29d85d1168914362a985cb0c8616b432d880d0efa200480684b90d72143c2d087f30a1a145c3e38a588fe7190c32d88010eb6200c3a888050c5e145c30d8ca71726201c570461b8b721fca2d0c5a11a75154e2d684b90cd605b430d85530a23057c44288c5022614423bac5c71145186e2e386430cb6200c25c8d3b0eea16869aa85a08bbb4ba429d85d10bba20222d6c599111619ac32188ad182516666f9812f0b31168631d800f0472205473c8082897312e433585a125b6124c2dc8a4b09be293a2d0c66b0c86196c4018751094613b424985b90b42165c51c45a18cd6190c32d88030ea2128c2768553a592124a25cc4b90cd6190c2a992db0b5a36e428685bb1395154e80488030ea219ac32184a309da36e4277c5bb119113b698e93188973190c25c866b02da057c27692db1b7216e44f2900910021d6c40187510cd6190c180890d086201242c48a4b026221cc4d78a53043a14ec47b8245093a0aa2276c65709720ca40b6861b0c86003c335875f10a616242768db913ca172c007900910061d444868431043604bc8c284cf1ffa16847ff85f1056a360c3b2819489db476c27644b98c36190c25c866b25b64b246dc44b98972294480488030ea219ac32185b71316154c27747758ea2190c7108e33025e0f8c218902b13d912e633585b90a1a124c25c93190eea4c92286c66b0a1912e633593150926225400c84b8915b16e4513475f8b96003c7108521289638cc866813b027a0fd401b844b0ebe09dc44dd3b70bea20ca2d6cb171825168e10d92d488eb190c3178c750b4611d2162cdbb0b5a36dc1628ca290b71a349fc450d8b72143424948538c86196c402866b0c5e16e42ef8493106b142c534480786da0a922d4cedf1dc616a476947dd809e35dc15a47d993ca141c4f445118c86196c406877d1002403400c85110b6a21dc96486b90fb1144600c86430cd64af444286430cb620343be8801201a1ae42e287c714be1f742888a848fb31f1c1d98a8485c70d7c7de82e30ed91f5e33585b7092512a6633880709524ab23e1c35f05c51666321865b10061d4421889e085c70c2413b9051188e005a0b6c2e302da250a272cdf3266627c20b6c2e302da138c53182e3148a34ec1f18cf51136310c52a8a87257e2a02171c2e3125e0b8c0b684e313fe0b8c2728c4313f513960b684e505c6166469d851707c61f0c5f4944517e11f0e69d83e30a2e226c60d902b14091ef681587d90c7e2dc23b7c6bf04da305a2cccc0b17ce16dc44d8d3b276230321cec6430cd6304a171c16d05c60e7449686430cb6200c3a883010862044c7be89351272163425b887b1281044e321865b10061d44218890d10021d6c180941302250e761ce892c85c705b4171876f0f7a138c4f384e30c86196c400875b060242f40b28e050b311ef62718a288edf0b8c321866b0cb6200c3a883c91be6310c0a6850f025e1e74218885b09250f26321865b10060d2e3a887d11a7637cc1f1812f11aa240a171c16d09ca138c52e816d0c86196c401875106960b8a089c0490cb6200c3f1866b0c5e14e46dd902b043e46f408983c917b630221cec6430cb61f0c401434b89ca310c3de8b8a85c71394321865b10061d443e884a31be6132409783e3086223545d9416d82da0b8c504430784ee1caa171c16d0c861964401875113e24b7c4dd82271502165c52242658b920fcc8b0422f844e4b7a0b6c22f125e0e7411782e3134e270c4ee865f101a1df4404830705ca4474110826502da4622171c22f06960b8c4ee822f0ede19e45cd89fe8edf08bc33587311112236435c86730da3003c351434b8cae0cbc36885c706951b460f98657065e08bc3b78f9c8cbb16dc50242e393ba281417189a6873b08bc4fc42e38a7216dc1138d22854b190c96f86d104ba4dda117c2a51212278c11786430cb2)) (q (ReplayFast.packedGroup 6 0x141e538850714ad09563188b2c82db09549e7816c84d72d7c1368b56847b09ac11e86a88ba73e7c7f28ee71eee3fd43fd90048b5b0a6479d45a9816a040c2bc4535969214d22d1c09d0196049a2d0c5fb097116664218a668b1b190432188a88a0b273428289ce83b328d40ec8a7a8af33b543194555a59a32ea29accb50b822d62288c6312215143664c8c79086a3222277c5c114a113b607292aa89cb0db462e44e391260ab20ffc1ff14c912e631892b48953138c4ce4399873221fa24ec5670b39122e3218270836b06d40db870921761c4a152c2a5160511d6122894088c33a8412e8ea288b3071c8c54441831e44fa218d355010643dc85792d68793170c2a38568878b3f7c0b58f66814b25544a7894d014a255a1cdc39b22fa3b241308fbe87373f543088fac82c707b438540dd82c6098406e41639e9e058c7b4438f85760e3a076c0ed21d10e661cc82610b510e667f385551fe10e3e07a826100f30bb43a5807886f3034407081f086cf15e48cd434b807a00ec00341e181e60782169c5c908b10a96573843515ed094e2e691f683ff141453841cf81ca454a0bdcc0715de091466841318a16141c534411993d214144f3406f936614144d8401980de0064504406f80de05ec00c81ff00de006408c814f11be04c208cc1190b8601bc31c8657001e0ca40e7850f0496032422082118b2e013a0e7c01900de227c098c517026105ee00c811900de19ac0a68df3025e143c0bd81cf0b6a168446f41cf839e1afc089417b93fa141c50041198032281400c806f023205ec0ffc50f11b1075ea2989c282f7145c6f98d3b025e0f8c3de416d85ba1aa208cc01902321974098c6bf1419046628b806e8227145c5b8406f822601bc00c88891406140c5008e3713f5044e00c8a030262044c00c866b0cae04640b6873118262f8c26f858d192105b600c85bb1385046609880190232137c4ff41198032044c007865f100240342c491db140e1a5450641138262006433586570232044c46785b7091607fa098c06f029a01bc67a836282330064335865d0e6101be00c886f00de19ac00c816d026204642dc8019182619042c488a882db0064037816d02f6383c5f0417b9c4219ac2dc8c130bfa383c317901d17c905b6335812f02da16e42cb8be082db073c2cb8b6282630064335889f0e6101be00c886f00dd04665f984df17e9044e97f8c0280df0064089866b00de1cc450288cf04da122c0e784bd157501be00c811300de1afc3358b710ede128c99581ce80df18bc33587ab100a196c320865700de19ac2c88c1116d6122c56041138b6e16e45fb404994c6142453c4019803201244f886430cb6200c3a889d726b626ea07cd45313ad0126141801913e2075c2a78639023203e40248815143d0126321865b101a1df4400875b10061d9c3a8890d060242f40248367200e0e64152872481f3190c00c81190cb620043ad88030ece27c4486821b060242f40b6811303ae12a42e68a6314f2137c0988a1f0cde0d9c0bd92a301f21b1a098c01902da044c4f881d70952298c53c84df0602190c08c90bd0262224432d880d0efa20043ad900d121a086c0af83c9151e4a5c9d98e0525420afc23d91de83af006454086430cb6200c3a889f1034b08bc4dd41458cde124a089c0190232044c0a281a50c86196c4f8830110021d6c2c489bb150e4ef428b8a8e834b190c32d88030ea227c452a84310fa2201446183c51502298c25e85bd05a50516321865b10061d4400c84e4826b013c15a41138226006408c86430cb627c40a28677026a172c486821b060220043ad8a7914c603e42c48a6f13762a1c9de8252828b006409a89f1121a086c321865b10061d44218812f0b960514522411380320694461801914f2044c53141a5826a00640b6875f0dca124c3368a6e828b0ff49fc4135803204d40a2801913e2190c32d88030ea232c41178ae4828b16f454041358c86196c401875113e210c40978135078a29e426f8a62826b190c32d88030ea21f4440284a31c42133c27683e309260b4c66c4119803228ca089c4df0c86006432b89f106521f3a07cc4df09362d048d183e30a6a15a200cc145069605b40af8019029a03e4089814f026a27344e886430cb620043ad88030cd6137c1388119138904d6321865b10061d9c33585bb23a2265424941198ece0d9c0bd92a3036a0462089c16d0696051400c80f90736044c0af81a5001e17141088c9703aa382c321865b101a1df4401876713d604d450c41a58c8619ac13884df0cb620043ad88030422325c0eb8119264e288a08cc7670c860c140bd84750642046424d8bdc826b168c48640f980320d2c0a2816d026a06940a7814d0b2e0de41c785bb166e03e44e0438f8cd6190c138821c86f30534321866b0b120aa460985bb166e148433589d5138221844e741a5829a053c321815f034a19ac1548c130b762732154c521260504d61a580190cea18e4007824b026a08762cb8a3e826b05b41a5814500320e6c321865b1002403426f811301f236f44fa40f98c86196c4018751121a10c409881350b12087448683010c86196c406877d10021d6c80688030ea20db49d98461252e41a41c785d3054a03e42eb85d503fa22341bc421d8b12190c32d830110021d6c0af889d151621ec24e89bf043a091415443c9801e) (q (ReplayFast.packedGroup 6 0x4c640fd84b71552051455341fb8abe07ac98c80db05ea16c41938535044607ea29acb070c8614d229ed453152e051454a4535982607ec3378223288d0c9e29e83270e950bd606d855f264a07ac2d882f5096e2b240a28abe85eb036c99285dd05ea190c5fb8b2528762f342e080a285eb036c99285dd05ea4c9460986030a690bd699282f50bbb2c4c5cc8b6916ea17040a245b18cae16861bf8af306ba1ac432985250686149c18e85a5065a079c1de455f8a2e07aa29ac66f16610bd6392865b0606200c3a8936113a508e6815880310020f8c47f41eb83d60bd411c8a59137e16f4a2642f583d616c20fccd2b1caa098c70341eb85ea07ac11c855f03f214d416686bf0bba12ea0fcc55f03f208e42db85bd135e516c61e455f83d6036c992855f0d7d07e617a81eb047207e431d940883f3268440187510c7e19a496d85a1182616dc2de81f9045e2fea2d0d2db0c7e19a406d85719826157e9648a808a6b513441d86be83d70bd40f58657065a054c1b2940f071907ae17b85c70d7a07ac9a7836525ca0e3211cc23913e913be98785cf0a3507e657d8ae503f22bba11cc2f509de08e498c853484730d842e382f70d921e546c1855f047246c439a87170e5209744d2455f918a14d69a689e489df036c4f642f581b613bc17a855f0a6a514ca268aa483f707ec2d08c128abf27d417ac4ef01b60bd49a9855f15362d0c2b8455fa6a6268c2de93530ae10bd627782f50bbe268440187d10cd226942af83e30c81177e58685bd0ae22a4a17ac4ef01b619dc17a93530ae216f44e542f58bbe2684401866905ea2702277c0db150a036c4e985f91342200c3a8863f0cd213bc60989b713da211c11092388bf3036c2fc467790761c4a320ce330fb20bd22fcc88509de1afa2efc96f1189177635f944d172916c606d8a848ae351344e0453d8b7e1d2c2de822f16190d36040834c896f1cfc384446595a2433a140c0570501112e251853c873b3ea43638ec6851f2d2c7108e3307a2112a10ed25f21d505ee3b2934e81b7036c10e89ff0b12036c79b82570b86006431c85710f2a360c0bd92db107620a478a82450e5105ee0bd821d01b60e740bd80190ae21e542cb8d8305ee0d84232821d0b12036c79b82570b8618e432b904f0d7e329c2c485c30c72334c66a8c5f048a1d7465f925f086a0a3a0bdc8a10b12036c10e8c910cb620043ad80190ae21e542cb8d8305ee119425b8f3704ae195c631832d02f616e463b417b82f632042d893768ae3119425b858901b608746488571107620144e64571843a036c58b8571073b0e7457745718b2e036c2c4821d08ca12dc58b86bf14ce324432b85170c06238a25bc21d0b12036c2e180190c72195c5d38b93096e0d842cb92150eba2e844f885170b7210d491b8bac896f036c10e8b93118a16246488b0f0b821fca232c0db043a3cdc00c84650f2a360c2c4801913620bdc12b839a88cb162406d821d1922196440187510f7626c210ec21d0b2e27ea190c641140d08762c480db1e6e095c00c821d096e0c84232898d13e20bdc3ca85b91b060e6c55744b7843a036c1908465118a201a232c4df13d50c8610e89f10b12165c5568b8d048a145c5c889a10f8a15c210ec6430602087432d88030ea24b7c85e86790cee162406d8f3704ae0064450935b0642165c2ef88c913ad0c863218589096e12f42cb8465258e291210ec0db06424b6c2c48f3704ae006410e85970bba2d544dd45dd8bba177e17b8795009e0e6a2eec76f1391087626f821c8b6307ac1b2934e864316242cb8a43135a291428b85dd149106562158195118247c206dc59701b5063608382b481b717e42e5801906c21f3c32b862f135a16c42c487950d921aec17b82cd009e5084631832d0f8e0ef41b280db17c22fac5f685df25d1036e32183010cb620043ad83210296036c0c647c78eca0a8c9fc45b193ba00642fc86430cb6200c3f18b850b121b241668b8d04ce2e244f885b9086a16c22efc5b90bbd1dbe3218f0726b517e63e7876f0b1220dc40687fb0c0617e4320864310de1f1a301c65b10061d449ad936110de180c609480d8f9e20dc2c48b8d0c824c640358c12900f18bc32f880326f227c2402d09f26b51fee035879909262c7a3b7c7cf0b1217fc3b784bb1142304c33686030cd642f40978e2115e91dbe25d876f0fe7304c33589f08f9f165c3e787fb020e022c66287f3010d1fee3e780191c8e170c31c86bd0cae0cb406483b50a651fce09e84ce8f9f00647238657065a006435e87cf0a2e195c19685c3003248342e7869318c649944df416383ca058a3f6c5cb05691f3e9f6808b1e1e041442d83c08f8f124c5f545df900a177c401866b106a1f9a3dec4af0ca6339495447bb93ce27349ad89fe8efb0884486476f955e1704549475f998a04140c744a989be12a2140c4e305420344140475d8d7251223a5c5bd0b7e2c8239fc5bd0b7e2a6a392cc390b822cc2389c63f0cd2268460988030e120bd42de8a9a8e132a842e08ae28aef15dc30c46e5987e10d462441b1916606c415846c79f523b3412e8ed68cbb19c4840461b9966336c21a8ce8852b0a5439f93748c231eec8cd45fd98ca31c421a8c688bf708346a3428b84d2426414588fc8baf1f9c3ae91668b1b163439841758ce2085c0ba45d583ce1de22c6c58d1825) (ReplayFast.packedGroup 6 0x14048a484b0803b172c03a801d0ace49da00ec0750d02188c30f86170c42172c36383f907e61f7400e82b50fe209ba00ec09b0ce60074058829b01064b942f6873a80eb187c93386810ce6172c03a82b31ce61b1400e8d7704dd01d62e5856708e6066c0588cf70b96159c9f5828308d606d421f82110ce6416c898842f285a1cb439a807701fa1ca439d84790402121c03a8707066e06f48f041b58b9611320cdc19b042206d20cdccf70b960f5c058828305be19cc2b3846b20b610bc226843f2262084439a942d0e5a1c1c0cd80770e520cdc23c93a0887f10fc259873a85bf159c23582df19ee17da0dac1b50e290b7e33982df232d113667b92e487af172c2b3867301c60f5c01990c308d50f5e2e5856727d608c42b3846b07ae185c310844c86d3191c1b888d6852b0da414a46f18c6a438a363c6390ad219fc31546c39efa030c1b746bd8b2a0d8a346c03d1a3516b627f844e85330a642d64677804250e232fc65f287919069a186408cbf19045dc93431631190657f8bb916ad18463e687470e6222045ac460b84de45ea301c21b118d0c7e323831f27821fd22ffc5bb1f0117e6172822111f61bc48df45df94162a2412289bc8bbb0ca42e0cc63137908c61198231006d16be33484171ae10d2e1a5807a8b031bb41ad45718c56083409487608abf4d3c1b083e48aab18ac2b1922e83fb046c1e9873281df07f4077825d28fd08e611c8aab16fa088459a454f969a4bf45d2454b89a216021d3c3a71d85151e1118ac28a7b0e2c04145358c6a4732296c229060645e228ec4d309b60832284c4d709a20832277c4c3197a44121c4c0d1019e0e22261c47708aa205a25fcebd1a0a12fc3cb816f1d6512fe68284c31d3d12e625c8f6d1e0a47f47b544b982d23c2c7c991fd1f290a56172829488eb11d4497418d8b8e06320b2cec50a5a05c40b28eba896f508491882aa89534f848a3418d91660634045449f8e32506483e426d8c6209b2245c25b279e0d4a21dc5cb0a8e08c42b443e590b220ca1dac04f08d9087e1068312843b170c31c83b50ce60872014c1ed080200a48599180840f081c10f427184e2274214cc00705320a347a842c5858a2524113895887831a1434683c0876714dc12a43338cd212e2193c5c501ce1dc40934313842e138a136c26d2082442c4f8822916b50c16318830522162d72182c6312616442c5df42c58452252a138c5091399092e19383128473153c48240dfa8f6037a115c75f0321087e64e909d0bed075e9179220833b038407185ea828b4e244f841138952331a07cc03524e5031e11b81448187006407c84b7018618ec06385cd209e044c25b80c70b9a030c31d904f01f2152c0ce85390cd640ac1f1865b10061d443188499237a0c04506419d896e031c2e680c30c76413c29e40c7818612dc99d824b28a6031c32189c2818f152c12594530186031c4e241138c862832063c5390472196a061c54b022606740eb8271018e14e42db866b13fe190c06188450925031e14183330a7216dc33584b708a618c418286430602196c80b902b10062004115821f07ca1f8c8de875b1b76126c24f94130d860b1439b879b0876031c23f91950b5d0c1629c85b71406137c1828d2284e312dc0eb819d0a961c3c3eb88cf0cbe14d440441d7833a152c0eb824b8a9627744e0930513490676089819d049612da0cec19d0a9603e450685390c8616dc2a78967202d092e1ae837f26de1af433a824b0c1a1474354419d81f20672089c54b04e2044c54f84bf1361044e089854b0b6e19ac4448a031e8a27fa138c1130a9616dc335870f09262772089c113096e09c42a580f909162a7c1d989be897f190c2db866b092643bc25f902a891727dc1818819060b089c4d3411384e212dc08983b30c8609c42a585390cd603e425b8631175a2de429a83050c16126c2878bb0822703e408942718a9613bc24581d78b6e19ac0eb864306021f4c4e882711399122e24584ef8a2e03e427789f48a9727c45049349121914f607c89f489df514c4ed448b9382277c4ee89e713d616fc337848a834b0d8435e9013099103e64d081a501f20d8425b85cd09de202229ac3610b9a13be17b84ee834b28244f889a110061d440d2451b8efe395a07cc9a110061f442a79205233603e44f845138a263c342e281fb241a049c22185a486f316446e08379209617ac98744bb806606b225bc4bb096e129c10d890d13f912ee4f284b7896e129c10d854a896f277432184a7043627c429c91f285030a049f144a7828a0062189d22d0626428a1a0c66f09710c9e91692fb21450bd62a78554826304c43d841cb84c2072a0fdc6bb0681009e253802683d7150c43341cb88f2363a0a2c1eb028a1b243ca82f5039612ec25b81fb04ce4c3c2e785e1045a22ac2ff934b15c9072e0f581450d92099c19384b7044e4c3c2e785e10c2251342de882703962fea25bc1eb028a1b243ca80db05ea07ec98785e11176036c3e493250ae110ce31d936c864f036c0f581450d921e5417a82f7064e171c1b084330b9e17844f8851b1012196c97492ca88674c3c0a24327a63207ec5ba8b9916d219bc32189a918250bd621983610a3a4c3a0fdc37f04ea4d3c0e386010bce4c3a0a2c55f05ea07ac06d85b1028a07ec25b84bb0a7907ee193944c828b07ac06d855f0b62))))) (q (q (q (ReplayFast.packedGroup 6 0x117c06f41a599ea12d40128003085210947658fd91c660104a35902305421b6c7ee87770f060692100d46b08aa0f1c45c86da83fb0a8c78941a5878e0fa20b8c2af1efd032e1e5847d1d6a2292062cd8304a6461a012c02502be22cc01280cb1f1e03147a4919300ae0a8c76581fd02be000c0b881c31a1a05040d281f0818b031476541fd804a032c7c780031c2a38640fe80c51e9107f60af82a3232611a48fb81c3078905c61e28eca82df115c81340d580be4162012c00302be00947ec91f91d963f7c1e28171286a3d22022c0f11b4a02a2012cf1308be0f8c0658f8f02be01140fe80d5004a05bc6a141fd81963e3c0b3845f01e212442cc87a082df3f5c04c809b013a2bcc7bf8fcd08da0cdc472404582de3b2c7e78f1303fa117c37487a30fee01144798283050e3e941008fe083fb3b2c0af916310e2318c0628f4900ba04fc7a4811b078905be0b78f1283570f9c3c0416f82be000c04584291fbe47f47ed416788f61c147f040cb82be000c1598ecb01963d9c0b088e91e9103b622f844681970acc76580031fbe05bc0d08f48818b05c47ef4003818a000c7ec80cb01da3b2ca3586d90dc643c4884877f0f5250047ed84d91fbe3d9c0d582af1fae3dfc8eb81291e92059c7c781e1838213ac27f91051fb9059e29784c31b8a3f72076c0cb00063f6407480ff020a121c7898f8f1fb613647ef8f670a5e06dc60c8f4900a2311437491190f6a0abc2738f7f096a4932065c0cb020a3e3c2438fdb09b23f7c0b48f668197057c06280cb024a345a065c0031fb23b2c0658fdb01a6033c06881670c023c4c22f8448819713641e24003800611ec23c826f1fc1000e7ef800301963b2c0768173078a05c47c786f51e91032e062861d0c52032c083810500aa3f3c7c7852f03c213741e784270dda4f2c856856b0d221a9c1788fe083c303fc78981071f9e0154062861d0c52032c70a8e19024a13649dc8fdb010205e47a480431b2e3f741e886f31042085418c82ab139103b600180c51d9603b47c7852f03c23d9c09284d91ab23f6c02f91550f6e139c25a814683c303b47c781ab0e1a1ea490541ab81da3e3c0db80c501d21ff415780051efe3a241ca81e081db031406980cf01a2180478988a50db243c488480ed1ece0abc0d58f7e81db0314069812509b2345c7ed81e728e24d149db83c31fba14848614003818a189c30e862901a603440658e151c323f5c0018f1301da3e3c08286991d963f3c15e81fd037a06fc7bf8f6709b23f6c14d88a50db243c4a38934507863f742d6857108a60b7a0fececb0076023c06280e9049a318c1058e7c81db3f5c0ea81fd1d96041c13f8fdf03fa3b2c0838fcf072e0af40dc80031e26033c29780ed02be05bc0b48f4917823d9a076c08f01da23c4477834d107107f60dc80031e26023c06280e900c600ec7ef852f02e6078446686d90dbe44243e5872105860dac397906d1efe3d9c1a88d80800703a407f810302023b2c7e78f8f072e06e47ef81e1000606d20f0c52f02e6489446640c587a63c4c0628fd903c2385470c847b08f211dc7f08fdb1fba134426b84671f1507861e98f131fbe152c76581011f1e05cc2978d1b018a3f641e98f1302023e3c2a58ecb0196385470c803d007e3d247d281e11fc209c47ed839f1ece136c26981fc84e3031413841e1800a00240018fdf0a963b2c1e98f1302023e3c0b9852f02063f3c15f853123be1e8c7b3913709b2104c7ed41b580c611440da40c59fbe152c76583d31e2604047c781730a5e040c7e7946b0dbe1b8c39087a90a623f8415480c503c20e541cb8fd70d4e4eda1e9c54b1d963f7c1e98fd907ae0f148fe824087af12cc06580d301a210fc7c786991f9e152c7658dcb05060a341438fa51b863f321e9c4b30196034c068843f1f1e1a647e7854b1d960f4c1eb8dca8c2f11dc7ee43d38966032c06980d1087e3e3c34c854b1d963f7c70a8e19078a05c47a4811b09b6134c1e9873305bd12ce229845708be3f74a0d8fd8887f152c765803b1fbe14bc46681730db61b7c37387210e5e3dfc30b8fd90966114c22b843e8c2f152c7658fdf0076233436d85998dce311228dcfdd09d611dc28d91048a9703fc789854b1fb2117c2438fdb1fbe04147c7852f01d2311437586ef0e421ea424780c5185205a42aec4d91ecd152e2438fdb01a6385470c83cf084e152a243c0ff1e263f7c2438fd90aba114c22b941b1fb9157623c81051f1e3f7c47387a30f4244dc3738c1f01fe3c4c259c0e90151121e0828f8f01fe3c4c22f866711cd1126074866708910b7e7e78fa505be46a4022444d9efe10fea188fdc87cf43c4a0043d785060a341438fa51f9a018490942df9d96318c6e88fa4856705cc7ef42a981d2125214dc15f27b109c60338fd884df019c7ed424189b23f6a108cdcb008a0a0c1438fa504031c747e641b58f3e482a0cdc2211f6902e647d82410e81012698192db0ce601242ae80c312e21714712819b0e1e2114024855d018625c4444822f0eaa1f54919858f1195012610092db0b9218e40da89710d6e3d6c4ca93030ce61c3c1f3827105521664444804901721da483a935b108906d610093030ce61aec714836104e24b6c2e4870f0c7246344ca82a9036a1662100c595003225c20dac8c7044221120cdc00f04e101de4808a3a80eb) (ReplayFast.packedGroup 6 0x247a481110db21b6c08b86e7033e000c0de8fd7090a1a6c330814080a300940e881c71ece0dec7c74047a8d6471c261400980123d9c0238240801301cc7658051023a3dfc0048fd9004a3104a35407380a2000c000800911d2060c7c780fb1fb2037c08e8f7f0a5605da028c14b001203ac7bf810d00e63b2c0288d3b028d01ce7c780091fb23f7c000852b004a01cc04381930dbe1c8439783b71e2504360758f7f1fbe0004295802500060abc38690430f721b7c27384b5021a23ac765410d804a0702075c09900ca011c7ed80091fb2000c24481cd1b8a35f400b80e71fba132427582b7012a050c0758f8f036e11dc07d939881d700247ec80010a56060c2778eca810f01044664047808e002469d4047810e3c4c07580471ecd03ae0048fd9000200942878519002e04847bf408780123f64000852b08f2037c0788667091d00260048fdb004a000c23c80870f461e7c8b18b731fba03ac78988a51d96068447481831ece3e3c0db81b481d7119c150408780123f6c04380eb1fbe11e402f80010a5600940868ecb01ee07dc2478f1308a6229420786df0f6e159c25384e8821b00247ed8fdf000623a40c189651f1d03ae7ef847900060f4494f8fdd16e61e8c0758ecb198a060c1f68f8f1b3a085447340eb800214ac07b81f7042a123a043cfdb08f200042958003010e0f440138fdd1b3a3c4c078816e810f12d47ed8fdf08f20004295802509ce1ecc3da90f10f464d147ee850f090a113c89784531e2603c4247400980be3f7c000852b004a000c08680091d96109c04291f102f212d47b384e70f6614642879109002e05c2004c0091e260434000808708a6115c7ee850f2045021e01288a50dc61ea436f87210db61b9c07580010a56123c23d84771fc23f746e2809d04223dfc7e7872f02ce3e3a004c025000642cc150846708a63f7423b80871d9603dc0fb87a30f42458c6c9916f00f601fc7d2800919ee0a7c21e80670731021e02f8003084e021a086c0250006043408d811d1ece3dfc0dd81e11e2610948af870d0f5207dc6628eca83ef000c15080010a5603dc0df41e182363d9c08e8f7f004a078421382131d95078608d8f67023a3dfc0dd810d000214ac012915f2232410c38f86df0e5e3e3c82388a51d95076e6c28eca837f114c2338617091d05067e687271f9d032e0db837b036a1c6a054c8a501d6347a023c11b1aa50046229845b1b063c4a000c0111fbe07847ec805f000214bc7c781411ece3f7c000852f1f1e07847ec8047004a082c7ed842b1d9606fc8aa84eb20860abc7bf84ff1fba076c065845303f900060f08fd9008e004405481f71ece000423c84251fb507de02f8140800307847ec805f0022082c7ed8001037607da10ac4571e25082e0f08fd9084a011a000c025000206d436c820b061e3b2a105c8ed015307847ec8fdf008e00940018f8f0152109c0d08fdb1ece11e40db81b50f3e25920dad0f12212104c00a915e81533e3c0f08fd91fbe3b2c054803b1e2502a607d80250006025c85982a108a6119c7ee809508ee123c3d187a122c6364c466916f00123e9421e8cf7053e21fc7e785ed036a3f5a01dc0fb004a00ec45286db0dbe1b9c39080a920161cbc229844c83c3082c7c788ed0006011c1f1820b1f1e08547b380251d9651ac36c91090efe07840b8420b87c6011c001820b1ece08560d085e484173f7c29780fb01be082c7bf811d039a371428d81ac8417037c7ef852f01f605de01282af0e1a1ea424b4121844a500206fc00308a6117c1508f1281ab030c52340479fbe011c0089113191a48540618add044e075c7d240478022444c7ef9215025e00448898fdf1c2e082c02388e30006160c8598fa505223c4a023c5b501aa3f647ef80df1d96004488984e1004a0a0c0238c5d024215a40f58d5308c63c4a090cfdf0022444c270812f1c2a086c18b874f0eb64884090811f03d64aa45f192e318bd011e06a8fd91fbe037c76580410022444c270802505ee37047e7817701ea3d9c417807b008e1b6461d8f7e841701246f28be281ab035400891f083ef49347bf41c1914a354c78940d581aa3f6c0088025023604748338f671efe114c157870d20861ea47ef81c11d96411c4738f8e838300948aa41a58ac24efa06ac05f0022385470c8b2923e2047c0fb854324f5011e08e84f48023011c51f80111fb606941e784c703823b2c07b8fdf008e03547b380250006385470c852f1f1e12240e393cb2092082c7bf82af20861b7c452916f1e263e9404b8509109207c2105c05f013204743669210834b07047658fdf01aa3d9c25a80251fb238cca3586d92212082c29781a484170094a15946a8383011c06fc0030ae5035612080119fbe000c00880df0a5e3e3c0e3817703e1004606a84a31fbe10440238f6709ba194c0df8ecb208e3e3c29780111716324c5f3837306020c7a0dfc02522aa0e7c82181a59f1e0abc0e08f7e81ab3f7c23c8047004a000c86680d51ece148c28f80e7056e00447c790471d9603dc8f48fd1037e3dfc7eb921106fa492a06ace331fbe037c29780d51f1d037e7ef8047096a00944c484e702f21edc8aa8eca808f06947ed8cf51fbe12d4012800305423c4c0238fd907de10ac76591550196410c3db8fdd09ce14bc7c781c70b5a07c47bf8177055e3d9a023d401008e)) (q (ReplayFast.packedGroup 6 0x1a4222844323c6026c339827b004200c410b80870d4249c2043c14701ce17142fb86992066040c9d483e3081a1644299859b0092148426d8c8500320ca425f85af133e02f418240718a4219cc03885c500e601a427f868f08864e54217850f0c2a4f7c1aa8663010e07ec71a40878b9e13c42c880490c2a0d541b28087071a317c308824b175216fc5b04087a6fe02f432f8043150501ce2e2867300e61a3c1a490d280e701a42e286130c7614040d4807308e247c4902860e810b0774703407380d21714093846b01a2034c08180af0b8a17dc31d827b006a10342c8852109e101a62e2867306be01a40d380730d1e029c04282b5055a02c400d85f6810b01a42e2835f0ce601cc3478e29010a0a7c2374085814e18541af87750b8a0ac42a080b10bda17da039c35f00d2069c35686b9180201cc05980850352021c28f86050d8a02a4132823081530d7c043868300d21ab435c8c0100e6069c28f86050d8a02cc0428d7d0b8a19cc0548655098902a6339835f272a1ae435686bb010e1a0c0348c0100e602c40d3851f0032181436280b3010a07d42e28329047614742ce846b19ea10ac0ca924d02aa251204fca8915221744581409d95ba1d1c56f408780d21ab435c8c0100e60d7c0d380b104ea147c073408586be140431486cf096101a61af85c50ce613fc221808500d2021c347406986be185405393df228e414433180b100d1021e221809d010e148c3024087810a111427f809d06be17140439065006e1d8405993a8810f0d7c15a88d3016609dc01b4085888a110c27f809d06be1714018801f06161d5c9ef90510cc6181405882b5010a1aec3568246810b19cc714922e80e71714237406986be171415882b5275209dc3b040658c7220f2031c5c50bed0146122800880973b7477140478c6a02fa022c95d12d608844a940438842051201dcaa316062b3432f833f156d00be00787ec804b2a244ba815b1ead004662d8f988017066418b400980163e3c004845300223f6402a802f1fb90026012803b1d9600247a4803d01ee01ec37187a900aa50547ee40119fbe00247a4803b1d9600f402a8fdd004a12f4100400380063f6401d801100123d2401284d909a206447ef84cd097a261a001c03b008600440058f8f0012000c0e384d9032207c2021c52b00763b2c02a8fdd0022019c7f0847f008900ee0088043002210a40048f491fb201547ee84551fbe12f401d83b518ed00ee00484ce802300447ed800b1f1e01547ee80091e92009402390351d9600f407b803a808f002c7c7801103863f6c02a8fdd0006385470c852b008e05f40628f1301e2115ca3c404780aa3f747ed847d1d9601160058f8f00aa3f740048f49004a00f407b804700f63f6437187a9091e114c017c4570eca3c4a00ac48d09ed00467ed80551fba3d9c008934500123d2402a8fdd079611f40058f8f004a000c70a878d0f22364c821843d055e475c7bf8fd7013217b443f82511cba36cc1a783a90d4a05d2008c45300aa3f740058f8f08ae115478987651fb1002e02a8fdd08ee002c7f0802f1fae06e47ef80551fba02540048f4900060044765803d01e6233402286df05861c8400d852f00a100460048f4900163f84001802f1fae03ec031804b0586006c0e68f7f022207447b381b91fbe075401280150a5e0b5478980cb1fb200447ed406380d23f6c032855c809700bc7eb8fdf037201547ee80950f961c6c0128c288017002c00a8f12808b018c022400b805e3f5c16581b91fbe01547ee809500123d240058ecb00c600f40798045a1f22332005c00b1fb200bc7eb82cb1fbe075400480111fb601a402a8fdd012a000c07d852f0df61ea40df8d9c8023109c26c8440801700bc7eb82cb03723f7c02a8fdd012a00247a48025097a01cc765801100160214789804500aa3f741e380091e92012c01283e90f0e1c0409b408588b6322a008cfdf005e3f5c07d80551fba02540dc82cb00e63b2c1e380091e9212f4025913b0f0a00441f4407380c603cc87c8086808b114c6c1402f9fbe00247a480250a5e00bc3468eca805f00547898fdf0a5e03ec02a8fdd00123d240178fdb00e63f6422a8045010901ce2158072810b11548b24073802a01ca017c003012e17b47f081d300aa3f74244808501ce198c15b82d11f9a3f3c29887a7005e1fbc7ec85db079e109c66e408580aa000c05581d30cc621fa039c04f1e2501560048f4900aa3dfc08880151e263f7c04284671fb201cc76580f70df901ce04280151e26119c7ec84531fbe00247a4809f00e63f6a04fc085002a3c4c0048f491fbe119c7ec84bd099e10a451d4085810a008c9bd4085802a3c4c00180b680e706ac8b240559b8a00cc39140458f0a1e8c47340438006361201dc7f900f5005607880091e92010c0128fdf00763f6425e8c4501da1ba400a8122807700247a4804300763f7422b8477008900ee04f8fdf0012000c0398f8f0a5e00ec7658055084e021426c818e80e7027c1e7800303b602740048f490086009445280a908a6408c2d684eb00e63dfa04fcfdf01e200247a48043013e00947ed8479008a114c22b8fdd013a0f4406f8f8f0b5a13ec9aa8f7f099613ac0758ecb00e60d2a075c3d100aa102416040df88f200247a48043008a115c7ee8453004a14bc4b287a50e421cbc2d68f7e80e7) (q (ReplayFast.packedGroup 6 0x24b407680ea81e7496c317866b01e623d449b40f3a4b614ac335892d01d61bc4024893f01e324b49a8918081d718bc3f3850301d624c2076c6f111fe0122052c9a11002403434a89410b12029449f40eb800624ea06fc4a50ec60a3a02ac5bb00a9017e02f81c5027e069499a40d98c4a036a06bd227096d032e3398430819310ac3ee40c58026290200ec67d003902fe6558c0e8167047c313861d0c521a142d584f480e701cc59340af9bde036a052c4391259027e35888b4813b0b747bc4065a6fe2f0c0328b810d2e2dda038ca8d14e210d452b406f923e249c2e8892280d31654194406593e217445e14043980a2bb45d3935b169d00a6282806f02321df446c40139c16170c31c86b90052159c02193a916661a3c357801d002501561348294808700a42cb81390d72010c10e80711c520eb402a86b90b86010c2cb821d005204e40f692d700e2019485292c51c520eb42b380690a1e1ddc41b879d0d7e31ea038c67324be182a034c597008616542c48a89043a18e42e1918d0d7217dc2e78063986a326459f8b8f15ba018629d85fe8087165400c804280af1b9462b40298b2a145c01481e303d21624030805700361c142cb8a4701b6053c2e1855a80c300a42e186b90bee010c06d81e30a2a3c34302814e8087165c5234029805246d4021802925de003c01486390d7204242e1859701160182021c043005204248fc83af0b8618e435c806181921a3a021c029075e18e42e181090ad2187c81040298b8618e435c8597008607940f680630116018402a80db1e1a46342fb85cf00e2054c034832700524ea416e8143222e318c00f80a502ba0552038c0c9074101a602180630d72018406d8f0d03da07941dc8153064e192c072850f03bd018e2e186390d720e941d6875d1c52187c041856926aa119c9618d9880c3170c35c85f70086165c0f6808b00c20b742e040618086162402a848d0bd5015e06b80d90bd50156240805510ca058a02ac5c30c65010e35c85c30bee162428b85c30af206740f7400380d2010c2e2806100e2049c00186b90d5a010c030802300421acc35d801926fe01a4343805724c60124391933f05fe189c02a80bd0f561f9c83a88230cbe0c440318a911b7a2e02038c0af275101562e2858900aa15a202bc0431c3a018402b93a880c3010c2e2806108d5010e00186b90d5a3004021840307e201a4343840107ee01c437686b30d0620fc2ce40718062229a030c0030d721ab435d8687017d010e03080690006171435c8043024e034c237805b0202461c34381a70bde17d402483e30d5a300435d86b30d0619cc06583770dda1cac3ab84ab0352083c1049097107e136c00c8a8900e202cc1fc809d0736027c2e940b3a6fe14fc05e8813221640343ed8ced1ca633a204ecbe309ca317a038c01907c601c41fc809d11c62f8c62f8c5d27062b7204ec39b0139018603480030b8a010c09386ad0d764eda021c0030bde010c20886b900d21ab435d86b30d0e1a0c339844500c202fa038c0490a7e01c2030c021080a0fec2ce872307ba4cfc30e86270b0e51449af404380061ae402483e300d21aec35985f501661014030801900860ca432f826b146a0b947db40b38166000c2fa80690d721ab435d86b30b8a0314065c0030d5a1ae434380690d7602fc2e2812701a217bc359803504ca0f3c1f683d50b3a261498440c58d0e1a0c05f81a70ce6049c0698377035212ac0248c010dda00dc2a48d29018a1cac3b98209073a00645448ad9160a2a8c5818af115860db442f40c5a76e049a059c00300d21ae43568c010d761a1c2e29187016611ba05fcc010167148c22287230dda38d2038c0bd04d64dfc51a901f1379000e339800300d208dc71480710ace3682038c00300d2171411b8639231a16242ca80558032489c02183291512018c122805480cf18e495940138b8a159c2c493a900b216a2001c5c5002618e48c685890032165454483290b2e17140218063048a241c00140638032282a021c0191379004e33985c500c6019c222872300e2463400983dd008601c4059861d0c9a1c641ad40b38b1e5012054d43b154e2a541148abe802701a4902801280eb0cac5808b5904422eea021c0190155004e00985c500c6019c222872300e246340348075275202a4597858107f6100c02140a98a4202a2055c9f3151a2a0c5058a9f137902a62e285f700c6019c222872300e2463403480a9276e3a4a054c0132752018c03384450e4601a403a858107f60d8a021c50f00d6012443b80431481004e033806908ce461c00984d9085a0d8a009c0690b8a018c8c380670a4611143918071231a02a40818e931a4e0d6c17f80ab00260eec8b5818b12f225dc40c895e815301a42e28063230e019c29184450e4601c48c680750bee2cbc2c080af00ae02a4055c50f03e902a600983bb18c645ac0c5894c80cf01a403380758b8a168a022c2c50089019e29085c508de11ac02d806300d2049c08185f7015215fc03a81a90af615ac03391870ce635f4055868f240a343c6f88dff039637a2055c68b068e1a72054c5c508de049c043c10327c901ce2a38c1480e31a2c30a905080c701c41a2868b00e60f740348673010e33d40319031130a085a031c67308860f7467a80630f1615d4315827909e1021e29185c500e20d74345807307ba) (ReplayFast.packedGroup 6 0x19401580cb07fa0f8c25186dd0106003c31d8057042e171c27140578262129c31e864f0ca6195402b406d80da37cc25186dd20b2382a036cdf319ea00ac0658083001e128c31d827d00da171c075406d8a2e33d406f9355094e0ff41f1863d0c9e141c02bc057151101961f783fd001e1dd4424402b81960fbc1fe84a30dba003c01592490e5500ae04183fd09461b7431d8c270056056409d81a3025900ae32a86530c9e18f467a80df26aa2f440078083019600ac10d83ef07fa0f8c25186dd006e0824952806d0a0e501c544806f00af501c9528c5b065201947fb82a50c360e9c02b406f8caa193c5448cf50a0e194c1fe83e31c8e0ecc037402d8b8e00b2037cc1519c6336c6768369189d01b65e880c30032211c60985b5005b0bdc2af402b87de0ff41f18cf5094600b401590cd26de21b413e806f00da219400c406f894618ec068406d8c9e194c037890b123a2454036892281a30c342fd40cb87fa128c36e80830c76032c3298c2719ea032c290865307de0ff425186dd0106003c31d80ed083a107c0788775020603441c491270d91040e6ce88b705a20b5c15540f18ca6003c1c38775021a06b407840ed8196148432983ef07fa128c36e800f09ba056494480ed0eea03c601b86ed289d03b6065865309461a7c29284dd03a61b7467a800f0c7605d443684e31be6238482c810307123a5456340cb99ea074c07680f1039e032a078c42501da37cc1fe800f0eea04ec0e983ef09461b740418cf5001e1db437682770f5e138c07888e120b204242f983c082134edc9da8ac682070bbc1e040f18c321c6410c40ed9be6074c1fe84a30dba03b407881cf0716391c29440f18f8608ea076ccf5001e18ec06f87e90412171c166889b1ba5032e8568c331b3a198c155408399ea003c25186750cfe19c433984cb1a764d5404181cf215e032c15081d31539032e3399355010619c433a80cb03a630ca075c28100420c4a072c8db13c103861b78f3481af07644a240cd8a8a0f82031c063151100be302802e816b030c412408b9ade35cc34740899afa510c95384ca80b3016419c4077894602249dc40598b1e166c02c90a1064a04bc6f98076811312bc26540598c9e4284192863700b2127ca0c825b23ca095c38c922704b248c40108031006a19dc1e680d101c20394044815d08461ce426e8df30956312c04580d70532141449584bf02ca045c2da80b5160e2c241b88b1a816b436c6f28b1c811702d405b800f0d89016632790a1064a18dc081810901da022c38880cd01e2048402c93b909ba0494075405980b233dc85083250c9e03b42578119075a0d8405a80cf02ba12fc49a4119a1420c9435b81190dee460c1de4119a1420c9432780ed0e2218dc49a84bf0202045a078d0a1064a193c076808b01e242841d587110be63892066d0a1064a193c076808b0e2212b431b80cd0762165408c80310a9a12bc98b40cda1420c9432780ed01161c4431b80f1019a048409190a10c9e048419280ed026e04e46d3811882731adc32785630ace428419284ad0c6e003c447843b04660ac41de82310e7a0b5c0e987bd072504de8508325245e046668b8118824742841928637022d04862b285c7046d046625f8474822f0eb481040eb8aaa4ee2066c0ed01e21c4406780cd02ba12bc0928554819b03c4003871109ba18a425180eb08ea03341308eab1d5a47f475840eb8ace32e2045ccad27da44fc0458089049e033c082801f02ba11d4075825d1e623d0c0b48f208213428419281170242042208bc1c527950426327811709aa428408c812300660422091d0a1064a1bdc8c1934e82330c949ec87110c6e04640ae918301c2038c21183d906ba25ca08cc7110c6e00c401981250c5616542a641178e22045c08186b7214218dc08c84bf074a0ec40b280f1019a098474e831b024601641539116824738bc7578eab000e116c2368be08233040c850832508e9045e2448d288207193c85083250c6e045c9f6872902460f3c08c810328650466850832527da0462091d0a1064a4fb432780ed02333a8c7a7893502e605ac7998f2307621bdc07885672455045e32790a1064a046408b8935024603b6076814282471ca485083250c6e3d2c7518f4f1e9a05cc0b591fd1e663c8c00383b1075a1bdc08080f1204215949174117995a44fc787824f1e8e001c08b828d1e71046608c812181160224069880e823324d49e58033038a3a8c7a7817302d63ccc37b8f22822f001c7a691fb1e9504464598bcb05690436018801f20e21cf2084d135261d040e08d8415277d03ce9178e9881cf17b41de40dd8e16039c35482d10bed03360668eb71db1033606680dc81e30bf4230826304c23ce2076c4a30af903ae25c8f971ede05847a940d98cf609543ac8606814b025c3ff8d82804b14dc11782271099002e07585b901e6002c25380ed12fd002e07585b7127e03cc00580f11261002e079925b0ea2029407585b701b2195c295800b06622684400900d0286162434a8024801724a400e892d0cae0d8435d82d30206086c463800a82070d8400e86bb05a60bdc2cb86c9031a1384928839a81b324b44ae895b0fd64a3c10d812f01b22fe2079c0eb0b6e24fc31c80eb0b6a463400c40ed8c0624b2075c0f31342200492d87d12336086c29c855707c619ac253863f0a56)))) (q (q (ReplayFast.packedGroup 6 0x149400e402f8ce21194861401d8d621aa40fd83828003165403180010b12489c006c329003201c2005cb6f048a2ada000c0630b12165400e80190b960d7c000843b059e0ca403840018b9601dc00e835f07d6000c2ca858900c6004c1f98401080a0324376802f00161f0c926848b06aa00641948e3509da2a24000819d1a521914025825f1379002e00e85cb06be0fac03b840507e61bb406484010b2a018c04d8597002602bc059833100ae019c14b800d183a3e74418893901ca002c92c40b38026018c03b801d0b960d7c04d83eb080a0fcc37680af0192000c2ca80b325120ca40c540b38026018c03b801d0b960d7c04d83eb080a0fcc37680af019216541ac835504ea0ca4900818a815f0d7c3bd882d0aa212a204dc2f928f9007603b80af0b961624017809b016617d400e86d081670ad4155868704e617dc95c846e815f026c007881c8137165c0278077003a172c31c83db0b12172c04d825b11a6241a04dc59500c600642ee402f8d5a01dc2e5800f0ca61494293802f07d602c406e402f8b96003c1f585250a4e00ba03bc59500c60ca42e5858900ee096c349923111a617da03bc59701b616542c489bd00122a241228bee80e3177c0044063a61e172c03180770b1201c40098639013613c48c681ce813711649a7408785b24b0c2f5407780c60bdc35d83610b961b24158858900ee021c96b40778b9618e41b0801d1bbd01c635d85cb0c720d84a2440638c72421a02fc5950b2e017400c8a4680bb01742b083fd0b12165424e80af0802101c05d83f500be14942d0809b0a424dec44c89f30a4e16944de89d900e20884788405f80ba0ff42c4805f02a2194c03b405f80ba0ff420086710c72018c329805e80c7017420085950ac20ff42c4849d015e226420380bb098e0d0c17d81e7021621d42d3405d8a4202dc2f3801f0ca60f7c2cb906b099e128c2e785890c72165402e80db00c5017602e80b2816f170c056926d0d5a02dc1bf8418816f02342e185250a4e169490640b38ce24d72056c3810bd2341a052ccf5018d027e60d865a803f1ac4329835d0f120dfc290882b0a4e06b4980801e805700ac2b74097805606ca04ac02b11f1024e01591de812300ac40d408f8b7e08a49754083810628f42cd8a70811316ec181828a810728f42cb80c314d501be0378289051a38b2037cded050e37c2036ccdf15f2091460540659afe34040b58d64803f06bc0d6801f00c9019e2cb801309c1015e1988035828607cc06b80e0805700ac01a8395003100d601a8067005500d601a80570055019e061803511ba190c32d802a80af1624974888c806b21ac40180350fc6221c6dd8890806b4c4c43188030ece015a015c85d10aa00d4435802b109e212c180808f01260b94110812a80af490442a402b80da220c01587c10fc222446dd8013110d00ae44b86b500ce21f402b8091012a13e4015887880db2244033887d012a140c44b80931bf61654443406780ce148444e406780ce225c04a8093112201b43b587e11b7616cc443858b111901b601a80910126218c19e886a80cf0d7c44b8ac500af02b46d7403580b2225a011cd3b0a1e0724011800f0c761b2c40a853c804719c401186ab0057003c42b80110d461c0a011c4a30ca619c4007802300321ac442b802b0c760cb402b402b810601ba011c8990046149c2928604804701b4290800f10a2008c2938779070a09d403240238b8e00ac011806d006a214403387ff0a42034c7008089001e4952044c03510a2056401b83f509b20332033c02b00da00d442887ff0ca619c400884a30c76137469d83cf0dda1cf420580670829020e329800f0d620dfc29085270a4a4dbc41582ef0ef2079c04f402380da00ac04b80350ffe008c42080b70202027c04b802b00da00d429080230ca6004431d8083011200cc0f5873c8113172c04b80350ffe008c05b80cf1082003c01b81ad0ea60fd42198569099e02cc14f8357165e17da011c0970046016c225408380220d8a01ac4a3006a0c24265852105c501b601586530ce2003c251863b00da020c010865d043d020e04d8089012e01b432986710022003c251863b0ffe029426780eb01060d8a052c0970ffe029432986710c764f1c02d87650eda4a2a04dc6530ce2128c31d809b042e13249e38848811301b440580891be501b62e6806c811304f43298671094618ec106823b010718ec251813b0ca619c4106830d0ac64aa2037c671001e18ec3588857209e01b632986710022128c31d85cb2886164c264402b865a00aa032c72b09760d5a015c671001e00ac35888570ca6128c31d8057863a05d42e382f707ca3702015c63b0a42145c008800f0cba035c0f9832f270a14347cd40118056004431d90868057004402b802b0106003c365832d06f1004600780830d96015c69d83fd00220064541401199ea015c061806d195e00ac0f980d700560cbc6eb80c31a760ff400787750b8e4a941ff83ef010633d431d8df30d1e04fc356811f023a0194071912d1f36004436a85fd05ea4eb2008c38b002101b60618d3b07fa003c3ba85c700560cbc1ff83ef1c42512c35681f3027e035c0448523023e01961238e350021015e69d802b0946193c6f984250af900ae69d8cf5019600ac02b817b0f29015e06583ef09461b740078065060e037c67a806d26aa) (ReplayFast.packedGroup 6 0x141de83b9005218dc196859f0ba900160178521007600540258005005218dc80a832901ee39146da80091cc2399423b82bd037a01da017c615002a1a2c1aa80050052183434186370c2600bc1de83b9065a05fc26e403b885e00a434186890bee12342e78015009618e430a868b0c6e006435390c306aa03e49468067055a2bfc581865f06cd005600a80050c1a184c22e4015803a019400a86390c761a2401f804b00ce0f8c00a8267003a164401486830d1217dc2e7848d00760064278403f81f246ec2378d5a807718e431b8b030f262bfa00ac1cd003a164431c86150d16184c02685cf002a0d4c01d806f00521a2c3448d0f055a010201dc06d0d1600742c88689009a00542e781cd005201d4156803b008237c201dc1cd0d1618541a9803f007601e201fc03d007e05246b4403b857600a43458689055a012c033801d01ee065c2c886390d0618dc31d807d117a1b6402e910100b6445c29980410076381c03588d080f3012c0338e1b1c1a0af46f4803f050a505a03ac68b0c2a0d4c31c861300df48bc4c782ea80db0074032c0050859013601486830d1217da017c6390c6e00ba025c01d0d061a242c88906808318e431b865f003201d2002c00500521a2c341804100960ef480a404b803a1a0c01486890bee01162c88014808300a43418689003a17dc2c88015000a34ac014868b0d0618dc80a83b9205a0cb201cc3291cb5001600e80290d061a242fb80f70b22109420d80051d0e395402080391c0e01b402682430dc23a443a682e9207638fc2908086807300a472a801d0b2218e43418689046e081c14188bd1c4d001600e84250c7218ec0ee8005008201140eb8d78800b077400e84250b2203dc341868909b218e431d804b0db244240028237245e081c1418039244200a40328d6d090635aa002c005003a106c01486830d1217dc2e785910c721a2c31b806f2076148404382ad0cbe01d6932807480df00140ee84d91ad2361c0b582af28b236aa025c0290c7218ec03d815f02d601946c880f3009a012a002c0290d061a242fb85cf003a109426c846b011a01e40ee80f70c7218ec03787a322c6001403d807d02be01940798066800b0014022408d8c6e18ec024850f0a2e32a203cc0290d061a244c085f680df03dc31c806f046e0a0c002803900f200a49148e50807300a404640058d1211ac0ee80290c721a2c01c800500820efc7268e1f1d06366c6bc82a308ee0aec0b580931bb9023672688bd1c3d01e645e92291c4501be07b804500ce01e4037922900ce01f4370874d0db244048848d9f1c06388c0b582af057245441c78dbf1c7639dc1ca8e5c80f300a407b804500ce01f436c91010c5a393467c8e1f1bfa3a0c6cd8477057622f48a8816b0122028407a807880ef098404b40718052386c1308e4880df00a468c82431ca101b601481f880d700644868249013e4244101406780ce01ac68782611bd101ae131823480cf00a468c8df104be384202ec02900de35346a082851a9101361318f60809700a46f880f50c6e01ec0af832d1be901160228d25009a343a022c041007e37f2015cda31bc6389c73d8e8d1afe0c6c07d82c708f200aa021c1831a7100a601480378b220072017cc5b0186264a014c029020e48c405386390c1a18dc31d86131aee17c42ce8237085213740d08d39030213cc19893a9018e2a2432f836f1e8100b632f8d688053029c91880290c6e18e411b863b065a34746fa80090cbe02a4022825f01862bac0998ab4805318e431b859d0c72029c0148237066a0bec1a182f3246218dc72385f1005a2a2432f8de91c12381c05f856d0a5e37fc6e3841d0d3100b62f88e470c72029c11b82fb05e6057c31d80c3018e00b401b8043005e0c8a021c6391bd2371c297806c806f1a240ab8126805f137c2a7402d8c7208dc7348e071c4e34ac74b80f708f60e8c054825f00ea00fc164809506ea39ea014c0a705c218e431b8237065237d432f80a9047200648b48074803b1af4523801d0186031200ec0d51482007452389fb0c86196c40187510092278c3cc93332301007600e8a4700d627ec3218c130cb6200c3a889c90b7627c49ad89ac803b03540008a408033006400e80630059007601685970a42194c016863900961494017805d0b9211ac016805d0096023428b85210ca618e4292802f20d600a45e886b1047a172433883e307e610140388589120e007403385610ace173c32c880310121d443d687df006e0bfc02180770e61010e01480430e6100de31c862b26d212bc01b40438136275c4e784c116460614021409b8b764d844f84077934616ec4dd407197a2195c6408be311c616ec24940678c860c8202ec02d002600b4290804b00ba16242cb8bd1026220dc2c6405d80ba00b2025c02d0ca61ac41bf86a90c720d742c2402d805a148428b80670b62012c04180c3117601dc0618657016a1b0c32c88030ea21eb49578070805b012c016807780220294025402d805a129c2908517015a019c02582590b62030c43280830cda194c2928343003a0bec45780810b9e02c403b839b136d01de0248657199201dc26f88690b1901de5a98ce113d628640308af8805b02b42d8886521e608dc1a18e75261e1a9c0164071a2422e92033c59100970b9c02585e1261e031a025c2e70f1e0dfc43285e10ca2)) (q (ReplayFast.packedGroup 6 0x34ec1f1804f00720054011807b0a5a010200ac003009e00e400780191a760f8c6f9812f00820c0c18a806300f50036006800a801f000c0058d3b08020032002c00b000a003628780a0800b000c0a68005014e006429b807b0082023c01f40058006002c0318022800701f400580af0072000c111807b0136027c00585cd001e0012001c00d0136027c00585390b8a0014001804f001e01ec02a80530a26173c2ff8040801b002c28b804a80170034046808b009200e42528e13025e002c33c80030b12013c40880a7085e491c3f29075233a0102006c08b011a000c00c804f00fa01042f180388017012c004c5210086002401b801f0e320032004c0830cda00b401b85170012016c02180a7011a005c00c809d009a34ea004c653001600b4004939312e61ab435485cf010619b401b8517002a0bfc010833b00be029c01c808d00324a9404e938904da1eac5d4807307c641d421784350dae368424c807e8043244c28b8049005a00dc053803924c600f424d807b072200fa00bc0390a2e01240168044802b002435686a9240e173c9c9802d0a2e19c41ad80150866099c6e1827b09a612bc02480210cca051c01c8017045a006200bc01f0a2e0f242cb822b00ad002e041801f001200b401b85170d5a19c404c92891afa07340d68017006200cc185903b00a2194c9c986a9005e00a400a827b0e16165402f800b0ac603a401c80351f8a3f0479f83bb1f623d940af8437021d014602d81cd006e19c401786a100a1016e00f806880a3007c83e8328803f00b400f8008808b011400c402d805a0022026c3e30a2100be0d68745025200ba022c0a52711002600480438b360072017d071002900a6338802902d9002601b86ad0012506438c8d7a801300bc0318329006e02b4004402f808200dc05380390a7600bc02f80190152027442680b4805f18d401b80a70a76145c35680490ca600bc0268089008500be329807b006e029c29d802f0b8a088402280650bf2018405c80710b9e0b849064045806e029c356864926b61d543a787df0eb641fc1b288b1168900be01b80a70d5a00bc03f804500ce021402d80510652018c040935b0e9e1d6c37f83650072194c458806080b700dc16d402f805e01ba005c001006e029c1948009001601f4110805100b501be01b80a700324a942de806f014a018c058807d044e01d403b80790cde175a037c0190b7a00dc0538e41003216f401b80a70a6e145c03789eb00ee142c1a0406f803201bc11780b280df00642de8037014e14dc2ac87d50a2e01bc026850b247502d605a87eb009902d654f80b38fd60192058c517011502ae00080aa80c7018c05540af8026006600c8a82815b00642ef400b8032002a02bc01900ad00d600c803480e7006403940ab803202aa054c0190c81029e00c8a88814b006432f40a18032141a04fc01903fd027600c80bc8137006414e40978032030204ac01906dd024e00c937e81230064304408d80324d02045c0192651021e00c8898810b00645fe408180322d1a03fc019173901f600c89bc80f700644ec407980322e0203bc01916ed01d600c8b6e80e300645ef406f80322bf2036c019160901ae00c8c2080cf006461f406580322f4a02ec0191785016e00c8b2680a7006451a404f80322882026c0191599012e00c8a90808b0064573404380322a8a020c01913e500fe00c8a0a807b0064532403b8032018ca034039951a006601780190072030c54240398072030c5404039934220243ef803901860074502855314fd00e606189b7005f165c00e401b8b8a1aec00d4005800a1d72016c005094100ae00286cc80530014369401b800a1a3a00ac0050c55001e29a8de5015100160268005002a1a24345801b0c7208dc0298d8d041206c40c385d90076001a00dc01b03ba00bc00d945f025e001c00a8005005218e434586370d12381c214865f056a0ab407f86f9116613cc16c8de302be368c0db85ed005615fc40f401b800e00bc00a80050c1a184c21490c9000a00a431c868b0c6e18ec34488b302860ad40164007800a00a43458689003604d4003401b8e860012003c005009e001400a801b030e00bc01c8007010a00bc31c86370cbd001e0148d691ada0a3400340398c6e276200dc02f002a001401486390d1618dc31d8689049e44fc15a836f003600b2017c015000a00bc0c48105005218e434586370d12044445991f9066211cc063402f8c7600642e7802f24ca105c017812f007200ee0028081002a0604014868b0d0618dc08a859f01cd00e601781dd000a00a431c86371caa167402787430ad615fc6af8e0701de389a017c01d0c76006400a85cf0d06006c6bf802f24ca14cc089402f802a00140c080050c1a184c11f401b800a18ec0c38142802b005400e80050c1a18ec30984290036137469c811b19cd006e002842b1cbe39a4214860d0d161a0c31d86890c26010c6ea852f14ba12f4102808a802b0014341853309fa0414246801b1c6200bc7308015003a00242c8809c805f0014214801c802b001408280291c8a03f42958479092a1e9c021874d17960ae46fa400580521a0c34485f7000a011400e4005800a18dc01c8029000a39240258e1b0576348407a80710c7218ec1ca82ed0e92458c3608d4b00fe00f46fc815f01e635d2002c68b00521a0c01782930bd2) (q (ReplayFast.packedGroup 3 0x1f549608037014d001602980ab008201ec004804b00060012000c001003216dc01c400180020032002c04f033601f2001c015002200140208009007e024c001807b008e01f200ac67500220d7400d4011807e0024020830100f6014c025836d18de01f2006c0390b7601ea003c01d0b2e164419d8009014e33d40088097003202940018017002a19a400687bf000d005e05280190a6e33d404b80090666017200ac06b004a01b2007d1ed00b2391c04a400d8c620362005c019044e0102002c03b0121000e002800310a2128c69d8655001e003467a8027010e002c33a86ed0056258c91585768017000c005800f0032) (ReplayFast.packedGroup 1 0xe859b000e010403e800500c60004110807a8003002400280630006012400080a3009d002603e80130016010400080130032001400783170eaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35142 : (runProg 6 (evenMask 217) (s35142,get4 s35142 0) p35142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h36 h40 h64 h78 h84 h90 h91 h104 h107 h108 h110 h111 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R Z7772 u108 108),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5466 u91 91),Z1755,Z1755⟩,⟨(R u57 Z2942 57),Z6376,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z185,(R (R Z4094 u14 14) u78 78),Z185,Z185⟩,⟨(R Z1075 u117 117),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5668 u36 36) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),Z6604,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4500 u36 36) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5182 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u110 110),Z5958,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3417,(R Z6897 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z580,Z4825,Z580,Z580⟩,⟨Z1588,(R Z5350 u90 90),Z1588,Z1588⟩,⟨(R u116 Z2647 116),Z6168,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3632,Z7332,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R (R Z4977 u14 14) u78 78),Z875,Z875⟩,⟨(R u107 Z1805 107),(R Z5508 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z259,(R (R Z4126 u84 84) u90 90),Z259,Z259⟩,⟨Z1113,(R Z5067 u84 84),Z1113,Z1113⟩,⟨(R Z2105 u43 43),Z5712,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u111 Z3254 111),Z6734,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5211 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 (R u107 Z2439 107) 111),Z5994,(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,⟨Z3472,Z7039,Z3472,Z3472⟩⟩,⟨⟨(R Z623 u14 14),(R Z4900 u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1635,(R Z5374 u90 90),Z1635,Z1635⟩,⟨Z2722,Z6212,Z2722,Z2722⟩,⟨Z3690,Z7489,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z919,(R (R (R Z4996 u14 14) u36 36) u78 78),Z919,Z919⟩,⟨Z1898,Z5541,Z1898,Z1898⟩,⟨(R u57 Z3020 57),(R Z6480 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4274 u90 90),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z5768,Z2157,Z2157⟩,⟨Z3319,(R Z6789 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4746 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1475,Z5258,Z1475,Z1475⟩,⟨Z2530,Z6046,Z2530,Z2530⟩,⟨Z3530,Z7088,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,(R (R Z5414 u90 90) u117 117),Z1658,Z1658⟩,⟨(R u62 Z2792 62),Z6272,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3738,(R Z7522 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4066 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5016 u14 14) u78 78),Z976,Z976⟩,⟨(R u40 Z1940 40),(R (R Z5594 u36 36) u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u116 Z3106 116),(R Z6542 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4355 u91 91) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨Z2255,(R Z5839 u117 117),Z2255,Z2255⟩,⟨Z3357,(R (R Z6844 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z4785 u90 90),Z547,Z547⟩,⟨(R u126 Z1541 126),(R Z5309 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2589 116),Z6098,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3577,Z7203,Z3577,Z3577⟩⟩,⟨⟨Z783,(R (R (R Z4939 u14 14) u78 78) u90 90),Z783,Z783⟩,⟨Z1706,(R (R Z5443 u36 36) u91 91),Z1706,Z1706⟩,⟨(R u120 Z2856 120),Z6328,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3801,(R Z7596 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z5483 u91 91),Z1760,Z1760⟩,⟨(R u57 Z2947 57),Z6398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4100 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1082,(R (R Z5049 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5685 u36 36),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3204 126),Z6628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4546,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5194 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2360 62),Z5968,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨Z589,(R Z4842 u36 36),Z589,Z589⟩,⟨(R Z1600 u91 91),(R (R Z5355 u36 36) u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6180,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3641,(R Z7366 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3898 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R (R Z4981 u14 14) u78 78),Z882,Z882⟩,⟨(R u116 Z1854 116),(R Z5517 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2963 121),(R Z6436 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4150 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1121,(R (R Z5074 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3259,Z6739,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5222,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u111 Z2451 111),Z6008,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3501,Z7044,Z3501,Z3501⟩⟩,⟨⟨Z644,(R (R (R Z4907 u14 14) u78 78) u84 84),Z644,Z644⟩,⟨Z1642,(R (R Z5378 u90 90) u117 117),Z1642,Z1642⟩,⟨Z2735,Z6236,Z2735,Z2735⟩,⟨Z3696,Z7494,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4050 u14 14) u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,(R (R (R Z5001 u14 14) u36 36) u78 78),Z938,Z938⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z6498,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4294 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5109 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u108 108) u110 110),Z5774,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3324,(R Z6802 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4751 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1481,Z5267,Z1481,Z1481⟩,⟨(R u121 Z2547 121),Z6054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7097 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4925 u14 14) u36 36) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R Z5420 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2815 126),Z6296,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3762,(R Z7530 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4070 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5029 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1969,Z5630,Z1969,Z1969⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5150 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z5858 u117 117),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨Z553,(R Z4792 u90 90),Z553,Z553⟩,⟨Z1557,(R (R Z5321 u90 90) u91 91),Z1557,Z1557⟩,⟨Z2611,Z6114,Z2611,Z2611⟩,⟨Z3593,(R Z7223 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z802,(R (R (R Z4944 u14 14) u78 78) u90 90),Z802,Z802⟩,⟨(R Z1734 u36 36),(R (R Z5448 u36 36) u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 Z2860 120),Z6350,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3818,(R (R Z7648 u28 28) u108 108),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4967 u14 14) u36 36) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5494 u91 91),Z1765,Z1765⟩,⟨(R u121 Z2951 121),Z6406,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1095,(R (R Z5056 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R u40 (R Z2053 u36 36) 40) u56 56),(R Z5691 u36 36),(R (R u40 (R Z2053 u36 36) 40) u56 56),(R (R u40 (R Z2053 u36 36) 40) u56 56)⟩,⟨Z3211,(R Z6658 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5201 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 Z2430 111),Z5976,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3441,Z6953,Z3441,Z3441⟩⟩,⟨⟨(R Z596 u108 108),Z4862,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1604 u91 91),(R (R Z5362 u36 36) u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6190,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3647,Z7416,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R Z4986 u14 14) u78 78),Z897,Z897⟩,⟨Z1874,(R Z5525 u36 36),Z1874,Z1874⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6454 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,(R Z4168 u84 84),Z289,Z289⟩,⟨Z1126,(R (R Z5078 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z5739 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),(R Z6744 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z450,(R (R Z4737 u14 14) u78 78),Z450,Z450⟩,⟨(R (R Z1446 u84 84) u90 90),Z5229,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6029,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3512,Z7068,Z3512,Z3512⟩⟩,⟨⟨Z651,(R (R (R Z4911 u14 14) u78 78) u84 84),Z651,Z651⟩,⟨Z1649,(R Z5396 u90 90),Z1649,Z1649⟩,⟨Z2744,Z6248,Z2744,Z2744⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4056 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z5006 u14 14) u78 78),Z943,Z943⟩,⟨(R Z1923 u117 117),Z5576,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3055 121),Z6510,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4322 u36 36) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5117 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 (R u107 Z2226 107) 111),(R Z5779 u117 117),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3333,(R Z6814 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z515 u43 43),(R Z4758 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1490,(R Z5273 u117 117),Z1490,Z1490⟩,⟨Z2567,(R Z6062 u28 28),Z2567,Z2567⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4930 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1692 65),(R (R Z5427 u91 91) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z6306,Z2836,Z2836⟩,⟨Z3776,Z7581,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4076 u14 14) u36 36) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5034 u14 14) u78 78),Z1049,Z1049⟩,⟨(R Z1975 u110 110),(R Z5648 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4441,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u120 Z1212 120),(R Z5155 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨Z561,(R Z4798 u90 90),Z561,Z561⟩,⟨Z1566,(R (R Z5326 u90 90) u91 91),Z1566,Z1566⟩,⟨(R Z2635 u52 52),(R Z6131 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3609,(R Z7248 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1743,(R (R Z5453 u36 36) u91 91),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6358,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3824,(R Z7696 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z4972 u14 14) u78 78),Z859,Z859⟩,⟨(R Z1791 u43 43),(R (R Z5499 u91 91) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4116 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5060 u84 84),Z1104,Z1104⟩,⟨Z2083,(R (R Z5703 u36 36) u117 117),Z2083,Z2083⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6700 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4674,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1352,(R Z5206 u90 90),Z1352,Z1352⟩,⟨(R u111 (R u107 Z2434 107) 111),Z5986,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,⟨Z3447,(R Z6993 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z615,Z4883,Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5367 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2706 116),Z6200,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3663,(R Z7444 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R (R Z4991 u14 14) u36 36) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z5536,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,Z4230,Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z5746,Z2141,Z2141⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6754 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4741 u14 14) u78 78),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5251 u36 36),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6038,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7082,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R Z5406 u90 90),Z1654,Z1654⟩,⟨(R u62 Z2780 62),Z6260,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3732,Z7513,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4061 u14 14) u78 78) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5011 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1930,(R Z5583 u117 117),Z1930,Z1930⟩,⟨(R (R Z3092 u52 52) u64 64),Z6532,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 (R u107 Z2233 107) 111),(R Z5824 u117 117),(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3351,(R Z6835 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z523 107),(R Z4768 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1498,Z5302,Z1498,Z1498⟩,⟨(R Z2582 u52 52),Z6076,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3570,(R Z7141 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z777,(R (R Z4935 u14 14) u78 78),Z777,Z777⟩,⟨(R u65 Z1700 65),(R Z5437 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4083 u14 14) u78 78),Z162,Z162⟩,⟨Z1070,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1070,Z1070⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5661 u36 36),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 Z3191 62),Z6580,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4482 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z5172 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2320,Z5923,Z2320,Z2320⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨Z574,(R (R Z4809 u91 91) u117 117),Z574,Z574⟩,⟨Z1577,(R Z5339 u90 90),Z1577,Z1577⟩,⟨(R u116 Z2643 116),Z6138,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4953 u14 14) u78 78) u91 91),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1750,(R Z5459 u91 91),Z1750,Z1750⟩,⟨(R u57 Z2938 57),Z6366,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3835,(R (R Z7737 u28 28) u108 108),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R Z7778 u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5467 u91 91),Z1756,Z1756⟩,⟨(R u57 Z2944 57),Z6378,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4095 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1076,(R (R Z5045 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5670 u36 36),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z6606,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4506 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2351 62),Z5960,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z6900,Z3422,Z3422⟩⟩,⟨⟨Z583,Z4828,Z583,Z583⟩,⟨Z1589,(R Z5351 u90 90),Z1589,Z1589⟩,⟨(R u116 Z2649 116),Z6172,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3633,Z7334,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R Z4978 u14 14) u78 78),Z877,Z877⟩,⟨Z1814,Z5513,Z1814,Z1814⟩,⟨(R u121 Z2960 121),Z6426,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z263,(R (R Z4128 u84 84) u90 90),Z263,Z263⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5713 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3255,Z6735,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z424 65),(R Z4716 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5212 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 (R u107 Z2440 107) 111),Z5996,(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,⟨Z3489,Z7040,Z3489,Z3489⟩⟩,⟨⟨Z625,(R (R (R Z4904 u14 14) u78 78) u84 84),Z625,Z625⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨Z2726,(R Z6218 u108 108),Z2726,Z2726⟩,⟨Z3691,Z7490,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R (R (R Z4997 u14 14) u36 36) u78 78),Z924,Z924⟩,⟨Z1899,Z5545,Z1899,Z1899⟩,⟨(R u57 Z3022 57),Z6492,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4282 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨Z3321,Z6793,Z3321,Z3321⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4747 u14 14) u78 78) u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1476,Z5262,Z1476,Z1476⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7091 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5417 u90 90),Z1659,Z1659⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6280 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3739,(R Z7524 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4067 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R (R Z5017 u14 14) u78 78) u117 117),Z982,Z982⟩,⟨Z1943,(R Z5596 u36 36),Z1943,Z1943⟩,⟨(R u116 Z3115 116),(R Z6544 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4362 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨Z2258,Z5841,Z2258,Z2258⟩,⟨Z3359,(R Z6847 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z548,(R (R Z4787 u36 36) u90 90),Z548,Z548⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5315 u36 36) u90 90) u91 91),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u116 Z2590 116),Z6100,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩,⟨⟨Z791,(R (R (R (R Z4940 u14 14) u36 36) u78 78) u90 90),Z791,Z791⟩,⟨Z1712,(R (R Z5444 u36 36) u91 91),Z1712,Z1712⟩,⟨(R u120 Z2857 120),(R Z6334 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3803,Z7605,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5488 u91 91),Z1761,Z1761⟩,⟨(R u57 Z2948 57),Z6400,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4101 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1083,(R (R Z5050 u14 14) u78 78),Z1083,Z1083⟩,⟨(R u71 Z2022 71),(R Z5686 u36 36),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z6632,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4548,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1280 121),(R Z5195 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2362 62),Z5970,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6935,Z3428,Z3428⟩⟩,⟨⟨Z593,(R (R Z4845 u36 36) u117 117),Z593,Z593⟩,⟨(R Z1601 u91 91),(R (R Z5356 u36 36) u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u116 Z2694 116),Z6182,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,Z7399,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3903 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R (R Z4983 u14 14) u78 78),Z884,Z884⟩,⟨(R u116 Z1860 116),Z5519,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2964 121),Z6448,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R Z4152 u84 84),Z270,Z270⟩,⟨Z1123,(R (R Z5075 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5731,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3291 126),Z6740,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4734 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5223 u36 36),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2454,(R Z6014 u108 108),Z2454,Z2454⟩,⟨Z3503,(R Z7049 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4908 u14 14) u78 78) u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1643,(R Z5380 u90 90),Z1643,Z1643⟩,⟨Z2738,Z6238,Z2738,Z2738⟩,⟨Z3703,Z7495,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4051 u14 14) u78 78) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R Z5002 u14 14) u78 78),Z940,Z940⟩,⟨(R Z1920 u117 117),Z5565,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3045 121),Z6500,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4306 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5775 u117 117),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3325,(R Z6808 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z493,(R (R Z4752 u84 84) u90 90),Z493,Z493⟩,⟨Z1484,Z5270,Z1484,Z1484⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,Z7099,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4926 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5423 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z6298,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3763,Z7533,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4071 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5030 u14 14) u78 78),Z1044,Z1044⟩,⟨(R (R Z1971 u104 104) u110 110),Z5631,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6555 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4405 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R Z5151 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z5859 u117 117),Z2295,Z2295⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨Z555,(R Z4793 u90 90),Z555,Z555⟩,⟨Z1558,(R (R Z5322 u90 90) u91 91),Z1558,Z1558⟩,⟨Z2613,Z6118,Z2613,Z2613⟩,⟨Z3594,Z7240,Z3594,Z3594⟩⟩,⟨⟨Z803,(R (R (R Z4945 u14 14) u78 78) u90 90),Z803,Z803⟩,⟨(R Z1735 u36 36),(R (R Z5449 u36 36) u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2877 u117 117),Z6352,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3820,(R Z7688 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4968 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5495 u91 91) u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4108 u14 14) u78 78) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z5692 u36 36),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨Z3229,(R Z6660 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z396 1),(R Z4636 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5202 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u111 Z2431 111),Z5978,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3443,(R Z6961 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z597 u108 108),Z4863,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1605 u91 91),(R Z5363 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u116 Z2700 116),Z6192,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3649,Z7436,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3986 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R (R Z4987 u14 14) u78 78) u117 117),Z909,Z909⟩,⟨Z1877,(R (R Z5528 u36 36) u117 117),Z1877,Z1877⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z292,(R Z4171 u84 84),Z292,Z292⟩,⟨Z1127,(R (R Z5081 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6749,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z456,(R (R Z4738 u14 14) u78 78),Z456,Z456⟩,⟨Z1447,(R Z5231 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z6030,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R (R Z4913 u14 14) u78 78) u84 84),Z705,Z705⟩,⟨Z1650,(R Z5397 u90 90),Z1650,Z1650⟩,⟨Z2745,Z6252,Z2745,Z2745⟩,⟨Z3725,Z7503,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5007 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1924,(R Z5577 u117 117),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6512,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4326 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5121 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u107 Z2228 107) 111),Z5782,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3337,(R Z6819 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z517 u43 43),(R Z4762 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1495,Z5292,Z1495,Z1495⟩,⟨Z2570,Z6068,Z2570,Z2570⟩,⟨Z3566,(R Z7124 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4931 u14 14) u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1694 65),(R Z5429 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,Z6308,Z2837,Z2837⟩,⟨Z3778,Z7582,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4079 u14 14) u78 78),Z141,Z141⟩,⟨Z1050,(R (R Z5035 u14 14) u78 78),Z1050,Z1050⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5649 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4469 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5156 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z5906,Z2313,Z2313⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨Z564,(R Z4799 u91 91),Z564,Z564⟩,⟨Z1571,(R Z5330 u90 90),Z1571,Z1571⟩,⟨(R Z2638 u52 52),(R Z6132 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3610,(R (R Z7253 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1744,(R Z5454 u91 91),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6360,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3825,(R Z7701 u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z4973 u14 14) u78 78),Z864,Z864⟩,⟨(R u107 Z1793 107),(R Z5502 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2956 121),Z6414,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4118 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5062 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5704 u36 36) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6713,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5207 u90 90),Z1358,Z1358⟩,⟨(R u111 Z2435 111),Z5988,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z618,Z4884,Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6202,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3665,(R Z7447 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4992 u14 14) u36 36) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6470,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4254 u90 90) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,(R Z5748 u117 117),Z2149,Z2149⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6755,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z470,(R (R Z4743 u14 14) u78 78),Z470,Z470⟩,⟨(R Z1470 u30 30),(R Z5252 u36 36),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7083,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5407 u90 90),Z1655,Z1655⟩,⟨(R u62 Z2781 62),Z6264,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4062 u14 14) u78 78) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R (R Z5013 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z5586,Z1931,Z1931⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6534 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4346 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5126 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u107 Z2234 107) 111),Z5826,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,⟨Z3352,(R Z6839 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z526 107),Z4770,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1499,(R Z5303 u117 117),Z1499,Z1499⟩,⟨(R Z2584 u52 52),Z6078,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3572,Z7176,Z3572,Z3572⟩⟩,⟨⟨Z778,(R (R Z4936 u14 14) u78 78),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5438 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),Z6316,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3784,(R Z7590 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4084 u14 14) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1072 u117 117),(R (R Z5040 u14 14) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5662 u36 36),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6586 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4486 u36 36),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u120 Z1228 120),(R (R Z5174 u84 84) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u111 Z2332 111),Z5950,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨Z575,(R Z4812 u91 91),Z575,Z575⟩,⟨Z1579,(R Z5342 u90 90),Z1579,Z1579⟩,⟨(R u116 Z2644 116),Z6144,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3616,Z7309,Z3616,Z3616⟩⟩,⟨⟨Z811,(R (R (R (R Z4954 u14 14) u36 36) u78 78) u91 91),Z811,Z811⟩,⟨Z1751,(R (R Z5460 u91 91) u117 117),Z1751,Z1751⟩,⟨(R u57 Z2939 57),Z6368,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3837,(R Z7742 u28 28),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7793 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1757,(R Z5468 u91 91),Z1757,Z1757⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z189,(R (R Z4096 u14 14) u78 78),Z189,Z189⟩,⟨Z1077,(R (R Z5046 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5671 u36 36),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 Z3201 126),Z6608,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4510 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z5192 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z5962,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6906,Z3424,Z3424⟩⟩,⟨⟨Z584,Z4837,Z584,Z584⟩,⟨Z1594,(R (R Z5352 u36 36) u90 90),Z1594,Z1594⟩,⟨Z2658,Z6176,Z2658,Z2658⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,(R (R (R Z4979 u14 14) u36 36) u78 78),Z878,Z878⟩,⟨(R u116 Z1847 116),Z5515,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2961 121),Z6428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z266,(R (R Z4131 u84 84) u91 91),Z266,Z266⟩,⟨Z1116,(R Z5072 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u111 Z3256 111),Z6737,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1439,(R Z5216 u91 91),Z1439,Z1439⟩,⟨(R u111 (R u107 Z2444 107) 111),Z5998,(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,⟨Z3491,Z7042,Z3491,Z3491⟩⟩,⟨⟨Z637,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z637,Z637⟩,⟨Z1638,(R Z5376 u90 90),Z1638,Z1638⟩,⟨Z2729,(R Z6220 u108 108),Z2729,Z2729⟩,⟨Z3692,(R Z7491 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R (R (R Z4998 u14 14) u36 36) u78 78) u117 117),Z926,Z926⟩,⟨Z1902,Z5561,Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z6494 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4290 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5105 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z5772,Z2161,Z2161⟩,⟨Z3322,(R Z6796 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4749 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1478,(R Z5264 u117 117),Z1478,Z1478⟩,⟨(R u121 Z2541 121),Z6050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7094,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4923 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5418 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6292,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3756,(R Z7525 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4068 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5019 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1956,Z5606,Z1956,Z1956⟩,⟨(R Z3120 u108 108),(R Z6546 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z4380,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R Z5144 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2261,Z5845,Z2261,Z2261⟩,⟨Z3372,(R Z6852 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z4789 u90 90),Z550,Z550⟩,⟨Z1553,(R (R Z5317 u90 90) u91 91),Z1553,Z1553⟩,⟨(R u116 Z2599 116),Z6102,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3589,(R Z7205 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z794,(R (R (R Z4941 u14 14) u78 78) u90 90),Z794,Z794⟩,⟨Z1720,(R (R Z5446 u36 36) u91 91),Z1720,Z1720⟩,⟨(R u120 Z2858 120),(R Z6336 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3805,(R Z7629 u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4965 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5489 u91 91),Z1762,Z1762⟩,⟨(R u121 Z2949 121),Z6402,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,(R (R Z4103 u14 14) u78 78),Z194,Z194⟩,⟨Z1088,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1088,Z1088⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5687 u36 36),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3208 126),(R Z6638 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5197 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z5972,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,Z6947,Z3430,Z3430⟩⟩,⟨⟨(R Z594 u108 108),(R Z4847 u36 36),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1602 u91 91),(R (R Z5358 u36 36) u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u116 Z2695 116),Z6184,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,(R Z7401 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3974 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R (R Z4984 u14 14) u78 78),Z885,Z885⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5522 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2965,Z6450,Z2965,Z2965⟩⟩,⟨⟨(R Z273 u14 14),(R Z4162 u84 84),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1124,(R (R (R Z5076 u36 36) u84 84) u90 90),Z1124,Z1124⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5734 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6741,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4735 u14 14) u78 78) u90 90),Z436,Z436⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5224,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2467,(R Z6016 u108 108),Z2467,Z2467⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4909 u14 14) u36 36) u78 78) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1644,(R Z5381 u90 90),Z1644,Z1644⟩,⟨Z2740,Z6240,Z2740,Z2740⟩,⟨Z3708,(R Z7497 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R (R Z5004 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1921 u117 117),(R Z5573 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3046 121),Z6502,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4313 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5113 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),Z5777,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,Z6811,Z3326,Z3326⟩⟩,⟨⟨Z499,(R (R Z4753 u84 84) u91 91),Z499,Z499⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨(R Z2556 u117 117),Z6058,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,Z7100,Z3550,Z3550⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4927 u14 14) u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u1 Z1678 1),(R Z5425 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2818 126),Z6300,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3773,(R Z7568 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4072 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5031 u14 14) u78 78),Z1046,Z1046⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5639 u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6556 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4408 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u56 56),(R Z5152 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2300,Z5862,Z2300,Z2300⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩,⟨⟨Z557,(R Z4794 u90 90),Z557,Z557⟩,⟨Z1560,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1560,Z1560⟩,⟨Z2632,Z6126,Z2632,Z2632⟩,⟨Z3595,Z7241,Z3595,Z3595⟩⟩,⟨⟨Z804,(R (R (R Z4946 u14 14) u78 78) u90 90),Z804,Z804⟩,⟨Z1739,(R (R (R Z5450 u36 36) u91 91) u117 117),Z1739,Z1739⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6354,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3821,(R Z7691 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4969 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R Z5497 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2953 121),(R Z6410 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4114 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5058 u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u56 56),(R (R Z5694 u36 36) u117 117),(R (R u40 (R Z2055 u36 36) 40) u56 56),(R (R u40 (R Z2055 u36 36) 40) u56 56)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6672,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5203 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u111 (R u107 Z2432 107) 111),Z5980,(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z598 u108 108),(R Z4864 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1606,(R Z5365 u90 90),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6194 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3651,Z7437,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4989 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5530 u36 36),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6460,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4190 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R Z5082 u84 84) u90 90),Z1128,Z1128⟩,⟨Z2136,Z5742,Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z6751,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z460,(R (R (R Z4739 u14 14) u36 36) u78 78),Z460,Z460⟩,⟨Z1459,Z5241,Z1459,Z1459⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z5401 u90 90),Z1652,Z1652⟩,⟨Z2772,(R Z6254 u28 28),Z2772,Z2772⟩,⟨Z3727,Z7506,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1925 40),Z5580,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6518 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4328 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5122 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),(R Z5785 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R Z6829 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z518 u43 43),(R Z4766 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1496,(R Z5299 u117 117),Z1496,Z1496⟩,⟨Z2579,Z6070,Z2579,Z2579⟩,⟨Z3568,(R Z7130 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4932 u14 14) u78 78),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5430 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2839,(R Z6310 u28 28),Z2839,Z2839⟩,⟨Z3780,(R Z7584 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4080 u14 14) u78 78),Z153,Z153⟩,⟨Z1051,(R (R Z5036 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6576,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4470 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z5168 u84 84) u117 117),Z1222,Z1222⟩,⟨(R Z2316 u47 47),Z5910,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨(R Z569 u28 28),(R Z4800 u91 91),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1572,(R Z5334 u90 90),Z1572,Z1572⟩,⟨(R u116 Z2640 116),Z6134,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3613,(R Z7261 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1746,(R Z5457 u91 91),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6362 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3830,(R Z7729 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z866,(R (R Z4974 u14 14) u78 78),Z866,Z866⟩,⟨(R u107 Z1796 107),(R (R Z5504 u91 91) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5063 u84 84),Z1107,Z1107⟩,⟨(R u57 Z2091 57),(R Z5707 u36 36),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3237 u47 47),Z6731,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z418 65),Z4688,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1359,(R Z5208 u91 91),Z1359,Z1359⟩,⟨(R u111 Z2437 111),(R Z5990 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3470,(R Z7005 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z620 u14 14),Z4888,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6208,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3668,(R (R Z7449 u28 28) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4994 u14 14) u36 36) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R Z5538 u117 117),Z1894,Z1894⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4266 u36 36) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5766,Z2151,Z2151⟩,⟨(R u126 Z3306 126),(R Z6760 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z481,(R (R Z4744 u14 14) u78 78),Z481,Z481⟩,⟨(R Z1471 u30 30),(R (R Z5254 u36 36) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2521 57),Z6042,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3525,Z7084,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R (R Z5408 u90 90) u117 117),Z1656,Z1656⟩,⟨(R u62 Z2789 62),Z6268,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3735,Z7516,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4063 u14 14) u78 78) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5014 u14 14) u78 78),Z971,Z971⟩,⟨(R u40 Z1936 40),(R Z5588 u36 36),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6536 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4347 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5136 u36 36) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5828 u117 117),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u91 91),Z4778,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1530 126),Z5305,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2585,Z6080,Z2585,Z2585⟩,⟨Z3574,(R Z7192 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2849 u56 56),Z6318,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3786,(R Z7591 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4091 u14 14) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1073 u117 117),(R (R Z5041 u14 14) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5665 u36 36),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),(R Z6588 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4490 u36 36),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1229 u84 84),(R Z5176 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2334 111),Z5954,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨Z577,Z4813,Z577,Z577⟩,⟨Z1581,(R Z5346 u90 90),Z1581,Z1581⟩,⟨(R u116 Z2645 116),Z6148,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,Z7320,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5462 u91 91),Z1752,Z1752⟩,⟨(R u57 Z2940 57),Z6370,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3839,(R (R Z7755 u28 28) u108 108),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R Z5469 u91 91) u117 117),Z1758,Z1758⟩,⟨(R u57 Z2946 57),(R Z6386 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4099 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5681 u36 36),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R Z6614 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4534,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),(R (R Z5193 u90 90) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2356 62),Z5964,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z6918,Z3425,Z3425⟩⟩,⟨⟨Z586,(R Z4839 u36 36),Z586,Z586⟩,⟨Z1595,(R (R Z5353 u36 36) u90 90),Z1595,Z1595⟩,⟨Z2665,Z6178,Z2665,Z2665⟩,⟨Z3637,(R (R Z7358 u28 28) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R (R Z4980 u14 14) u78 78),Z879,Z879⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R Z6434 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4142 u36 36) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1119,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1119,Z1119⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u111 Z3257 111),(R Z6738 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z428 65),Z4732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5220 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u111 (R u107 Z2446 107) 111),Z6004,(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩,⟨Z3498,(R Z7043 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z641,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),Z641,Z641⟩,⟨Z1640,(R Z5377 u90 90),Z1640,Z1640⟩,⟨Z2731,Z6232,Z2731,Z2731⟩,⟨Z3694,Z7493,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R (R Z5000 u14 14) u36 36) u78 78),Z935,Z935⟩,⟨(R Z1918 u117 117),(R Z5562 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3031 57),(R Z6496 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4292 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5107 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨Z3323,Z6799,Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4750 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1479,Z5266,Z1479,Z1479⟩,⟨(R u121 Z2542 121),Z6052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7096,Z3546,Z3546⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4924 u14 14) u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u1 Z1666 1),(R (R Z5419 u36 36) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6294,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3760,(R (R Z7527 u28 28) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4069 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5020 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1957,Z5611,Z1957,Z1957⟩,⟨Z3124,(R Z6548 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z333 71),Z4384,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5146 u84 84),Z1203,Z1203⟩,⟨(R (R Z2264 u36 36) u43 43),Z5855,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3373,(R Z6880 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z551,(R Z4791 u90 90),Z551,Z551⟩,⟨Z1554,(R (R Z5320 u90 90) u91 91),Z1554,Z1554⟩,⟨(R u116 Z2602 116),Z6110,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R Z7217 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z801,(R (R (R Z4942 u14 14) u78 78) u90 90),Z801,Z801⟩,⟨Z1729,(R (R Z5447 u36 36) u91 91),Z1729,Z1729⟩,⟨(R u120 Z2859 120),Z6348,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3806,(R Z7633 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4966 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z5492 u91 91),Z1763,Z1763⟩,⟨(R u121 Z2950 121),Z6404,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4104 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1089,Z1089⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z5689 u36 36) u117 117),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6652,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5198 u90 90),Z1296,Z1296⟩,⟨(R u111 (R u107 Z2428 107) 111),Z5974,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,⟨Z3439,Z6950,Z3439,Z3439⟩⟩,⟨⟨(R Z595 u108 108),(R Z4848 u36 36),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1603,(R (R Z5361 u36 36) u90 90),Z1603,Z1603⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6188,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3976 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z4985 u14 14) u78 78),Z887,Z887⟩,⟨Z1871,(R Z5524 u36 36),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6452,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z286,(R Z4166 u84 84),Z286,Z286⟩,⟨Z1125,(R (R Z5077 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5736,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3293 126),Z6742,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z440,(R (R (R Z4736 u14 14) u78 78) u91 91),Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),Z5227,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u40 Z2472 40),Z6028,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3506,(R Z7064 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1646,(R Z5390 u90 90),Z1646,Z1646⟩,⟨Z2741,Z6244,Z2741,Z2741⟩,⟨Z3713,Z7501,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4055 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R (R Z5005 u14 14) u78 78),Z942,Z942⟩,⟨(R Z1922 u117 117),Z5575,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6508,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5114 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5778,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3328,Z6812,Z3328,Z3328⟩⟩,⟨⟨Z514,(R Z4754 u84 84),Z514,Z514⟩,⟨Z1487,Z5272,Z1487,Z1487⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3563,(R Z7103 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4929 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5426 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,Z6304,Z2825,Z2825⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4074 u14 14) u36 36) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R (R Z5032 u14 14) u78 78) u117 117),Z1047,Z1047⟩,⟨(R (R Z1974 u104 104) u110 110),Z5642,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6566 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4421 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5153 u84 84) u117 117),Z1210,Z1210⟩,⟨Z2302,(R Z5871 u117 117),Z2302,Z2302⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨Z559,(R Z4797 u90 90),Z559,Z559⟩,⟨Z1564,(R (R Z5325 u90 90) u91 91),Z1564,Z1564⟩,⟨(R Z2634 u52 52),(R Z6130 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,(R Z7244 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1740,(R (R Z5452 u36 36) u91 91),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6356,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3823,(R (R Z7693 u28 28) u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z4971 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5498 u91 91),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u121 Z2954 121),(R Z6411 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4115 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5059 u84 84),Z1103,Z1103⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u56 56),(R Z5696 u36 36),(R (R u40 (R Z2056 u36 36) 40) u56 56),(R (R u40 (R Z2056 u36 36) 40) u56 56)⟩,⟨(R Z3233 u64 64),(R Z6698 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4654,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5204 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u111 (R u107 Z2433 107) 111),Z5984,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,⟨Z3446,(R Z6992 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4867,Z599,Z599⟩,⟨Z1614,(R Z5366 u90 90),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6196 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3661,(R Z7440 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4990 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R Z5531 u36 36),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4206 u36 36),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2140,(R Z5743 u117 117),Z2140,Z2140⟩,⟨(R u126 Z3303 126),Z6753,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4740 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1461,(R Z5248 u36 36),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z7078 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,(R Z5402 u90 90),Z1653,Z1653⟩,⟨(R u62 Z2777 62),(R Z6256 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3729,(R Z7512 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5010 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u40 Z1928 40),(R Z5582 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3071,(R Z6520 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4330 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u107 Z2232 107) 111),Z5821,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,⟨Z3341,Z6832,Z3341,Z3341⟩⟩,⟨⟨(R Z519 u43 43),(R Z4767 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1497,Z5301,Z1497,Z1497⟩,⟨(R Z2581 u52 52),Z6074,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3569,(R (R Z7133 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z768,(R (R (R Z4933 u14 14) u78 78) u117 117),Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5435 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2840,(R Z6311 u28 28),Z2840,Z2840⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4082 u14 14) u78 78),Z158,Z158⟩,⟨Z1054,(R (R Z5037 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5653 u36 36),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z3181 62),Z6578,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4474 u36 36),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u120 Z1223 120),(R Z5170 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2318 u47 47),Z5918,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z573,(R Z4807 u91 91),Z573,Z573⟩,⟨Z1574,(R Z5338 u90 90),Z1574,Z1574⟩,⟨(R u116 Z2642 116),Z6136,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3614,(R Z7289 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z809,(R (R (R Z4952 u14 14) u78 78) u91 91),Z809,Z809⟩,⟨Z1749,(R Z5458 u91 91),Z1749,Z1749⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6364 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3833,(R Z7735 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R (R Z4975 u14 14) u78 78) u117 117),Z873,Z873⟩,⟨(R u107 Z1799 107),(R (R Z5505 u91 91) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2958 121),Z6418,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R (R Z4120 u14 14) u78 78),Z247,Z247⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z5711,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u111 Z3247 111),Z6733,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5210 u36 36) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R u107 Z2438 107) 111),(R Z5992 u28 28),(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,⟨Z3471,Z7038,Z3471,Z3471⟩⟩,⟨⟨(R Z621 u14 14),Z4892,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1633,(R Z5372 u90 90),Z1633,Z1633⟩,⟨Z2720,Z6210,Z2720,Z2720⟩,⟨Z3689,(R Z7485 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z4995 u14 14) u36 36) u78 78),Z917,Z917⟩,⟨Z1897,Z5540,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R Z6478 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4270 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,Z5767,Z2154,Z2154⟩,⟨Z3318,(R Z6783 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4745 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5256 u36 36),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2522 57),Z6044,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3528,(R Z7085 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,(R Z5410 u90 90),Z1657,Z1657⟩,⟨(R u62 Z2790 62),Z6270,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3737,(R Z7518 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4064 u14 14) u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5015 u14 14) u78 78),Z973,Z973⟩,⟨(R u40 Z1937 40),(R Z5591 u36 36),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6538 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4350 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5137 u36 36) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z4784 u90 90) u91 91),Z546,Z546⟩,⟨(R u126 Z1535 126),(R Z5308 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2586 u52 52),(R Z6086 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3575,(R Z7198 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5441 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2850 u56 56),Z6324,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3789,(R (R Z7593 u28 28) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4092 u14 14) u78 78),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1074 u117 117),(R (R Z5042 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5666 u36 36),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z6600,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4494 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5181 u84 84),Z1235,Z1235⟩,⟨(R u111 Z2336 111),Z5956,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨Z578,Z4815,Z578,Z578⟩,⟨Z1583,(R Z5347 u90 90),Z1583,Z1583⟩,⟨(R u116 Z2646 116),(R Z6154 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R Z7322 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5463 u91 91),Z1753,Z1753⟩,⟨(R u57 Z2941 57),Z6374,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3854,(R (R Z7765 u28 28) u108 108),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35142 ok35142)
