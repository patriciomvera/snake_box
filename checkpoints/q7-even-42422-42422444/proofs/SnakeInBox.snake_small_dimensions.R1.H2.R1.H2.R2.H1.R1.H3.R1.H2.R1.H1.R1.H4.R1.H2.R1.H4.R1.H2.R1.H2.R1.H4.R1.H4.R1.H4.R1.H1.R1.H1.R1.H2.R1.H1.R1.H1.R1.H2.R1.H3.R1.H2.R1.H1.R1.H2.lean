import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s42016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 972870983906312224) (lf 57349)) (node (lf 26941055131661) (lf 123155772080156) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 900825484630753344) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407143297191) (lf 138000118136864) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 999903583229689918) (lf 81000834017453136398098442)) (node (lf 1080969475564880044) (lf 14227767336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 1008916274808094792) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1130534361105285182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 1117002668079775816) (lf 14295408773) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 918828889097732140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288981) (lf 14227947604) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 101164197216264) (lf 1007707) (lf 1007707))) (node (node (lf 1564831) (lf 7379517370382741323804) (lf 1564831) (lf 1564831)) (node (lf 117111747289221) (lf 12214550582) (lf 117111747289221) (lf 117111747289221)) (node (lf 123160269340878) (lf 138000521404464) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277089) (lf 882806691430170636) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3277151) (lf 999906875724562464) (lf 1597579)) (node (lf 15906250925) (lf 1035922479140667432) (lf 15906250925) (lf 15906250925)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549839560) (lf 1130500274633703462) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 647215) (lf 10470121500) (lf 1071975470918910040) (lf 647215)) (node (lf 1499191) (lf 131948912394280) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 8486457149184428113996) (lf 121510330785941) (lf 121510330785941)) (node (lf 974931) (lf 138004682096720) (lf 974931) (lf 974931))) (node (node (lf 153937533730824) (lf 136348770959450) (lf 153937533730824) (lf 153937533730824)) (node (lf 1441187619047702560) (lf 94565114265644) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762026697) (lf 14362165334) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018097) (lf 8191246156226359771144) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 10469457948) (lf 1368227) (lf 1368227)) (node (lf 118210990497987) (lf 1035933474257109050) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153045214564942040) (lf 1130512367248523272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522861) (lf 7231817312605183361044) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3457383) (lf 882796791798988838) (lf 1155205)) (node (lf 11879702695) (lf 131948912001064) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 123158187999296) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 138000118448170) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 11543085063) (lf 972885277557784644) (lf 3288473613)) (node (lf 12819292327) (lf 864785690750566444) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822162) (lf 1026932872340865100) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1126035161941164210) (lf 7010429355525432049672) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236565) (lf 1138794) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 11543593004) (lf 6644359235) (lf 6644359235)) (node (lf 104576584825608357357961242) (lf 868442) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 13690830906) (lf 44535120453641) (lf 44535120453641)) (node (lf 1035953273856082082) (lf 1130507969470382092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 855785094202769428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13422952585) (lf 3359091) (lf 972878686393663536) (lf 13422952585)) (node (lf 62126769446957) (lf 1008916274136809512) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 112163608428616) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 138001461477438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 8486367059599694495788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577716439) (lf 117661971955796) (lf 16577716439) (lf 16577716439)) (node (lf 16577650871) (lf 972852292208558088) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 1080949679992406044) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 8265060179407863906358) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304989) (lf 15301689444) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 909804095509102604) (lf 3227925) (lf 3227925))) (node (node (lf 1333091880732508168) (lf 954848890023739420) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13490495625) (lf 136347495645242) (lf 13490495625) (lf 13490495625)) (node (lf 65428391780391) (lf 1130525562193559572) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457353) (lf 84667764310042) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 107764488110112) (lf 286731)) (node (lf 11068316686594672508940) (lf 1035913683316555804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132727140427) (lf 9150485886046581620800) (lf 51132727140427) (lf 51132727140427)) (node (lf 15504023753) (lf 16845832224) (lf 15504023753) (lf 15504023753))) (node (node (lf 112710479093893) (lf 3539325) (lf 107764488208452) (lf 112710479093893)) (node (lf 1466419) (lf 7114276904) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1026930673317609544) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171696) (lf 1130525565414785092) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14429905055) (lf 112157300195335) (lf 14429905055) (lf 14429905055)) (node (lf 106115691372719) (lf 8265096202707324796972) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769417) (lf 1008923970718351446) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007677) (lf 7305766411889671651336) (lf 1007677) (lf 1007677))) (node (node (lf 4362346527) (lf 8412535038512355262492) (lf 4362346527) (lf 4362346527)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 138003608412254) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 972878683977744396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950750852) (lf 3440993) (lf 828755801064947750) (lf 873787397950750852)) (node (lf 1433647) (lf 900819985864507432) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8855401031261475225664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076801067) (lf 1130511269750145062) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 327687) (lf 7969876249829001691198) (lf 1433745)) (node (lf 11437512784544503578662) (lf 16643981352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 8265105227498765598796) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 1117015862219309152) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695665) (lf 8855446056262632734764) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117015867454570708) (lf 1026943867054456922) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17248952513) (lf 8781623031379431981064) (lf 17248952513) (lf 17248952513))) (node (node (lf 11476983971) (lf 864776896402423836) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 12885426234) (lf 127008023044291) (lf 127008023044291)) (node (lf 140752589652184) (lf 1130525561388253192) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408183) (lf 101165002129428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1613957) (lf 3457387) (lf 972868784883367974) (lf 1613957)) (node (lf 12819226795) (lf 954868679756480552) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 125357211287616) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 138001058758704) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 12214255627) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 1035922479140782124) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 126457528238156) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 7969660047360073564168) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 774704900767809564) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235326147) (lf 864791188308705334) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 125359358771296) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 6493947545257412608012) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 109961632350236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1080980466318344250) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603345245797105732) (lf 1130525561656688652) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3506497) (lf 7305766418486741418004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 3252619) (lf 855780691592855600) (lf 221195)) (node (lf 91880723694654925561987088) (lf 954875276826345512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901283135817486237712) (lf 8486457146985404858440) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503521126143666798638) (lf 138003206307928) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013756563) (lf 12886040640) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 105564659515436) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348821) (lf 14227816532) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 7305658325498614562824) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 7084324429206577840156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008927826794610844) (lf 1080990361923174502) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195163) (lf 7453232280287582666764) (lf 3195163) (lf 3195163))) (node (node (lf 58827831877675) (lf 8265105201110486532124) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1080987063388209210) (lf 50032947060803) (lf 50032947060803)) (node (lf 13208400238163494748198) (lf 1130496975293464602) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244363) (lf 828755800259641370) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 118759604551712) (lf 548899)) (node (lf 11068532865973856059404) (lf 10469851164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132727140365) (lf 918839884214009920) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712081637) (lf 138002265882656) (lf 16712081637) (lf 16712081637))) (node (node (lf 7526974222789667537028) (lf 918820095219302428) (lf 909835988728627270) (lf 7526974222789667537028)) (node (lf 1466515) (lf 123152416636968) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 1080973869248757832) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952559) (lf 1130522267014070342) (lf 17248952559) (lf 17248952559))) (node (node (lf 14362787998) (lf 13690830859) (lf 14362787998) (lf 14362787998)) (node (lf 105565935485086) (lf 9150539918246993887276) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709622509781) (lf 1117010363385856086) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020074998952721350716) (lf 8781505937789120135176) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4362346513) (lf 900805692213379100) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 74774642688008) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7969849200743446724620) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 891813892429758502) (lf 1409392645)) (node (lf 7449485359) (lf 1035927976698888232) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 1026926274868363328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609002) (lf 1130525563401519142) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695883) (lf 819749699509993516) (lf 909831583702794302) (lf 1695883)) (node (lf 12416639155) (lf 7822239236948668891180) (lf 12416639155) (lf 12416639155)) (node (lf 972894631594852500) (lf 1026932871938129996) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 15301640199) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750441922736) (lf 8855464070661142249516) (lf 140750441922736) (lf 140750441922736)) (node (lf 52233044189259) (lf 15033172058) (lf 52233044189259) (lf 52233044189259)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 864776897476165660) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575462789314) (lf 1008916274136809530) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778806339) (lf 1130484879725854732) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 81369229426708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3285391) (lf 972878685991010346) (lf 1122313)) (node (lf 16040583343) (lf 1035933474257109032) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 12885770304) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 1130512369932877872) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 9329000506) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399019) (lf 11543199788) (lf 34638710399019) (lf 34638710399019)) (node (lf 135804250415303) (lf 9150666036628746534988) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7010456377123196321800) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 900805692213231644) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 1080987063388291168) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298467) (lf 8486421093999130017820) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039078920) (lf 1026938369496236090) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941733) (lf 137998641659924) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 891794095449096212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1269899) (lf 3449251) (lf 7969876242132420296752) (lf 1269899)) (node (lf 106114751783085) (lf 112157300195368) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 891817187676307518) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704491029) (lf 954873081494143048) (lf 5704491029) (lf 5704491029)) (node (lf 4094009373) (lf 8855337969871575646252) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 123159530176596) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130745) (lf 828759097586614280) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228128799) (lf 774704903854850076) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034719) (lf 1117024657037197418) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375389) (lf 7305676342096147333132) (lf 3375389) (lf 3375389))) (node (node (lf 90068884532267570048622602) (lf 1008892084881145884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 126450951569466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577847527) (lf 1130511268944838682) (lf 16577847527) (lf 16577847527)) (node (lf 3440973) (lf 828759098794573850) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 972881979022753824) (lf 1335429)) (node (lf 11611234445) (lf 819749693805658152) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939107644646129676) (lf 8412670166292385923136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355549855972) (lf 138003205521440) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 253969) (lf 85769020735495) (lf 972888582535184458) (lf 253969)) (node (lf 12416606357) (lf 1080989262411497512) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400518164) (lf 136352864600136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837104) (lf 1130525565817438282) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5972860937) (lf 14362001419) (lf 5972860937) (lf 5972860937)) (node (lf 35738356260913) (lf 8412679162496524402732) (lf 35738356260913) (lf 35738356260913)) (node (lf 136904298930391) (lf 9150593984532266614870) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 7969876220142187741192) (lf 2105581) (lf 2105581))) (node (node (lf 2886000675) (lf 1026906483658801180) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 900825483422728250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517664) (lf 1130500272620437512) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 8191264172823892541452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 999900283486847014) (lf 10000343173)) (node (lf 4228243495) (lf 6040272936) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 8486511185782886891584) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 1130507971483648042) (lf 7315742821) (lf 7315742821))) (node (node (lf 927837191354318986) (lf 900814488306286603) (lf 8191327250706466537534) (lf 927837191354318986)) (node (lf 135802102669479) (lf 819749697295401004) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 8412724216084984234060) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 5682263782215928414216) (lf 2056371) (lf 2056371))) (node (node (lf 86871888846986) (lf 15436177510) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 8855473077860397006892) (lf 5033730115) (lf 5033730115)) (node (lf 52232909905947) (lf 1080990361923141722) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 1417349) (lf 7527172387765978988572) (lf 1417349) (lf 1417349)) (node (lf 44535120453701) (lf 112156226453562) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9664798852) (lf 3408241) (lf 8781505956480817807402) (lf 9664798852)) (node (lf 35737416622121) (lf 918844280247222312) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 918844281186779208) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1130525564072607792) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 900825483422728203) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 7896071249239915102252) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967038163) (lf 8265105231896812109908) (lf 14967038163) (lf 14967038163)) (node (lf 16712130775) (lf 855758700152094728) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 85767947091996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 42336097181763) (lf 7896107283534492270646) (lf 42336097181763) (lf 42336097181763)) (node (lf 6241820701) (lf 136354475212896) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 101164465258508) (lf 3244303) (lf 3244303))) (node (node (lf 126456052433063) (lf 7896161312436369653788) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270279) (lf 125351037190202) (lf 14564270279) (lf 14564270279)) (node (lf 61029808365639) (lf 138001058529300) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 101165404782618) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 882809992917844030) (lf 42334217805837)) (node (lf 132504104607917) (lf 1008922871206674472) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 1035937872303833160) (lf 5704933395) (lf 5704933395)) (node (lf 131957436039342) (lf 138001460625470) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14295408787) (lf 1008916277022687304) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 918828888023990316) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973401673) (lf 125358553464916) (lf 5973401673) (lf 5973401673)) (node (lf 16711884985) (lf 7969786148149640167432) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375858207) (lf 8855211860285916020764) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 8412679167994082541622) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913153249393488019486) (lf 137999045009434) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 7231916387398939181068) (lf 3522845) (lf 3522845))) (node (node (lf 94569476931722) (lf 10469720092) (lf 94569476931722) (lf 94569476931722)) (node (lf 113813212455107) (lf 868410) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781927) (lf 1130522264061280282) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7969849208440028119066) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 999892582073188384) (lf 155653)) (node (lf 59926672416811) (lf 1026906484061798428) (lf 59926672416811) (lf 59926672416811)) (node (lf 113263322349706) (lf 8265042170506912530496) (lf 113263322349706) (lf 113263322349706)) (node (lf 9076870067985174806694) (lf 96764875374624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 3441021) (lf 1071961177267748926) (lf 95118293082253)) (node (lf 1080961229026328720) (lf 1117010363385823272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 9150593976835685220424) (lf 14430134467) (lf 14430134467)) (node (lf 62129856946225) (lf 1130512371275055172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954848892909928580) (lf 13422362631) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935505438) (lf 8855355984270085161004) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426865737) (lf 9150666041026793046100) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 972878683709308936) (lf 1007675) (lf 1007675))) (node (node (lf 1826975) (lf 7527091322972686172188) (lf 1826975) (lf 1826975)) (node (lf 125908377182341) (lf 8412724203990356328502) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269340830) (lf 138001460928574) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326241) (lf 891813890684928012) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3318163) (lf 108857020432416) (lf 1335443)) (node (lf 130304007577741) (lf 94565113888808) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 963875879414054976) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030211084331) (lf 101166210834470) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81605370723245044590002182) (lf 3892641803) (lf 1071978769453793374) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 868392) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 954875278302806092) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 1130525566756962392) (lf 974899) (lf 974899))) (node (node (lf 1261056276323008520) (lf 737287) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1441187619047604256) (lf 11543461932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904298930377) (lf 9150666042126304673878) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 909801896888844296) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 7379562406379015110684) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 105560230330426) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709958095064) (lf 1130514566271811592) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178801) (lf 7305604288900155785236) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 12819243183) (lf 136347495383080) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 1130522265135022122) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 11543085067) (lf 8781560015069509140550) (lf 5435957261)) (node (lf 16577454263) (lf 900814488306401324) (lf 16577454263) (lf 16577454263)) (node (lf 12618104419557713788998) (lf 8855464088253328293964) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 991349) (lf 7231790284410349322248) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 16107044875) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9150666019036560490540) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357895706) (lf 16107044954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 8412616103305648078876) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 1008922871206674490) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1130512367516958732) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 891813891221798932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960827576452) (lf 3391859) (lf 1071957878195994672) (lf 109960827576452)) (node (lf 35737416572945) (lf 1026930672914726952) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 7896161336625625464904) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076833839) (lf 138001998348358) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269907) (lf 1035933476740448320) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 864785693569187884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577650887) (lf 1008922871206723668) (lf 16577650887) (lf 16577650887)) (node (lf 1117028512710705334) (lf 828753600028393480) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86321998758028) (lf 10469310492) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 8412634131997808754742) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 9150666049822886068324) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 76971182915596) (lf 3408153) (lf 3408153))) (node (node (lf 162730942472200) (lf 8855392004271011168284) (lf 162730942472200) (lf 162730942472200)) (node (lf 14564270217) (lf 737338) (lf 14564270217) (lf 14564270217)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 972862187813208090) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 108863999754272) (lf 548875)) (node (lf 11068532865974057410602) (lf 126454307012636) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535388921869) (lf 109964048269376) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081639) (lf 138001460477984) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552835717) (lf 3383707) (lf 972885284000301124) (lf 112711552835717)) (node (lf 3959873587) (lf 131948912263208) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 8855464086054305038408) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657386792661942320) (lf 1130534361507938372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12215107730) (lf 112157300195339) (lf 12215107730) (lf 12215107730)) (node (lf 106115691372703) (lf 8412670155297269645356) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288969) (lf 1026938369496268886) (lf 6510288969) (lf 6510288969)) (node (lf 893021) (lf 855758701360300040) (lf 893021) (lf 893021))) (node (node (lf 4362346525) (lf 8855256896282189807644) (lf 4362346525) (lf 4362346525)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051153) (lf 1130480481410842632) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309863) (lf 999900281742016524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3473761) (lf 828759099599880230) (lf 1089541)) (node (lf 3288719403) (lf 954863182198259752) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 9150548936441364922432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076604459) (lf 1130512369261789222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 327691) (lf 8781532989073698357310) (lf 1695889)) (node (lf 1396180759832092722) (lf 819749694074175532) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 121510330671253) (lf 9150548943038434689100) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 5682227753418909384712) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 15033171979) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 9150593961442522431532) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117012018962530504) (lf 1035951066443415642) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 918844280247222330) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 1130534357481406472) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 855765297221861396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3506539) (lf 828759099868315690) (lf 73735)) (node (lf 16040452267) (lf 105559156588584) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 126456722931776) (lf 13893198023) (lf 13893198023)) (node (lf 16175177957) (lf 855780694075883568) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 12214951990) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 94565114003500) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881991) (lf 1080976068272013388) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 693629111553441800) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 819740897712603164) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1116992771199549494) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 8855473106447699329120) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 7822338307344378200092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 14227767354) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603345246266892356) (lf 1130534357749841932) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3522881) (lf 855765298430066708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3375481) (lf 7969849220534656024624) (lf 352267)) (node (lf 91882494582086001678942224) (lf 112156226453544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298487312) (lf 954873079279550536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143398363182) (lf 138003608961118) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 918844280247222283) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 48934106603593) (lf 8412724220483030745172) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 747672310303211528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120956816359564) (lf 7379472334386467536924) (lf 120956816359564) (lf 120956816359564)) (node (lf 112713432342723) (lf 8412670160794827784246) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 15435907174) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7969741114352389636108) (lf 3277083) (lf 3277083))) (node (node (lf 58827831894059) (lf 8412679153700431380508) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 15033172026) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911075) (lf 1130500273828397082) (lf 16040911075) (lf 16040911075)) (node (lf 3342667) (lf 7010528444612839030810) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 122058139484192) (lf 77978150488493595035746308)) (node (lf 11068532865974057410572) (lf 9150666010240467468316) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132458639373) (lf 8855355995265201438784) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112393) (lf 7852392480) (lf 16175112393) (lf 16175112393))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 108863999836230) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 1117015860944044072) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 13422641224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 1130525565549002822) (lf 16175194289) (lf 16175194289))) (node (node (lf 117659959279762) (lf 13691347020) (lf 117659959279762) (lf 117659959279762)) (node (lf 864796144030826654) (lf 116559775957036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 119311441764553) (lf 14362034262) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105595) (lf 7305793433487435923464) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 918820090991296540) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 12214681654) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332689952801) (lf 137997836353544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 7453376395475658784780) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 909828290939273254) (lf 4630618117)) (node (lf 3154468903) (lf 12214255656) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097415308) (lf 1116998268757950528) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288167125515646877738) (lf 1130534359494672422) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 864785690750451719) (lf 7969903271426765963326) (lf 1433759)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 112157300310092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750441873584) (lf 9150611975841031946284) (lf 140750441873584) (lf 140750441873584)) (node (lf 52233044189211) (lf 125351439925338) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))) (node (node (lf 1417379) (lf 8855301932278463594524) (lf 1417379) (lf 1417379)) (node (lf 1035945575865450695) (lf 1035937872303685690) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 972858889278324756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2751602697) (lf 3309935) (lf 999900283755282474) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 1080969471201902632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 9150666030031676768320) (lf 16040714439) (lf 16040714439)) (node (lf 15906676909) (lf 1130514568956166192) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 136348770959418) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 7379562415175108132908) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384967) (lf 131955086458956) (lf 14564384967) (lf 14564384967)) (node (lf 7986798647) (lf 7305604282303086018568) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521677) (lf 918820090991149084) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 7896071254737473241142) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 15033253984) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 100067236438178) (lf 918820093004709916) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502125765) (lf 1117010363385823290) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876165) (lf 1130494775867523092) (lf 1876165) (lf 1876165)) (node (lf 3227973) (lf 7969885233938512265236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1400971) (lf 3473785) (lf 891809488611885104) (lf 1400971)) (node (lf 132503030849709) (lf 1117004865827602472) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 963880278534307912) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235982) (lf 1130512370872401982) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5704425477) (lf 963880277192015879) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 8486529211176512684116) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018073) (lf 7010555456314998652936) (lf 17249018073) (lf 17249018073))) (node (node (lf 6375612447) (lf 8264916049926136627228) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 116560447045686) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690001951) (lf 16107044970) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 90068884532267569981440010) (lf 1026906483659063324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1080990361923141690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1130512368456482842) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 909828290133966874) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 999903577189629984) (lf 1597573)) (node (lf 15906218155) (lf 94561892663336) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114897932) (lf 954868681233039424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131956832239816) (lf 138003608223776) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 253959) (lf 1116978478823964700) (lf 999910180299456586) (lf 253959)) (node (lf 1466517) (lf 15301640232) (lf 1466517) (lf 1466517)) (node (lf 119311307530437) (lf 7896161338824648720460) (lf 119311307530437) (lf 119311307530437)) (node (lf 958563) (lf 1130534361910591562) (lf 958563) (lf 958563))) (node (node (lf 5972959241) (lf 14362435670) (lf 5972959241) (lf 5972959241)) (node (lf 35738356260897) (lf 8855401020266358947884) (lf 35738356260897) (lf 35738356260897)) (node (lf 136903762043081) (lf 123159664394326) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105565) (lf 8191237149027105013768) (lf 2105565) (lf 2105565))) (node (node (lf 6644097059) (lf 85769020981276) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 105559156588602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738332016672) (lf 138001058430984) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326251) (lf 8781559983183671934988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122437) (lf 3506533) (lf 1071957877524906022) (lf 1122437)) (node (lf 7449468967) (lf 125351036928040) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1008911876761583680) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 1130511270018580522) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 900814492802809900) (lf 8781623061066245931070) (lf 1187857)) (node (lf 16577405111) (lf 8855256905078282829868) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470535) (lf 1008918473831350348) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 666607513789169672) (lf 1859795) (lf 1859795))) (node (node (lf 85772310036618) (lf 131950724382826) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644342851) (lf 126455380754476) (lf 6644342851) (lf 6644342851)) (node (lf 52232909840411) (lf 15435874394) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 1876141) (lf 7822320292945868685340) (lf 1876141) (lf 1876141)) (node (lf 48933166964805) (lf 1026932871938015290) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 792710508083281932) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 765693305882492948) (lf 3277119) (lf 3277119)))) (node (node (node (lf 109960827576452) (lf 3441009) (lf 855785096081817648) (lf 109960827576452)) (node (lf 62125695688745) (lf 954873077803057192) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434569) (lf 8486421118188385828936) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929895) (lf 1071953476190060592) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220755) (lf 900825487919087680) (lf 1220755) (lf 1220755)) (node (lf 34638576050203) (lf 864785692495446060) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430134471) (lf 8412679184486756958292) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 882780298318970888) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 1008892084880736284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 900819987072614454) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 126459138850916) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 855760899175350284) (lf 3260687) (lf 3260687))) (node (node (lf 26940786663433) (lf 954848888949997596) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 126450683035706) (lf 13490512009) (lf 13490512009)) (node (lf 61029808365607) (lf 1130507970007253012) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 855768595756744730) (lf 3260743) (lf 3260743)))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 891817192172601406) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 1026937269984591912) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 109958277054536) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317645164718) (lf 972881980969123902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537312389) (lf 1026930672914726923) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211759) (lf 8265060173910305767468) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901719) (lf 8855473099850629562452) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 855785093397463048) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1302683) (lf 9150359765465805717532) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 8855401025763917086774) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913148743045081579550) (lf 16845283360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7305703363693911605260) (lf 3178785) (lf 3178785))) (node (node (lf 95668988559498) (lf 8412724189696705167388) (lf 95668988559498) (lf 95668988559498)) (node (lf 927853687049044106) (lf 16107044922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15503777959) (lf 1130525562596212762) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 891797393983979546) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 101166881308704) (lf 286725)) (node (lf 33538124898317) (lf 9150611967044938924060) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 900825485704495168) (lf 1679437) (lf 1679437)) (node (lf 16175128805) (lf 96765278027808) (lf 16175128805) (lf 16175128805))) (node (node (lf 112710479126669) (lf 3473789) (lf 891820490707484740) (lf 112710479126669)) (node (lf 1080969475564880016) (lf 14362001448) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 138001863278660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224787) (lf 13422362635) (lf 12282224787) (lf 12282224787)) (node (lf 11732417495893667069982) (lf 9150503889449974857772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 5973385289) (lf 131955623329876) (lf 5973385289) (lf 5973385289)) (node (lf 1007725) (lf 999900281473581064) (lf 1007725) (lf 1007725))) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 8486511180285328752694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123160269275294) (lf 138001997799494) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3375457) (lf 111056043720736) (lf 1597587)) (node (lf 15906218125) (lf 1116987273641295912) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 8265105220901695832128) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564976683) (lf 138001058676774) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187979) (lf 112155286634503) (lf 7305793463174249873470) (lf 1187979)) (node (lf 65425170161703) (lf 1117024657037197352) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510599237829) (lf 9150539935839179931724) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007715) (lf 1130534362850115672) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 737291) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 8412724198492798189612) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9150593986187843240136) (lf 131955757547606) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17249018049) (lf 972852292208951304) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 7527136358968959959068) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 1080969471201902650) (lf 127007486189767) (lf 127007486189767)) (node (lf 140752589668572) (lf 137997836746760) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309873) (lf 693635711844433940) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3391851) (lf 891803991053746214) (lf 1220741)) (node (lf 16040468655) (lf 475176) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 1130525563669954602) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 11543863340) (lf 972886377069412422) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 94564040261676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110882003) (lf 9150611993433217990732) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 7305577260705321746440) (lf 958565) (lf 958565))) (node (node (lf 33537319477275) (lf 16643981323) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 131952938975276) (lf 13624713411) (lf 13624713411)) (node (lf 104576584816600607743361050) (lf 16643981402) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 56628540153895) (lf 900805694495195164) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 1026937269984591930) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426180) (lf 1130514566540247052) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440961) (lf 972878684514615316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3424627) (lf 7231979457584931782704) (lf 1138699)) (node (lf 62126769446953) (lf 1117002666804314152) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487368) (lf 954873078205808712) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13503521126143666995246) (lf 138002266783818) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1466515) (lf 12885426183) (lf 1466515) (lf 1466515)) (node (lf 94905178115550791936065562) (lf 8855301941074556616748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 116555346821204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408724) (lf 6715389547731715719196) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926090784102505085681668) (lf 9150503894947532996662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 131956697071716) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 972854491231813644) (lf 3490073) (lf 3490073))) (node (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1026943867054456890) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 65427854647335) (lf 137999044313114) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 999883785980084250) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 111063023042592) (lf 286739)) (node (lf 11068532859376786292748) (lf 1080949679992946716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175128777) (lf 138001863180320) (lf 16175128777) (lf 16175128777))) (node (node (lf 112711552966797) (lf 864776894657298439) (lf 999906881764573252) (lf 112711552966797)) (node (lf 1499315) (lf 737320) (lf 1499315) (lf 1499315)) (node (lf 46734814781461) (lf 125357748158536) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792527724592) (lf 1130514570432561222) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14362591378) (lf 1117004865827602439) (lf 14362591378) (lf 14362591378)) (node (lf 105565935550638) (lf 954857686116761644) (lf 105565935550638) (lf 105565935550638)) (node (lf 8120967257) (lf 117654858448982) (lf 8120967257) (lf 8120967257)) (node (lf 892989) (lf 7969849198544423469064) (lf 892989) (lf 892989))) (node (node (lf 6509830173) (lf 100066027552796) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 1026920777712959542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690051105) (lf 1130484879457419272) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326247) (lf 7453340366678639755276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3490145) (lf 855785095410728998) (lf 872488965)) (node (lf 3288719399) (lf 1008906378532012072) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 117660629778496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 58830516477995) (lf 1130514568285077542) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 1138728) (lf 891817185193279550) (lf 1302667)) (node (lf 1396180759362289702) (lf 7084369473998944649260) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 990910679573217476) (lf 117661435084876) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 111830139851395718072385586) (lf 630578716770140168) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 125353654567012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 123156845821996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117015867454570696) (lf 123152416637018) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1157561459784024256) (lf 666609712812425228) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15235080355) (lf 8412580074508629049372) (lf 15235080355) (lf 15235080355)) (node (lf 963883583378350274) (lf 963880277192015930) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6913040483) (lf 666609718516678668) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 882786895388737556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3162479) (lf 882806693443436586) (lf 319495)) (node (lf 12819226791) (lf 1008911876090232872) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1080969471202246720) (lf 14966972619) (lf 14966972619)) (node (lf 16175177933) (lf 1130507971886301232) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 109960491499578) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 1080958476085575724) (lf 16711688377) (lf 16711688377)) (node (lf 135804653084887) (lf 1117004865827848268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 6125012661583527231496) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 85765799608348) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 12214288438) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 9150621011627589025888) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553286) (lf 918820091930968092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460469257547055112) (lf 117653784674362) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1876195) (lf 693635714730115092) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 7969849205141493235732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3408249) (lf 8781505959779352690736) (lf 614411)) (node (lf 91882494649641645491191824) (lf 1008918473160097832) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 9150539933640156676168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503516619794991923246) (lf 138004682702958) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 918844284475113544) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 8412616112101741101100) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882133) (lf 1008922871877861460) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 7969741112153366380552) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8486457137089800208438) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034775) (lf 131956831289446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 90067113590792198824411146) (lf 9150548916650155622428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 125351439925306) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504007367) (lf 138001058578458) (lf 15504007367) (lf 15504007367)) (node (lf 3375437) (lf 765696604417376282) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 130854232637472) (lf 1138821)) (node (lf 11879686315) (lf 131951865233436) (lf 11879686315) (lf 11879686315)) (node (lf 100344827939109294114947140) (lf 9150503900445091135552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16711983305) (lf 16844980256) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046286980976582794) (lf 963856091493089308) (lf 972886383511928902) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 15033172008) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 9150666034429723279432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177905) (lf 1130534361642156102) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214764553) (lf 14227767307) (lf 2214764553) (lf 2214764553)) (node (lf 105015575691422) (lf 963864884297777196) (lf 105015575691422) (lf 105015575691422)) (node (lf 136903762043093) (lf 8412724221582542372950) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 7453367386077380771848) (lf 2056429) (lf 2056429))) (node (node (lf 87046201075363972919820304) (lf 85767947239452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 131953610063926) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 1130494775062216712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 909804095912099852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 101166210482214) (lf 4630683653)) (node (lf 4228243499) (lf 105557411708968) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 12885639232) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1130500274902138922) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 864785690750451723) (lf 972881979022901310) (lf 1695903)) (node (lf 12819308727) (lf 8412535047308448284716) (lf 12819308727) (lf 12819308727)) (node (lf 990910679573102740) (lf 1117004865827717196) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056419) (lf 7453115184498247565320) (lf 2056419) (lf 2056419))) (node (node (lf 87421711769747) (lf 15301959780) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 125355869110316) (lf 1597507) (lf 1597507)) (node (lf 51133398212635) (lf 15301640282) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 15369347235) (lf 9150449837458353291292) (lf 15369347235) (lf 15369347235)) (node (lf 1035945575865442498) (lf 1117002666804314170) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181459491) (lf 137998104789004) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 828753600833699860) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899282953) (lf 3342703) (lf 1071957877793341482) (lf 4899282953)) (node (lf 1450033) (lf 1116998268757737512) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 131954281152576) (lf 16040845519) (lf 16040845519)) (node (lf 15906480301) (lf 138000521101360) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 475147) (lf 11879456905) (lf 11879456905)) (node (lf 33539064422427) (lf 7527136367765052981292) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577667287) (lf 136353133035596) (lf 16577667287) (lf 16577667287)) (node (lf 7986667575) (lf 693629114774667272) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 954848888546983964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8338874188302428700867) (lf 8265006136212335362102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 9150666047623862812768) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 693631313797922828) (lf 3162383) (lf 3162383))) (node (node (lf 126455515504802) (lf 9150503880653881835548) (lf 126455515504802) (lf 126455515504802)) (node (lf 13490512069) (lf 14362001466) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 1130496974890811412) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 909808493958610964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1663115) (lf 3506553) (lf 972874282441506864) (lf 1663115)) (node (lf 132504104607919) (lf 13690830888) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 9150548940839411433544) (lf 6107603027) (lf 6107603027)) (node (lf 131957436235950) (lf 1130514569895690302) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10182981046450943836164) (lf 109960491647048) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 109962706092076) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288983) (lf 1026937270387376212) (lf 6510288983) (lf 6510288983)) (node (lf 17249018041) (lf 7231916385199915925512) (lf 17249018041) (lf 17249018041))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 963870381855916086) (lf 117111747322053) (lf 117111747322053)) (node (lf 105784551419033653416149022) (lf 16643981418) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 765688907835981836) (lf 3440925) (lf 3440925))) (node (node (lf 783720904639398026) (lf 85769021243420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385855918090) (lf 15435874362) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911015) (lf 1130514567479771162) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 972878684917268506) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 891820483057057824) (lf 1204363)) (node (lf 130303739125901) (lf 864785690750451752) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 8855392024062220468288) (lf 121509793849541) (lf 121509793849541)) (node (lf 136354878750920) (lf 138004682096672) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 385055) (lf 10469212167) (lf 118759604551760) (lf 385055)) (node (lf 1515669) (lf 126450951569448) (lf 1515669) (lf 1515669)) (node (lf 119311307530389) (lf 954875277229064268) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007735) (lf 138003205521488) (lf 1007735) (lf 1007735))) (node (node (lf 153937533730836) (lf 126450683035659) (lf 153937533730836) (lf 153937533730836)) (node (lf 35738356162593) (lf 9150548925446248644652) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622493385) (lf 125358687682646) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941725) (lf 891787498379329544) (lf 1941725) (lf 1941725))) (node (node (lf 3422904355) (lf 1080949679992553500) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 1008911876090232890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944727638820388896) (lf 1130507969201946632) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 828747003763834900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 7449600047) (lf 126450682773544) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8855446067257749012544) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 1130512369530224682) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 94565113888779) (lf 891820483728162884) (lf 1140957193)) (node (lf 12819292339) (lf 9150404810258172526636) (lf 12819292339) (lf 12819292339)) (node (lf 65427317907527) (lf 9150593979034708475980) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 6272559592575707807752) (lf 1859763) (lf 1859763))) (node (node (lf 86871821664394) (lf 136348770959466) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033746499) (lf 1080958476085968940) (lf 5033746499) (lf 5033746499)) (node (lf 50033349713947) (lf 131948912394330) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 1876101) (lf 7896107269240841109532) (lf 1876101) (lf 1876101)) (node (lf 40136939708425) (lf 112157300195386) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 1130500272888872972) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 828759098391920660) (lf 3309887) (lf 3309887)))) (node (node (node (lf 109960827576452) (lf 3457393) (lf 882806693846089776) (lf 109960827576452)) (node (lf 35737416605737) (lf 963880277192015912) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 918844282260521032) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 1026926274868150279) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 8265006130714777223212) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068487) (lf 963886875604074580) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 891787497707929608) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 1026906483658653724) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1080989262411546724) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 882782497342226444) (lf 3293455) (lf 3293455))) (node (node (lf 162730942472230) (lf 8265096193911231774748) (lf 162730942472230) (lf 162730942472230)) (node (lf 14564270277) (lf 7114276922) (lf 14564270277) (lf 14564270277)) (node (lf 56631493189671) (lf 1130514567077117972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 882790193923620890) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 104465953325118) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 116555346772008) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 1117002666804461640) (lf 14430150867) (lf 14430150867)) (node (lf 131407076245678) (lf 1130522266477199422) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670533) (lf 1026930675532202056) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211743) (lf 8412634126500250615852) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287332425) (lf 126458065109076) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 882806691161735176) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 94568469331996) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 117659958689846) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025162959) (lf 137999850315814) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 7453277316283856453644) (lf 3211553) (lf 3211553))) (node (node (lf 1417261) (lf 1008892085552283676) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 16643981370) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143526599) (lf 1130534358689366042) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260753) (lf 101166210138144) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 104465953177632) (lf 548869)) (node (lf 33538393350157) (lf 125354795368476) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 8855337980866691924032) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711999717) (lf 138000520839200) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552868493) (lf 3506557) (lf 909834889216999492) (lf 112711552868493)) (node (lf 1080969475564863632) (lf 123151745499176) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 963886882651390098) (lf 8486529204579442917448) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1657386792662171728) (lf 1130522266879852612) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14429905043) (lf 13422911560) (lf 14429905043) (lf 14429905043)) (node (lf 11732412989545260630046) (lf 112161729380396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901717) (lf 136353669906516) (lf 8120901717) (lf 8120901717)) (node (lf 1007709) (lf 7231979435594699227144) (lf 1007709) (lf 1007709))) (node (node (lf 35736342749213) (lf 8264961085922410414108) (lf 35736342749213) (lf 35736342749213)) (node (lf 7822338331541218279556) (lf 8855446061760190873654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122609909481630) (lf 138002266234954) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211559) (lf 101164465651724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3408225) (lf 999917870841004064) (lf 1597603)) (node (lf 1062946280693907596) (lf 11543085096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 8412679173491640680512) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076801099) (lf 1130507971215212582) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302673) (lf 126450682626059) (lf 882809985938522174) (lf 1302673)) (node (lf 1396149973036711974) (lf 16107044904) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 121510599237781) (lf 116561923440716) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007699) (lf 1130534363252768862) (lf 1007699) (lf 1007699))) (node (node (lf 50029725442067) (lf 1138778) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 1008900881645305900) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008925627905638600) (lf 136353804124246) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17248952545) (lf 999873890375827464) (lf 17248952545) (lf 17248952545))) (node (node (lf 1859747) (lf 7896071240443822080028) (lf 1859747) (lf 1859747)) (node (lf 127008023060679) (lf 1116998268757737530) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589668568) (lf 1130522262853320712) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 7969687075554907602964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 11745452199) (lf 900825483422728232) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 1130534359763107882) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 100064886734902) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 1026915279751823404) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 125358016593996) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 666607517010395144) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 16644137080) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 8486529217773582450784) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 88858040197222780681601030) (lf 9150485866255372320796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 116555346772026) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603345246266892386) (lf 137998105182220) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3473729) (lf 7231979442191768993812) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106507) (lf 3473779) (lf 7305766433879904206896) (lf 106507)) (node (lf 62126769446929) (lf 13422362664) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553310987325458780586000) (lf 8265096218100487585864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110620845065368920025317422) (lf 16845832272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1728659) (lf 12885426187) (lf 1728659) (lf 1728659)) (node (lf 4362575931) (lf 9150449846254446313516) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 1117009263874228308) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 7231871349203642138632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120956816408716) (lf 774704901707366428) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 112162400469046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 136354743648356) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 828753600296828940) (lf 3522841) (lf 3522841))) (node (node (lf 32438747504683) (lf 116558702215196) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 123152416636986) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 1130494776270176282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 12348686368) (lf 548883)) (node (lf 90673421238059478307651596) (lf 1116978477548781596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8412634137495366893632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999689) (lf 138001997414432) (lf 16711999689) (lf 16711999689))) (node (node (lf 6346382602072256233604) (lf 900805696709787676) (lf 1071964475802632260) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1026943867054456872) (lf 1466531) (lf 1466531)) (node (lf 51133264076869) (lf 126457259802696) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194349) (lf 138001997496390) (lf 16175194349) (lf 16175194349))) (node (node (lf 14362787986) (lf 1117004867103031372) (lf 14362787986) (lf 14362787986)) (node (lf 105565935550622) (lf 8855392013067104190508) (lf 105565935550622) (lf 105565935550622)) (node (lf 8120901705) (lf 1080981565830021206) (lf 8120901705) (lf 8120901705)) (node (lf 761917) (lf 8191210127429340741640) (lf 761917) (lf 761917))) (node (node (lf 53330676293661) (lf 864776894657544220) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167501956) (lf 125356540198966) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018385) (lf 1130488177992351752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408169) (lf 855760900383555596) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 882806693175001126) (lf 4630585349)) (node (lf 4228259887) (lf 1026920777309929512) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464460) (lf 1008911876090445888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 109412288176133265261609034) (lf 137999850012710) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433739) (lf 819749693805658123) (lf 7969885257028256448574) (lf 1433739)) (node (lf 1396180759832092710) (lf 7379517379178834346028) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 990910679573217428) (lf 1008918473160212556) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056439) (lf 6493884492663606050824) (lf 2056439) (lf 2056439))) (node (node (lf 85232590831888008332066826) (lf 1080989264223535204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441922744) (lf 1026915280154820652) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117015867454554312) (lf 1080987063388209242) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278210) (lf 109957203165242) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7181475939) (lf 666609718919331852) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 891794094777696276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3244399) (lf 891813892698193962) (lf 581639)) (node (lf 16040452263) (lf 1026926274868150312) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 1130511270421233712) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 123151745236999) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1116987273641410604) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054551) (lf 13691076684) (lf 14967054551) (lf 14967054551)) (node (lf 8121147447) (lf 828747002958528520) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521685) (lf 864776894657396764) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235342531) (lf 7379562420672666271798) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 126458870415456) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095304) (lf 1008923970718318650) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15369789637) (lf 1130488178797658132) (lf 15369789637) (lf 15369789637)) (node (lf 3178821) (lf 8191210134026410508308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3424633) (lf 882802289357127728) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 1026932871938015272) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461164236816) (lf 116561655005256) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192058063) (lf 1130511271360757822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704425491) (lf 954873077803057163) (lf 5704425491) (lf 5704425491)) (node (lf 4362575901) (lf 900814490588217388) (lf 4362575901) (lf 4362575901)) (node (lf 5973401685) (lf 9150593983432754987092) (lf 5973401685) (lf 5973401685)) (node (lf 16712130777) (lf 6494019600652427411464) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846491) (lf 7895981168451274506268) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 8855392018564662329398) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034767) (lf 136354877866086) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326235) (lf 7231889365801174908940) (lf 3326235) (lf 3326235))) (node (node (lf 90068884478223274941366282) (lf 117658213859356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 15301640250) (lf 58829979607107) (lf 58829979607107)) (node (lf 15504007335) (lf 1130507970409906202) (lf 15504007335) (lf 15504007335)) (node (lf 3391821) (lf 8191120065332397817882) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 104458973855776) (lf 1204357)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 112163071557696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081609) (lf 118755510911008) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046286980775231620) (lf 1026906486276390940) (lf 111063023091786) (lf 7527046286980775231620)) (node (lf 1515699) (lf 125351439925288) (lf 1515699) (lf 1515699)) (node (lf 102762974726246480931749908) (lf 131954818023496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248952497) (lf 138002265931850) (lf 17248952497) (lf 17248952497))) (node (node (lf 5972959253) (lf 14228217940) (lf 5972959253) (lf 5972959253)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 1008923971389489238) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056413) (lf 882780299124572168) (lf 2056413) (lf 2056413))) (node (node (lf 1335331) (lf 1008892084880883740) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 136351656640566) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738600517712) (lf 1130496974085505032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7969903243938975268876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 972878685722574886) (lf 9463472261)) (node (lf 7449468971) (lf 109955995090984) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 7584194667) (lf 138001058709546) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695919) (lf 864785695783780396) (lf 999903577189777470) (lf 1695919)) (node (lf 12416639143) (lf 8486322023603420708908) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 13690945612) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 630578719991365640) (lf 2056403) (lf 2056403))) (node (node (lf 711654513434574986) (lf 15435874315) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 1035922479409578028) (lf 4765294659) (lf 4765294659)) (node (lf 52232909905995) (lf 126450951569498) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 1876131) (lf 105563585773596) (lf 1876131) (lf 1876131)) (node (lf 1646665) (lf 13422362682) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 7010510426915794632724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 7969849217236121141290) (lf 79791760605864921497911300)) (node (lf 35737416622125) (lf 12885426216) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770998051014) (lf 136352327729216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080994217999302828) (lf 972874284790382640) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 1138746) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 7822284272944942678060) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631495) (lf 963886874530332756) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 101164196823048) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 963856087935942684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 131956428636256) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7969687071156861091852) (lf 3211535) (lf 3211535))) (node (node (lf 126456052375714) (lf 112160655638556) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514274869385) (lf 123151745499194) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 765696601867157530) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 3539321) (lf 8191327243009885143088) (lf 1155085)) (node (lf 106114751766673) (lf 963886874261880872) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 117661166649416) (lf 5704933443) (lf 5704933443)) (node (lf 1080995317645164718) (lf 104461457031230) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537312403) (lf 1008916274136809479) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244527) (lf 7896125292435443646508) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882121) (lf 9150611997831264501844) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 792708306576998408) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375596059) (lf 774704904928591900) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913153249393756454942) (lf 136355548954736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 7010555458514021908492) (lf 3490077) (lf 3490077))) (node (node (lf 95669055742090) (lf 1116978477548650524) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291233317385788735498) (lf 136347495776314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 137999044706330) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 7453340374375221149722) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3162463) (lf 107757508788256) (lf 1335435)) (node (lf 11879686285) (lf 1026915279751708712) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871749) (lf 9150539929242110165056) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355549855944) (lf 1130496976098770982) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 647199) (lf 10469212171) (lf 999917876880851032) (lf 647199)) (node (lf 12349489300) (lf 15435874344) (lf 12349489300) (lf 12349489300)) (node (lf 121510330785989) (lf 8412670172889455689804) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 138003608223824) (lf 974947) (lf 974947))) (node (node (lf 153937533632520) (lf 131950724382810) (lf 153937533632520) (lf 153937533632520)) (node (lf 1441187619047702576) (lf 117659287601196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904298930389) (lf 126458199326806) (lf 136904298930389) (lf 136904298930389)) (node (lf 140754267504860) (lf 7969885227341442498568) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6644129827) (lf 1116978477548388380) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 1026926274868150330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212121) (lf 1130511267736879112) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 7010456383720266088468) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 11879702699) (lf 7114014760) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 1130514568553513002) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 7969885260326791331908) (lf 2214731789)) (node (lf 12282388647) (lf 100067101294636) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038939215151174) (lf 123158993305676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 868363) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1116987273641803820) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357961290) (lf 136347495776346) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 666609716033650700) (lf 3482023) (lf 3482023))) (node (node (lf 125355869618308) (lf 900805693421453340) (lf 125355869618308) (lf 125355869618308)) (node (lf 48933703852103) (lf 1117004865827602490) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 138001058463756) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7010555462912068419604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13422895236) (lf 3482023) (lf 891813893100847152) (lf 13422895236)) (node (lf 62125695672361) (lf 109957203165224) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 9150503904843137646664) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 104465953628222) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 1026926274868150283) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 8412580083304722071596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038151) (lf 9150548947436481200212) (lf 14967038151) (lf 14967038151)) (node (lf 16577781943) (lf 74772159660040) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 85769020833820) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336097181701) (lf 109963377180726) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305037) (lf 1117018059967381604) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 891789696731185164) (lf 3326223) (lf 3326223))) (node (node (lf 162730472685576) (lf 8486457122796149047324) (lf 162730472685576) (lf 162730472685576)) (node (lf 119310502109321) (lf 131948912263226) (lf 119310502109321) (lf 119310502109321)) (node (lf 65428391780423) (lf 137998642053140) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 891797393312579610) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 972881985465417790) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 1117009263874179112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 13422510152) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 1130525565012131902) (lf 1974385) (lf 1974385))) (node (node (lf 14295474325) (lf 109960491778120) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 8486421102795223040044) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769429) (lf 1080980466318524500) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 891813890416492552) (lf 1007723) (lf 1007723))) (node (node (lf 14966579355) (lf 819740897981153308) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 1026920777310224438) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162911) (lf 138000118751274) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 855785093665898508) (lf 3244321) (lf 3244321))) (node (node (lf 33538393350187) (lf 9150593952646429409308) (lf 33538393350187) (lf 33538393350187)) (node (lf 113263389532298) (lf 7896107289032050409536) (lf 113263389532298) (lf 113263389532298)) (node (lf 135805726941383) (lf 137999849668640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293521) (lf 972868784883023904) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p42016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38b42f18e8ca46321ec3a6519fa33e09aa917c2a1234948b66f38df50bc644e46f9522b819e38ba877c6ad0e2243bc43052299d1e487474f52279b8648746e452258b8e46de35691b71065488e32d8d40a443010404747878f0e487e43d8796a3cb47943c4521d88a247ca90dc16f0286028c03e92198eaa21e43a552178086024a90ac06f006e023a909c05b24231c5c01b803902d1483e22184471d19477e3ef873b81461cec3af47398f0a1e2c39887390e8a1f748ef47378e6e34e63ac80a297e7476c11891dd1bd238f47208d97088e1a1469c8bf30256483605187550eb21cc439b87450fb2477e8ef8056a417028c1cd8759241321a43ec5207843207da902c04d009e38aa901c06b0462480c21e86851ad234e45f981e904d61e8c39887550f0a028c8ff812b1bcd480e7178e8f23fe111c3c587390fba0e6c1ce833d096e3a5c900c44d0b0d47fe0cc81c8a3fb39448fdc5e323f30cf41cf51f78bc60e6a8fad17d0492008c0fd51f389be161a8f8c443088e47be72991391ca147b6315833d0a760fda8f5d1391d2547a66f991391be947868f080a2a3c7478c21e8da4a3cf1c5438986991cce1a145a251d9807201628c0c24d034247640c09180a3cb21a43ac5181849a1c4c8c051e38462476c6d280a30d0a47863ae826d0f4b1ce43d251df800e0e6a8eec06900d637a28edc0cf018e36928ecc2b303a51dae428876aa3af1c4c0539180a3ab07a452251d3864e0acc18651bb85420c5c134518f89ca0432187c22d009a028c8d08759062e1cdc18687890542071a13bc1811c3a0c3c13b8daa861f0c3c8dd4277a31e010413b805884d309a489881c6a36b21e43c2518f8302463c8e78243236a0c428e8c87b0ed1473e38a8227233301cc12491a684ef463c38a80a5014e02a418882772332089c8d3c1a303f546668c780a701520c4413b8e5d062e462c05580a503fa1c4c04380d107fe3a8470e83331b563a6c8d382b3009601b4719822d03b646628e6c8790fa9472e21c804f02ee028c3aa87590e621cdc3fb87d908ce15b41cc51c98146471e3b4887b0ead463e8c78e6ca3071c4c8c1519b8146466c3bd413980e204e28cbd197028601bc6e551c58e260c3418a82430665470e053827ea38306048dfc2b5062946f60be917ca37704546f191b981b6042a8c7c2b5231e44fc723830d23160c9c70e8e5d0402372c14e80411bc6016408a8daaa31f06048dc8e6d058e463c18a51b983020c448c7ca27015209341218e33231e39728dbc88b10c146d61938e6ca23f01d488f51b38e721e2a8d8c03700b121164408844a35f0ad408551ad8f16028c39c875ca357005c01181bea3530f7c02f51a782da05bc6fe91a380e2468a04dc09d013646960cc81c6a347038c09e51a184d2467e051919d8f46466e43c8754a333033c13487a30e621d540518437087246428cbc13f0282050c6f18dcb232b00fc0475193888a11048c8ce9522723a6a8c7c1db1b56463601d8058a317029c0548314a31309348c3c1a103a54616126885d8342075239fc73f10b9460e05480d523030ccc188517f8e2e1adc1bd84aca2fb01c409e430f856a39b2186c30f01660c328bdc2510cfa45e605a8310a2ef0dd43d6c56309591d0e3a187aca2eb145437d5173835606b436046eb892a202c37587418e8221d28b8c555031a16628b7c085086545b636586e6a2d704a40aa5153a2a61eba39ec86f0e7a1f1418f44bf8da20e5425f5169851a0a7a8b3c6db05921bea165c6db0e4a0b2c37d51658f920c828b1c1a5005145861328b30a2bf068c02081bea2bb11f428a9158a2b711f42b2915981fe12ba3e0c7c10f4f222c3d35157830a0c4a432c8650d591dd63ba880790e2201a40ac81511161dc23b2c7410ec9200e4019155911620528a9c88b10d5203e445880ea2a34534360514f84fa09d405c514d804600942e0514b8ace02140b351498daa13d426051478e22220c39e88370b8d099e13381910649451612381f4a287158c328837f085145064378871105144fe03981a3049207d289ec0d500b144ee1f1805e87f70d2c1fd513980ea112c1a58402a26f17b436051358e461c9c310513384d644c63c288790f4544be05380ab0b0944b61d7912b8bda17dc3605129816200a2893c6c50b964496388883710e2220a0d2c1a5034e1b02891c44b0759448603a8da9223f1134201511d8db2160288dc455017144662af842ea22f10dc235481f90f2207a88ac0db0205444e2af8432a223195438f510f8c42186c36b86fb0e261b02886c0d500b9442e1f0805ca213119c883c7d5220b21e43fb5103848a19ea1fdc07508960fea880c7130e2e16a22c1cda30a7636a22c0c583016a160287fc483090a43ea87ec711063e21fc44087c2a1f706f40db8028a1f31b3c28686eaa1ef1adc87ac5670e3d43ce29f90f18e222054877c88b10f943b612581f6a1d71b0c37485c721d321b441ac8811069439e10590e58e221e7c42f8884a1c71954870c55f0e3d437e380854d07d6151286ec0e101d6059286dc6c30d9a13ec37550d98d86142437650d78d861b3c37550d585de0bc457250d393660bb44bc50d188fe120401450cf8c86098434642df8e060a2c17a82e705bd43362a487010ada11ec29f50cb8c82154c20a50c9838a0772373c6c30dcd431e22f84631979) (q (ReplayFast.packedGroup 6 0x1eec98b83ff080a44e43aa88790fee4c7c16d8bf517d6164c91a93218bc638ba98fce791ce6164c1e08466a62f05b498c831b262e39d218dc6fd05b60c0c5f1830717f20c6c29d85390a6618a43118e2d1b0e4c7615282a321dd4c6698c8e0aa63718ac5ee53199c220b6c315853b17b946b68d681c8a62f14ec98ac62b1a814b46221844725a14c3698681cca62702d405992b6a62308ec02580c701461d543ac887910d21e8c3c4826f0392196c628530f845a02d4059867d0cf2175c33f81c9261b44c4137530b83f63802984c0ff0965218e44088630d594c1e0cc82db03fa07b2982cb8126070bd45f15301816602b48d352ffa44236e297ec2db06014bee05a80b30cfa182c33c5273816602b40cb819924e54be625b85890b014bd601692f4a5ef175c33e52f5828601ea979d2ad1c8d4bc69428deaa5df08d41158e4ca5db0a7419752eb816a02cc21f84431d263a9c300c6010cf94ba611e8e46a5cf0c7413752e585424b8e0599186a5c30ef41cd52df8bae075296ec59308d94b6e182867f062e0a1296cc0b501664b5e2fa867ca5ab11248c951e5a3ca0732969c6931c394b4670891391c1d4b3e42887baa59b4ab470052cb818a4b260648e14a58f0c5c0fe827ea4cf11040515261888210ec22292669ba7090c9304dcf8d721abc02a80531ba6076c6e78e49259202cc12182c5258d4b269568e37046601ac6eccdd91c114b1e08592c181b60a7a3ccc8230f31376602586b90d5e045408d8dd924ee39a406d816f258a39ac960810d021e060416252c1896e134c731844501461d6443487d9073a175c2f18e6d24ff1a4c33a4e199c6a375e03991a69b9f374c0ed8dcf1c0e045414e8dd69b9f373c70c81151c1a49fa70cce0b1c1b090c8e04dcf80aa1c5c38a8dcf01da046408a8e1923464ab40b28de51c02488416d8db51ba226441ee8e0d08664b0470a4dcfa55a1c5c14e8dd52346373c0b282db244237444d052c3a58637f2956c1a325594b160c184cf02194b0e16d8e46a583103c4c947d390d21f4a95fc0db235d0e1e1ee8386a57b1efc3ef52bb8d260a1210bc06f042e07da6e9cdd3053a389295cc245256f1a4c33c5219a432028a6e9cdd3022a37fa95ac7570145471e16d80a3238e04b2959c0a308da44143aa52b19c6a0b6c72652af80e649ba956c07325314aae16d81eca553152423d856d0a814a9e2b68d48a54b090c18852a380d607b2950c1dd0f2221ca94fd28701454a768be80dd02d54a6e176825d0649313612e825f18994a6611f81faa52f10ec2208445246a38423d8c8810f614a568d19270a5272004944c7bf0ea54a16069821f04fd49c693892851b9d488603780d3043e4882938c0ed2512363c938803b247e3744508528b90de1f12944c1151bc91cee39d8800a4e31c5c0b49211247d49be0d4824703f5492638b871324920bcc938926f25124a2c19891a31b9e05945088dd101a604548c68d8ea52309040e9528f8dd24a36388886d110221fa3c8c85f0f214a2e8d18de4a513468c942519ba3360652943c8510eb54a1614e8deca507029c8ec46eb8d8611d4283854b0dd51d063a0880aa4f309048c35275864e0c32398c7311c41205e4408816a49349d493c91a31bde373c6f281151b1e00ec924527981da4a0c93c8deea507494c93d52758d7249d4730528184ca0c7a93fc29d1bb521be438886ea4fb1d74051527ba34637ba93cc18123460ad408580db1b9d49de8d18dec900b22044025275853e494c6f6527383f638e2938c31724d749ac5fc526fa4d62e8a936c3271bd949ae5c982f518a149a638987150d31499e91a8e74a4cb39d42218e80a4bf01c492f5263834607e2930c17d0629497e0fc81f7004602cc8be51a382f6468a92ec07101ba057409d525b9bd218ac6fa51e7a4b609dc8df91e6a307029c8c151e784aa479a92dd1bf04a2496c5138e2503b6493c6cd45838b06363a92dc251030249661608314a4af08ac1168e1ea47b1114220923ca4ab09448e0525381ba46f2928c0a7015a46526e8cdd124a236c40a08db2a4a3052c0a18dce9ba337446f281471b69493e01d805900be02ac33e860d0cf146be0c091aea49b19d433e867f086a4782899c29d02c90c3e128822d009a066418784350cfa19e42eb867f226647fa8dfc18123ea09448df524b82da38040b791a31bd147d612a91f4a493016405380a923160b1c188513b807644ea8fac27723ea1cc2923ce3f227238f28eac199061e4754551524580e609240fb81fb03fa065c18752438332178c0e75241a3ca4692915c8690f1147d60c082b523160c5405780b7049247d4700810b002e036c02c8dd5022a365a3a4c8690e9147d68d191f51bca468c085801701b601646e781151b1d47d68d187170216044400b802501b601642018165248247d46c6922b1bb949066c98e112457076c3158a3f151204a44af51f58282045408b8da31b4e18ac267858313e922666d191391b411cc613b8231230248ac8fa8181056a0c3418a8317015e02dc1248e1f0216468c6f38dff02de48ec38b802501b6100c6e981651c5a0504315889913ea028c29d87551c621cc42c2877b0b1206528fac06500d201ac6f38e1f02fa47d291fc0d100b148f671691391c5548ee21e8e2ea473033c05147af91161eba91bc0b5062948d689c8e8ea467) (ReplayFast.packedGroup 6 0x391429d85931c7e119c97fc40507fd375670081411ba904168d18b9d255e4774994816d00964b2497480a30eb621443dd875910d21f648ce92ff05b6041297fc13f173a4abc8ce8e0102864bfa9a2c40508cd4d0e2c98bea820b04fc5ce92af25d2468c0b680a7016602b402587170e26068491081d503a637442eb82a1008a0c0418b82850c1a182c0c18109020a16942968029066a0e6c1e183c11d394d0625e90eea67f468c5ce92af23ba4ca40b6804b25924ba4051875b10a21eec3ac88690fb2467405380b307364cf62eb933b83b209fc150831706014b1e02580a30eb621443dd875910d21f643ab887b0f2e0ef419b839b0bae07540ec8197054207b49638300a6730c5c13f53378032075299acb9d255e468c999d29524b637f2998c62b07ed4cbe29d89f8a5d308d4974532d8eb221a43ec8335004e012c1de92df07354ca6964930f888e10e475052b38b264aca96cd1d31cd546765ce919d25b2460472652d9973a467498791f125b23972989c62b17f14c4617890ee87df08d416d800f002204cc1f781f2a61f468c5ce92af23ba467471a823502da012c051875b10a21eec8d1919d1bd62e740b680b5016602b498781831cb14c3e9578e35046a0b6c5f183070a760a847298403004e074a8cecb9d25b24672906c04b24194b9616d8ba8a33b467470e91a3173a46748c092af2326382c70092d11bca0b6c8d18b9d255e47740b6804b01461d6c42887bb25ca0c1a971d1391d3146765ce918125c60c748ce52e3a61e2e7405a80b30cf24604389833126264abc8c9931125c606845ce80b303a60adc73652e3973a4b8c8d18b9d255e47740b6804b2652028c3ad88510f760a8418253298cba314298bc25f04c2295a989cb9d261e4604389833118aa0c74988d19d17394c3e389871525921a62907d20f1d2a10fc74d530b830639fa97ac143063a26da964d2d9173949863aa80a2a47b0c7416d8ac0a33b398415b92e2a3274bbc1178e38973b468c0b680b5016602b402587170e26060c0c091930cf219fc97a919d1bce37fc7138e31247a01a406292610662388418e91e103fa07dc70f85a51c5e0b6c2c98b9ca4c34c4c8c9519d8166464c0c180ad009649848ce8e1b018a4c2c9898e59063a4c3c0cb819925914c2e8ce91930306076c9898e58a59307ec722519da5ea02d405991930cfa175c8d1816d015a012c98b919d1bca03148f4929703f6009c0cb8403235a01b46fa5297a3ba37a40cc91aca3d3110422291e8a33b4c5c97a80b50166464c33e85d702da012c034919d26164b2494b91aca61702cc056819703324c2a8cec0c500d24c5c93092f5016a02cc8c986790cfe05b4025931326524c44051831d233a09ba994c0b5016619f40568441088a4c9c18e930f032e06640fd9246a64f17cc7285317816a02cc8c986790cb2076c98b9313018a4c4421d8e54a623468c8c9932700d2196405a80b30cf24c5c97a816d00961cec9885327a62637aa98bd2d31c0d4c4605a80b3232619e433f867d262617cc7288e550b264c061e0846ca4e70b6c5eb5261a5ea02d405991930cfa175c0c0818302da012c93d8e0b24e639fc03480c524c246b40ed9300a5eb464c0c092f5047208b4980d3131c994bd60c08e27046a08bc70f92ad1c41464e0c0919323ef47dc11d823d1c4d47de71982391d01464e9658181030602cc05691f71c6638747408ea723264b868d38e46a327468c6fe806902da012c8c980a30eae21ec3cb8769016a029c05682db033207b40fe9197025a04c4007853b1d3644e41ff84031d2a10141a28e8b077a472c75051f7a59606040c191a323ee38c473f8dfb2602391416d92e10886111c8f5d1eb1d314b869808e450332468c6fd806902da02d4056804b01461d5c3ac887b10d21e5c3ec81f30c563a6489c84031d260cd41a285e325c23a228fbd2cb030205b4025871308924bd419891f7264e01a4051875910d21f6498b93111bfe389c71693291c414cae18e8c34a62302cc995931103b63862995c71303020cc405980ad032e49cc0fd8e191c0238fc994c31d0a7630d2988c44902da012c03480a30eb62144410875910d21e243898181066246b40e385e305424cac99493111c2214ec982532b8bae11240b680b5016602b473a8e731c7214ec0fd8027076a12dc2bd5329a6220c749949304a62301a42248c3526224ca629d8e52a64f1c4c0c083310892468c0b680b3015a379c6f78de51bd637a40ed831d03f6239c0cb9310a3ef1c4c0c092f5066211248d1816d00d647dc6f38def1bca37ac0cc81db063a4c4297ac4492596468c0b680b5015a012c97a9295255a47746f4925b014618ac89c84030eb248b46f98335068a21a46f887d925c14bd68fb92cd08924b2c0b6804b00d2028c3ac88690fb247dc98b875b10a220843aa88790e9602cc05693270a7638fc0fb821703fa4bd46e2532782da15dc2c99325a55a3902991ce3f0a7634ea98bc0b5016602b402583e70806009c19a834503f638ec70f931f248d47de22492cb02da012c03480a30eb621443dd81810d6a1abc98b91390c0647da98fc5e325c147de05680b5030211240b6804b00d2028c3ad88510f764c5c201833522721d6443487d9263e37fc70a8e0f078247da98fc1830e261c5c2d280ad016a0604224816d009601a4051875b10a2))) (q (ReplayFast.packedGroup 6 0x1da43cb87d907de4dbc9b8c5f31d254dbe025921787820e6a8ebc9c51d323a7c90b91d71cfd4db68d287850e724d4e43c85d70f464d4c33a536b864e39aa9b1ce99086e0324034804b0fb221a43ac80a304660b047185217938a114c74983c1067a02ac0588437019207ac034804b02ea469c722823501461d543ab875910f221ec43487f70f2e1f641cd85d70cea19fc234840507d6101c20581f11d1237248cac1fd242d1cde02584450e6e012c3ec878907360ef47148e4f0332076c0e449c5938a094411480b7015e14ec8ca930b1cea39e49a7c3ff0806101419a91caa32b27141278245045202dc05785330a7214ec0bb81eb00d2012c8ca934f22720ffc2018405066a0d149b185d70ce619fc9b48e2f1caa3a3c74281db018e111401783bd266b4cd4051536982ee01a402580c90876472c0518e830eaa0f1c43c93678fee11a29b1c17700d24d8c7178e551d1e3a140ed80c7088a4d961de920ca6c705dc034804b019210ec8e58e2b1ca206649b0c1db23594d3e02586fd1b0e3a5c7298e2d019210ec0cc81db014646b43aa87570eb2175c43c887b10d219cc3d187970f1219fc13581f3038e18f40ff85b3263946564e2824b0a764d3a4e2c1050e2e1c549b086790cfa465403a83ff138a100a9abc3bd1d0946568ca853b26ad4d868ca853b089e4d5a4e2c02700360d144e280b8a6b33714113923d840248f28cac1eb020a1c5c38a9359046a465403a844f07fe100c05c86790cfa009c00d8345138b271421951958a7605dc034804b1d2e032421d80a30eaa1d6443c88690fee1f648ca86790cfa19fc2eb935f0be63a329afc43b0192012c1e0846d0ada0e728cac0690a763a5c0648177009610ec051875910d21f643ab887b0f2e1da408280b10156114c74683c125be07b48ca812d26bb035c007935b873212dc08652df8096065c008819907364b7c7165195827e1c5c38a81fd232a023c04a80430851465638b8715085e371403c8bc09bbb04fc05580b10282050c6ee91951b894d6629d935926aa4d3e9a79246a6b3375c71f53538cfe09ba90cd21900f527160438605037d07ae0f589c51cfe09448ebd1c11cd5271616d934b1c8907ae9a981eb261609440828311238214ec9ab8075089e02e433c827d23ad07ae29d935326b24d5c03a844f07fe100c202833503d608a412891cb1cf107ae38a853b26ae01d422783ff0e2e100c1a28433066a10140828679017219f406980850c1a07ac73c91c123ad07ae09483c1239607ac4e253579cea09449ab5359820a1c5c38a935900ea113c1ff9355080638e41a28251238210cc05c80d323ad4d6671f8e7504924d5e8e08e64a6a70b6c9a9934b1bbd4d56039824b03f6009c2278402a6a70b6c9a75351849639029a7c53b020a1c5c38a934d00ea113c1ff8403080a009c19a834508664d3c8e58e41049607ea8e5c06901920f048e5534f845208bc05c81fb01a638d29a6ce3f269701cc12591a6a66b1d643a480569bb74abc7204b9d8c023a3a082d2cb173a468c05a80b3020a376c6f991390c024cd2971d3151ce94b2616d81329bb7060c6ed519d887a48d26edcb9d255e376c96480b3016a041498c8277046e46746f0d1d31c6d376e9648b9d020a4b8c6f091a3255e47740b6804b014606043ad885110421d5c43d87e70f2e1da48ee816d1bb604c4097800f267e0b6c7398e8122724cc473a533f8eb621444108e011c8a15dc2c98e409bb705b405380ad027e4cfc9a393491ce6382c89c8141028639d46ed8dc10c5600fc1fa840501214d2616d8be2a68f3874740919705b607f4099800d03d94cfe7008e45031a15da3afc75f01454ce616d9312a6533a9c29d91909bc3060c6f05319a63208d411b8e730c023a0298cd2af1c7238f430092e8a5d710dc75051eda5d247b26f0cb9d020a4b8c9578ddf234647740b6804b03024c2c16d8235014637843ab887b0ed21e5c096800d03da07f48d18b9d255e47740b6804b01461d6c42887bb233a029c059933906054b8e05a80b326324b5474992eb25c54c663008e9308763a3a6f0c13f173a4abc0828ddf03024c2c11a82db234647740b6804b01461d5c3ad887b10a21e5c3dd92c926323a4c7538e1b227205040a18e991bc23724315925103fa07c298cd30b046a0b6c29d91910606062c707913926314c2e7398e7f227214ec73a4ddfa48e14ec7224105a3462e7495791dd02da012c9649329020a37f46f48ddf046e028a8f6ce39046e3a02082c10526524b248d18b9d255e47740b6804b03024c2c71c8e81046e028c3ab887b0fce4cfc8f68e74a67f468c5ce92af23ba4ca40b6804b020a4b247408e39046e028c05a80b3015a4cb6201932d068a39ba082d3292592468c5ce92af23ba05b402592e9014604146ef52c785420c1a6efd32925922e748d180b5016602b499a8403265a0d146f84105a3462e7495791dd265205b402592c925d2028c3ad8851104204147208e01268e060c72285930aed041608291a3173a4abc8ee932902da012c96492e901461d6c42887bb0eae21ec3cb8769233a029c05987170e260b6c963812d001e00340f681fd267e0edc1e183c11d3a3a1499d82830306182c2d2934901b2377a9a4c4a90a5d4d1e8d18b9d255e4774994816d00964b2497480a30eaa21e43fb80b5015a390470083c10306) (q (ReplayFast.packedGroup 6 0x1f643aa88790fee01d49b7935f066a19fc2018d8181560a1239bd1cb063607ac6c092e10e6e031c0648e790486395239bc1eb0636472c6c092e11d0201d405b8403068a0cd4114913925aa05dc034804b01461d6443487d9263e090c8ea87370bc64e1298fc1eb1d02012c9858e27263e39ba970c075016e100c1a2833507fe101411486af22721ad430192d502ee01a402582db25c2028c06492351d424c845fa52e184521abc35a860302ee1d6c42887bb25c20c1c5fa8bf90cb64da452281c51c5d4b863ad88510f761abc35a860326ca38ca6c0d2cb239607ac9708e81046e1abc18d91390d6a180c96a817700d2012c051875910d21e249bf91d526f64b5403481771d0208dc02580a30eba208c429875910d21e243ec875510f21fdc29985390dfa4e242f191ff26be2fd433681db0c6e0b7416a8d8126814e2671393858e6238928eace731c564754728537f83d64b54034817723964b8474082370096028c3ac88690f121d5443c87f70d5e0c6c89c86b50c061c5c3899389270a2fd45fc865b26fe4d0e70785a526854e160348177046e012c05185330a7204a416e82d5270a4e1a9c5ce7306220c9c7315389a6f63a3a9c2c75510f21dec082938525d34ba42c98e0ea70f04149bbce2726ee0c429c2c75d1046214c3ac88690f121f6411b810500961bf40cc85e31b8e073c6c1938385420c529bdc237020a012c7178e790332178c18a82a1039d4ba67398311062e065470752e183d61abc18d91390d6a180c8e5817700d20b6c11a937b17ea4b8406492e8a5c34b5402580a30eaa1d6c43c88510fee1eec9708306a7030d140698432a5c31abc89c86b50c062fd496a92e10bc64e0471752e1a5c238aa9c0cbf90cb64dfe2f183c125ba37fa9bdd37b01923a829bdce33046a1abc89c86b50c064b5402580a30eb621443dd936597ea0c1c970c1c51489472e08292e123964abc71c931d849a49628e5c1eb25c23a0418d807525aa05dc03491cb263a02dc1148249047e100c9858e271c9a0d142f180c703b64d94737531da3964c7418d5377864e389298ec075234d4ba671785e31d1d3a0613b8e80a3974b8471c92e903d6391c70f823b1bbe0c6c03a80b707fe100c202833523954ba68e08e36a5c30c6c03a92e1016e08a41ff8403080a0cd498e92af25d14c7618d807525c202dc201802704524c7411f81f926ee031c0648e54a6ef07ac357831b22721ad4301807508060d141ff92d502ee01a402580a30eaa21e43a2934f0e2e1c4c38a84330d3202349bd812917f22fd432d8bfaa69f012c7198e951cba3a2c0ed802f077a015a98ec31b00ea4b8405b8403066a0ffc202822925d3377c8e5d1cb1c814b8618d81eb017a4b849578ddf255e4ba403a85330a7214ec720886701564d3a433d2af1c820f0496a806902ee012c97480a30eb621443dd875510f21fdc72387130e2a219c6bf8699263a38d26bfd2af25d20c0c18b8bb7050a18349bb4867a55e39041e092d500d205dc02592e901461d7441188530eb621443dd875910d21f643aa88790fee391c6bf86fd0e261c5416c82d31b8e175c2ec85df0d5a219c42f884926ee1a6471a86851ae611a431d8632a6ef01d40ec81d50542009c1828401062e1014142867f08d1371e336866b0c6e4d0205ec0c7017a03247208e55042e371a970c1eb063601d497091a726ed4df6016807ea6f72854508865b14154dde0f592d500d205dc17991f70096028c3ae882310a61d6443487d90d5e0c6c89c86b50c0614cc29c86fd1bbe35fc70f85e31ad62fd433582d905a618dc720934180960f049b7839d06824d02970c07525c14d8e25b81108337028c3ae882310a61d644348789235a0734335819b054a1a0c8774e899d361ad4357937a863707ac29d85330a724b540bb806900963a5c0648e890452028c3ad88510f764ddc71f831b1cea09341218e2d1ca647560ed91d4863714ec74b8e9b0e261c5416d831b04824d8a18dc53b06363a6a9bdc60326f348cc5fa5377a5aa01a40bb8e970192012c11480a30eba208c42980af1d36361c37e87130e2a0924937823f1cea38b434c8e530d0a076c3348bfb0cd6467c16c82d30bc2176c31e90ee9d1314ec74b80c903d63a6c299853925aa05dc03481050096375c71f823701461d5c3ac875b10f621a442887970f121eec744937326eb496473a537385b6475a9b1c6991ca64c763428bfaa3af3a5c38b87130b4a4d0c7084e89846e04147168e891cea0c5418882a113893a267168199046e361c0bb80690dfa0b6c0f681f306060c1c31e82ed0c524c724e2c04b234a076c73283271ca50c6e0bb82370a760c6c70841eb938a07ac03a9139089e0ffc2018e93080a0cd41a28e89005e0ef474f80690096032421c82030452091412782511cb238c473f81db02ea4cd2101c439019219e433e867f0bae11a4883936e83d7271474c85350a7a36240f5806900961bf474f80c9086e475c05b8229048a093c128824b1cb238c473f8e4503b606640ba91ad0146175c3ab87590ce621ec434867f0f2e1e248cf81f3234a080c0ff862d2639475e4e28e9f23ae375c722936326e305bc70d513183b609bc89891a4a6c719f42eb89c51d3204149b98e7f062a4d8c9b89217886e012c19e9216a6e719f42eb8437019201a4025823501461d5c3ac887b10d2) (ReplayFast.packedGroup 6 0x1624980531f839a08d403481750096028c3ac88690fb21d5c43d87970ed21d5443c87f705b602f408283ef25d20f0490b8e290732175c20283eb081612dc99b88d103e2161c0fe80ab08aa024c6e5530f817a4c3c0938e9aa61f073411a806902ea012c051875910d21f643ab887b0f2e1da43aa88790fee0b6c05e83ef25f24ba41228ea0a5f3041402583c11c520e641f584b703e6161c0cc84551c654ba6082804b24c6161c25b839f0bae19f4750526388aa3a82714c04b07820e6497c8466839b05d405e8069039a0f9c714919926aa4c3c8ced19d232146661f3924708723902714c105089a161c25b807508060d1419a802722720bcc025919924de4d540fd91f7047e028c3aa875910f221a43a287d9269e38a49748e2a9c53012c1cc839f077a178c7145199820a11342c2858900ea100c1a2833507fe10141f392471c764c7c1de87d510f21fdc2338e40839b46640e6843d08863a5a0e6d199047a05d405e8069020a012c05187550eb21d6c43c886910a21fdc3ec87bb039a4abc71f926325b74abc025833d263e4b6c7208e350d0a0f0423692f907314c7e082804b0b0e12dc1cc83c11c814b6e120833d255e08f402580ab1c820f0490b83990bae12dc2c0858903b211b415092da839b466405e92c7255a073498f5341a43a3a3298fc0bd02ea01a498f9321820a4874715531f847a012c0518105243a4ba6039875910d21e243aa88790f4608f4082804b1ca2076c97481fd03f2008c0cb81c725d70a8408552e9847a09ac3428e8e839b08f403481750096028c3ac88690f121f64082839125c238b49198e5303b607240e6801105424d8c1cf52e180d2012c051875910d21f64082833d25c2375c05b8587096e0e641e08e2ea5c30cf4039804b01461d6443487d9020a178c90b839f096e161c05b81fb1caa065c9b052d98e2e1c4c22885870b0a4b5e26585a8a58f08f403481750096028c3ac88690fb2041471f8e1f241a498e90e8e3ca41b178c90b8e40a33302f40f58e9b25d6391c039926f1c660bcc8fb817500d2041402580a30eaa1d6443c88690e8a1f649798e5d03b64664903d21d1d29466619e919923970f04750519980e60414025839900ae12dc01685871b96362605b920683d711540f58737849e4b5a0f5c105024e14cc0f5921d0c4e3a34341c4371d1d189e21f84391d2d14ce11782391c4107ae082812708aa05d4034804b01461d6443487d90f1207ac90e8e3d0632092c97b431b849617cc33e4319809638ac71e8e5100e6092c0fd81db032e07220f5c10508aa161c25b804b269a0cf41cf83990bae0f049a8867c824f115495c40bd83d60c6c09391391d2602f429985db1cfe4dc47538319046e111c034804b0332066c2f186272359176e299806902ea0b6c75385db1cb23a7c2f0c7130e2a1a1434c8bfa8bb744e42ed8ea71d26111c11b804b01461d5443c875910d21f643c485e10eb621443dd87f704823a7c341936f0bae4b1c0ec4683848201d419a8403015635fa2f0cea7046e3a4c2238105009638c40cc85e3039e0e741509362817b07ac18d8ea7024e44e4749844700ea01a4722926f1c6208ec2f180bd233239fc0ba85e0817b0c6c72280c7017a08fc72c45e180ea49bc71885db22723a4c2f0920d0c4f076c72c45dba272176c74945e180ea08fc8d345db87823a7a093c31b024e14ce0628e1a87d3180c181c5e317e1085e11f8216824f07ac18d8ea71d32049c73f91991c8a18ac18183199c624b648c043038636066c72c81db1545066e082824326d60c42093c1eb06363a9c09392af26723912093c1eb06363a9c221806902ea012c11e80a30eae21ec3cb8e31024e391431582db033207ca093c31b1c6207ac753844300d205d4025823d01461d6c42887bb0a6a14f46c486fd024e39640ed83e90d06066c183830317f20a9415183190c4e43ba0cdc68300d205d411e82d905a6066c2f085db21dd0fa6039823d233e07f4931412780e61d5c43d87330eaa21e43a5831b00d2012c11f821703ee07ec6e481fd032e00b49be807b07d2049c009431ba596472c0f5831b0e6e4b84740823725aa05dc034804b01461d543ac875d10f221a441187f70fb2214c29991811c9a4c2c73c8dc78d0a35ec334453383d64b54034817723960c6c39b92e11d0208dc02580a30eb221a43ec875510f21fdc29992e922721c5c3898bf9268635ee03a804b078214e432d8dc68a730f0403a804b268114ce0348177046e14cc29c812905ba0b546bd92e99cf247568e98e669af7090402580a30eaa21e43bd9139020a4ba402580a30eaa21e43fb875910d21f641208075078235ec2ef85d90d02371e23684690ada10141cc833508011a0635786fd0e26196c3408c9321de1b0c3638d831aea34048e985210df535ee1e0804b01461d5443c877b0eb221a43ec875d1046214c37e91d51b8e0e7418b856d032a35ea970c17700d20b6c970805314894b8611a92d50096028c3aa87590eb621e443488510fee1f643dd92e126420c0c9a287130e2a1a6498f8e54a68b2fe489c807525aa012c38987150d322fec32d86851ca20f049a0d36f073a0cd42b6934508014c8696a82350096028c3ad88510f761c4c38a8e5d0d320c0c98fcbfb04ca2912970d2d50096028c3ad88510f760c1c1509278a3ab012c051875910d2)))) (q (q (ReplayFast.packedGroup 6 0x387c19e821703ee0e646db81fd0fbe102c944937ca407012c3ab875910f621a43b487d9033a0e62657c40b195d474e22780b708721d5c3ac887b10d21da43ec819d26de46762eb927ea20f04346eac175016e02c4034802301ae036c0fd8133025e0b6c6ea419d82ea02f4034800f067a04cc16d934c817b4b2c05e8105033a3a12750c7130e2a1a647158e5103b61a145534e858b0a161c38b87131bc3133c2d44d85820a012c1288311062a19e433e8317054219fc2eb85f3264e38ac0ed930c8e8f4874739419f878210e4025819f045209441258e391c4e39340cc81db0d020e6419a833d0bb239d2340c7d50fba21e441187f70f1611b40e4867f0bae19ca313c16f24b2382a2f0c5170b51067e21c86790cfa19fc2eb819e8bb301d4201419f873a441c236419d833a02f4389871508a21154740819f1ce6189c2ec8e510d3246043428e2b03b62a9a2ecc105016e067405e84512716067e0ce80bd08aa3a0422886b50d5e067c73c85d91caa460471786030bc6177e0ed8a9e8bb3041405b819d033e39e429ac311064e399a0cfc19d017a1154740844d0e261c542f085350d32067c8c08e751c9a18ac3428d72833f02f422a87130e2a14d434c819d1d02178411b83c1089a114421a8069024a012c35a86af0c0614f4315819f014604ac5fc453d820a012c7298e2d2466076c901419f8eb221a43ec875510f21fdc1e0804b067a485c1cc85e3096e38842c08685033d14d60ce80bd089a1d1c29a8e7523a6399229ac535033a02f422a8e812626178229ac747017a113405b819d020a4dd421a8069033a02f422a8e810bc208dc025812b01461d6443487d90eaa21e43fb82d505ba1d1c1e0853d0a6a0cf490b83990bb2177c25b85810b121a042364747833a02f42f0844d016e04143a38d851cea0c441938e649b0b02f422a86af08a21ad4301819d1d0202dc082862b17e2178c9bb4747833a02f422a8e810bc208dc2268435016e01a4082804b0256028c3ac88690fb21e249c381990bc6485c0e793831ce917860ce87470bc24abc8c08e388bc302f422a87130e2a1d1c34c83c1033a3a042268451086a02dc05881250d6a1abc301874d03ee07f46c2812b17ea178c2f08e209b0b2fcc034804b25c2394c71681db0d0a467a5f9c231047638823a6c04b00a238d470f81db0bc62fca3a3c19d0e8e4abc6f08e388e8f067405e84551d021134228843500d2012c35a86af0c061d1c9bc874d1b0a085c70f823b241a492c8ef474d8e2e1c5403b840b085e2f023a3c19d017a10d405b8069020a04a43a687471b0a085c71c8311064e38da6c2d2ad1b711d3605e844d255a38fa3a3c02d067a102c03e874f0e9a21a443d87d90ff238a2313c4511d1d0676965819c87d3090405c41cd9d2e3a8431583910d6a1abc1f48e2e833b02f40e6823505b606741f3844d0c4e3a143a392350f2b10f439b91908e8f01d405e844d08060d1489c8e831b0a0cd41ff840500d21bf4715919d2572394491a81db033200bc02583c700ae1d143a3887910f61e143ca87d1039207cc0f6836506ce16cc31e81ff0a96451a8cec3e723393a1631380bd033a11340e6844708723a8439b8075089a100c1a2802525723a12974c3c3077a3a1a742c235020a012c7178e551d0a076c01783bd00ae1d1443c878525d64692313c0bd020a067422685850b12161c25b807508060d1419a83ff080a44e40e6823502ea01a402580a30eaa1d6443c88690fee1f643138e83246a4b7e1e38466a40f01d4201834507fe1c5412080b901a6444a313c04b1c524d5c1cc419d817a04140ce8627240e4d02300c24f0c01481e05e819d0c4e10dc2b58105245135f618e8ba2833b073405e8105033a35f499c93409afb067405e8105067e472c39b8d7d2681472e0829206a22f090495b4d7d817a041419f85850b12073411a806902ea012c051875710f61e5c3aa88790fee0b6c2b59321033207cc1f592071afa3774339867f222e48a26eec04b0bae46b40ed93269afb091419f8105256e481a19fc45108aa3a520cec1cd046a01a40ba804b01461d6443487d90eae21ec16d80bd0ad6041437e91cb2672361c0ce8587096e0cfc0f88398867f0f0474b41f18f2e1da4034800f00220cfc09681f303da153c178862321e506760e6823500d205d402580a30eae21ec3cb91cb2672067432c875910d21f6416d80b71d2e0f0496f81ed03fa07c42f08e5283e302ac05b806902ea012c051875b10a21eec3ac88690fb21d5c43d876903e24cf49b741f180d2003c0968ddd1c21067e2c4846c833b472c32c8391039a08d403481750096028c3ab887b0fce1e5c3b482db1d12196435783910d6a180c16d823502ea01a437e853d0a6a0fbc31583f303e62fc40f88649001a06640cf819d0bbe04b46be9310a39702f497491cb1d364be622a8736a397073411a806902ea012c051875910d21f643ab887b0f2e1da405e810507de4c7c05b824f0b0e12dc8e58398a5d34c040e682db25d238b472981db14894ba60e6823500d205d402580a30eb221a43ec875710f61e5c3b4875510f21fdc3d182db03ca0bcc05e810507de4be493192e90b0e094c25b839f0bae19cc33f8e2f1caa076c9738e14a603073411a806902ea012c051875510f21fdc05e8105261e090498f8e9b08aa19e42c2867f1d2e) (q (ReplayFast.packedGroup 6 0x399a1cbc39707820cfc13b8243020a0c441938dd91c49399e2c98d309bb3041419f824306220c9c034823b1bb10e5e082833f04860c4419383971ccd39968f280a2872f0cfc22a8e6508a6090c0828311064e0e5c7314e6582ee4dc21cbc33f0486041418883271c4a115419f8243020a0c4419383971cd536fe11991a4872f0cfc2278243020a0c441938069072e08cc8ce8e65067a485c121810506220c9c05e80690fae21ec3f383f1081638dc10b8dbe872f0f040828243062a0a8402580a30eaa1d6443c88690fee1f643c4839726de00440e743978cb2090c2eb867525a619fc96e433f867e0e5c73c52238ab643ba8e9ce8123a6389a741c143265d373e0258007179b373c02b4397867e02f45f182db26490cfe5e6833f1c4e0e5c05e81051d064ae4740874723a71ad4357839124953a0e05e806908a211542268e731d0239d42f1833d242e3a8c3eb8e2990f61f9a19fc33f179b10d421c843d086e4ae48c8433f872e041438b8713067e161c2c292b923ee4b5c5e64dc380e608fc05c4bcd820a161c25b92b900d205d402580a30eb221a43ec83a50eae21ec3f387970ed21d5443c87f70b0a162474a84cf1d220f2c2338405179a3a34695c07507fd2f3605e80692446102c9988dc3042e38f21d2c04b0782474a19fc175072e02f4034804b08a2115422691f701461d543ab875910f221ec43487f70fce1f6419f8e2b1c5a38cc19e8d2b1c510cfe03481750096028c3ab887b0fce1e5c3aa88790e96113422880b7016202f41d283c1067e3a3474183f507e218ac0039272874b01a40ba804b01461d5c43d87e70f2e1da422a8451089a02f41d28e8d1d06488c1f843a580d205d402580a30eb221a43ec875710f61da405e8105074a0b6c3efd35d02650e9697992ad258d0e5e05e806900960e5c1d29247179a39fc7398177227239d495c91f71d02028c3ab887b0ed21f9c3ef8ea2a48f10ec21b91ea979b05d41d28397017a01a4082804b257247dc051875b10a2208493f8bcd227201a40ba804b014602f4923928926921d6c42888210eae21ec3f38175017a01a49705289876e01a40ba804b066a00441d785d700aa46b2923c0bd25124d2489c875b10a220843ab887b0fce05d405e8069259a15dc63f858f255a491c72183f107a6101c71d527f8d6a1abc74a86031a762f8c6a0865b05b6350c71e823f24fd4c0602580a30eaa21e43a28057000a46b293fc07303ee09ee13d80b8874b0e5c05e8069009602c405b8435074a39fc73981772272114c73a91f71d02028c3aa875710f221ec3a587e71d46001c93f93151c7149fe10b81f71b8207f4205807e9d474cc41f88e390816085c6e047dfa27239d405e80690e2e1c5419a800f067204bc737813f07aa174c0249221085e0e221d2c435072e02f4034804b02ea49fc8fb80a30eae1d6c43d88510fce20843ef9139074a3a8c9a492e18e2e1c54966857708ba0fc465b9247042e10ba966ce991c8a0fc410b840b1b913a8e1cb804b017a49fc21a806902ea47dc05192cd0fbe04143ab887b0ed21d6c4288821074a0f2c1db875d1046214c38b8713066a003c09982db1d4612dc1d885d70cd6118c906c5a51a613a8e0ba8435016e02c42bd8e451d4607ec269920ca59b1d5c43d87970ed205d4034919125e60fbc9664bcd9c6215dc2c98dfe874b1d5443c87f7086a02f49448bcd259a350463f83a51a761b442d9865b1a8611a430986170c7634d48758d44a59b1d5c43d87e70ed205d421a80ab016202f4034919125e60fc416d8405080e102c0988e8b1b9604fc0218090979b44e43ad885110421d5c43d87e7017a4b3497982db175e0e8c5e652cd82ea10d405b80b1017a01a42bd91a71d324cc472252898eae21ec3b48175017a01a40078133025e0b6c38b87130b4a4b340c68d308fbf02f45f182db0fbd49fe0ba8435016e02c4034844f08a63a34715823901461d543ab887910f61d2c3b487970fce3a0c1f8800707de49ce71e821703ee370c0fe807e9d0708e405580b100d21014203840b1d06370c10b80431c7a4c1c049522382ea01a41f787dfa55a38f21cbc0bd0d6a1abc1c887df2572180c1cb8e27246a3a021cbc7df257247dc21c8069009605d41cb80a29a574cc42058e1f042e36da1cbc04b08720f041c892b90eb221a43ec91d30eae21ec3f387690eaa21e43fb81750d5e1ad430180bd1a560e5c03a83ff0806101419a846924464dba1cbc7130e2e16941e08439072202f4034839726de48cc2f183f71c6237fc32d92dc9a571c4c38b85a5017a3a9c70e92f30b2649ca1cbc0bd00d2003c19e8397025e38440c68d2aa3a70e441cc839d066a0cf42ec92331d351f7e1c880bd0d6a1abc3ef8e7f1c4e05dc8e98e812497180c91ac5e31a75474e05b8439017a01a4025844f1cea0cf48e9919d242d474e3eb87d910f621a43f3875907e2028c20582331b82085c71c47df88720e44034804b02ea1f7c8fb845701461d5c43d876923a612dc05e8105220d474e3ac88690fb21d5c43d87690eaa21e43fb817501620f0421c80bd00d2012c1cc839d066a003c2008133025e101416d846725e606342f18dfe8fbf05d405b80b1087201a4082804b0fbe12dc8e980a3046a08e470f81fb241b008c08647df889e05d405b80b1078210e4034804b2406028c11a8239269a) (ReplayFast.packedGroup 6 0x71c33f82f504dd07ae0cd8e4d1c6a4d5412581eb173a396219fc19b017a1c4c38a833f255e14f48c086991cfa39bc0ba8e091d0238e4226868523ab39d43158d3c9cdf02f40cd833f255e14f48c087130e2a1a6473e91ed078201a402580a30eaa1d5c43c887b0e8a1da43cb8e6f001a0b6c8e5c74d1d01003605e8069009604cc5ef8003001a015c12f81ec9cfb4ac45f14e6f8e261c5434c8e351c87391c3a6c6851a8514f619f80b7020a115429e92591c1114f619f80b7020a49642278455067e02ac05b80b10782066c05e806900961d3497780a30eaa1d5c0ce887910f6175c3fb87690cea4cdc33f846d08d2101429e8e991cfe102c16d8dc9026204fc048453d878202f42c783971cfa39d4203853d1cdd1d362278455067e4abc1e0819b017a01a40258e391c8a38d471f822f067a028c3ab920310f612e43f38e4307e2101c71d853d87ba31fa19fc3c10722066c05e81250d6a1abc3898715067e1a64301874d02ea05dc7408d430d0a388472c91950bc6113469b862b0a791d360cd833f17e602dc03481050096028c3a6875910d21e248e5831504ee0a849219384a3970cfc3a683c103ca066c5f980bd239647549a48e26a3ab01a402580a30eae21ec3b4875510f21d1405e812503b64c0402b85e300063a049618132a3974d247264bf3a3ee2fcc13b474d833602dc058812507820cfc8d383910d5e1ad430187130e2a1a643a68e46867f02dc1e0819b020a012c22a833f013a05dc7048e311cb20c4418a81db062e0a84735936d1c8939ae05b80b103f607dc0cb81fd04d10cfe0cd8e6b03ca0cfc92b89c58466388219fce6b020a02dc19f831505420c4418b844f033601a402580a30eb221a43c491cb23aa271471651d580d2012c051875910d21f643ab887b0fce02f419e921707ee175c92681e917c5472e05b91c11c9139ae05b8105067e0c4418b80b10782066c03491a71cd5465605b8e189cd7012c71a8e1f045a076c051930126a61d52313c2db14710cfe05b80b10782189c8d3833e973b19641e0819b017a01a402586fd0a664d34051833d0eae0674901887b0bae12f425c87e70cea0fdc1f885b30c7618c44218c7f1116185c43586e71a89189e22780ab016e02c41e0819b00d2012c97780a30eaa067443c85d70fee19d433f8469072e10147138e751c9a102c20381db233e37048ca8e6e867f113c0cd80bd00d204140258e351c7208bc0518757240621ec25b8769220d066e082819b255e090419f84350c4e472c5ce92d523aa3a042218e6aa3ab4b5405e8105222e4b6474751cb8c4e10d421f84451cd73a7c74b92070b09189e21a8439087a10dc92391910b0a18049038e8c867f0cfc0cd91d50c4d1d1e22a8e9e8c4f0cfc73c80bd26920cfc6ed819a8bb739e49a48e40867f066c1208105067e05d4313433f867e066c082824124b10cfe19f819b020a176c735873723961d1c73f51cba55e02f408291170b0e16148e5920723ca0b6c5ee862b2681479626f8e3ca22f3a4c7228ea722720b6c98d8e989cd701a4025833f033609042ed931901464abc05e924b1cd649ca2edc33f03364abc05e8069020a012c1e0927f222e47b4051875710f61f9c2ed8e391d0239fc4338585240e39d22edc75910d21f643ab887b0fce1da40cd92af017a01a4082804b0bb6161c2c284b7240e0e648f2800f2591176e05e80691d4e39142ed88671d31445e88b819aa4ff0cfc0cd8241255e02f4034804b249647b4051875710f61f9c7358e391d02219c73a8075265939ae3ad88511042066c95780bd1cd537662b58dd8a497066c12092b7067f066c120810524b20cfa731c4531cc5219e19e9330867f219c19f81751c121144739433f90ce066c957833f017a492c939ce391ce63a0489c92e2a497066c957833f23da01a402580a30eb621444108867017a3a8c9a4920d9c8a114471e4ea3a55e39ae5f1857705b6164c7004867867e066c05e8069020a012c1e0886702ea3824740844d1cea0cf475187e910d21f64735486783364abc19f91ed017a01a402580a310ce1d5c43d87e7241a39fc740844d1cea0cf4751520d83364abc19f91ed00d2012c051875b10a21eec3ac88690fb21d5c43d87970ed2219c0558241017a483416d8133001e00349b781ed0bae07f499d520da55e391422691e58eb621443dd875910d21f643aa88790fee4abc97992db1c7d219e1e0833f033601a4082804b01461d6443487d910ce39ae7358e6090cf01a402580a3072215ac22b80ab017a4d243ad885110420f9c0cd8241017a15ec2bb84bb0b16219a735c241056e4a440ec80230bae044c25b839c867f066c95780bd08aa114c704833f1c6f39cc9a48e3c9c1305d40bb8e7e9bb31c5c38985358b26483219fc33f03364abc71b8e61072f02f49a4433f889e11540cd92af00d2012c1cb833f0146382c11a8e00872f066c95780bd00d2012c38b87130b4a0cfc0518d310b2639fc11a8e44867f066c120819d0bae0adc0ec419d8eb221a43ec875710f61da490b936f033a39d20cdc105067e066c21a8397257209dc96a844724510e5e21a84391d0a491a0cdc535072e0cfc0828e8503350e5e1cb8535867e090c0828534872f0e5c19f8243020a0c44193819b25b2398a0cdce090e2e1c4c2d28dd903353826082824306220c9c7044dd9817a))) (q (ReplayFast.packedGroup 6 0x175c3aa867510f219fc9b340bd809601b48ef92168143389c74086b50d5e180c73985e31a6d003605e800d00a62a32006c0bd033602840f5800d04ee46040f2819d247509a60259130801b066c00680a103d609a421a809f017a01a472a87371c5e076c1878a3903d22a22134c2691ca90cfe18e8b9a84df4c1461a41e5a3e23972050c19b017a02840f5826f2302079454643198096076c73542699c820924134426f83d600340828251062a09bc1608e2e84df028418c822b020a07ac128831505420c4418b800d00d2012c0ed91a50f161e1441188790eba1e8c051826f02ee19fc3a38678863307ac12880a1001a09a6082831505420c4418b804b1c8201cc937913f03f638bc0fe819703b608b413441eb801a39e41cb800d1bb6003471780a1017a06760ed8a8c814300340cd8e54801b066c082800d086a028421c843d086e491c8c887951b0a47bc90e843d087210dc8c880bd1c5639cc74681db26aa189c8cc400d833602f4389871503d61a64006918104ee06743428a8b03cb076c9c2419d833a066c0f5800d230209dc7508bf30e261c5434c8069020a012c0f280a302ee487472c41e58eae21ec3f381e51c6a092470c41e5a272394c05e80690c564cc41fa8d3d0672117c72783d518f500360cd87130e2a07ac34c80bd03ca1d340f58319255e47b4034804b017a06740cd87130e2a1a640f2891f02ea028c3ab887b0fce1e5c3b4875510f21d14092800c86330cfc0f2819b0e261c540f58699033a02f40828319074a47cc70443a583d607940cd87130e2a1a6405e91cb03d607940cd87130e2a1a6405e874d074a01cc0f591f700d2012c051875510f21d1405e819d03361c4c38a869903ca0c6419f91911c66076c29e8057076e0f2c1e38ea51d160d0c26983ac8a7b01a402580a30eae21ec3f38769017a00ac0038003000a00b41f8812f0a7a372c202813f03fa025a1d2c1eb23ee0e940f2433f83ca066c389871503d61a640ce80bd0fbe4abc8f6891f02ea0cfa48fce811ce638e4342913923a90cfe034804b01461d6c4288821255e066c389871503d61a640ce80bd123e11447519116801b464472392c307de0cfc006491f9d2a38f434282db17bd1f7e0f2819b0e261c540f58699033a02f418c84511c1202f40ce81eb03361c4c38a869903ca0c6489c91f7016e02c4034804b0fbe3a047138e750d0a076c69e919f0c5607f40fb8e388fbf02f40f5819b0e261c5434c80b701620e940fd81f7032e07f429e874d1c6514f6034804b01461d644348789017a076c8d09303038d0e96034804b01461d5c43d87e70f2e1da43aa88790e8a066c389871503d61a640ce80bd024a1d348c88e4725860fbc3ef833f97be117c1f843198e9a3a520f2c19b0e261c540f58699033a02f47268e511cba39f489c807324de394c0f283a51cb20c6419f43a5820a47ca19fc17500d2012c11e80a30eba208c429875b10a220843ab887b0fce1d5443c8745017a15dc335846308c2373c1f841e5833607948ca43199a82196c6a141eb833a04140f58251062a0c6439b82b31cc50c660cd8319067e361492b822d063638aa19fc10504a20c541508069009611542298e2b1d26076c1168177248a028c9208e3c86333944229831b0c0236144e28e3483d7067405e81eb255e1cdc2298e3683d706740f58105067e0c640ba8e0923e639ca18cc19d03d60cfc0cd80bd00d2012c18c8e731c4e44e418d81db045a39d471c80a303321d5c6ee887b0cfa19cc3b487e7015e02a433f919f03fa08046e080410126023c202813f07ea07a40984319817a4d240cd8069009606740f5822f01461d644348789067e0c6471e853d0be60edc1e383af068638ea18cc24b063619f42eb8318867f066c05e8069009602c405b845508a638247158e730472076c05187550eb221e443487a30f120cfc2eb86750cfe467c13781fd260a07dc15091a51c790cfe715804b23fe0c620f5c19b017a3944229831b1cf906760cd80bd0d6a1abc38987150722067434c81eb230209dc301874d246a38820f5c19b0e261c540ce8699017a07ac9578e7d067e05d48e5433f833a07ac95791ed017a066c38987150d3239f419f83c100d2012c05187550eae21e443d87f70fce0e947408e390d0a219c48f846925fe39d21d2c19d03d64abc8f680690096028c3ab887b0f2e1da43aa88790e8a02f40cd87130e2a1a6473e83c11c860b6c00641eb83361c4c38a819d0d320cfc05e8069009647dc0f580a302ea3a043a68e4c83d747dc38987150d320f043aa875910f221a43a287d90f120e940f5874d096e04140258e3303b6015c00281c7173b0a8408841eb87221abc35a86031c4248d472e419d867e0f0405e819d04a219e433e819f8c1a31fa0cec19b067e1cdc082819d02ea38242c38585096e16240cf419d8782066c03481050096067497780a30eaa1d5c3ac887910f621a43a287690fb21e240f587df05b6389c0ed91a500ae0a84003936307311f7e05e8069009604cc0018bcc83d701a4025819b25de028c3ac88690fb21d5c43d876903ca02f408292b10fbd06760cd81eb033a14cc1168e26833b07ac19f83c100d2012c051853d26aa092c97b819c8a7b01a402580a30eb221a43c4875710f61da43aa88790f461d1405e8e1f1c72076c98080570bae000c00286730266) (q (ReplayFast.packedGroup 6 0x27409e804b04d209dc91691ff0e720f046fb426984d6026404e813d020a09442278311062a19e418b82a10cfe09a204dd1a3040609ac04c809d027a0034082804b1bce37ac0ed809b00e644fc12481fb03fa0c4418a81972375026e0ed800d1bea09ac04c809d027a04142c58de904a20c4418a8317054209a404d867f0f1619e433a882308a6175c3ee8df7242e37ca135d1a3020a04f4965839723460a8c1019139027a003402586b50d5e379c6f98deb03b608b413582770c06111c2f19297114e4912151d1a3027a0a8c0828397849a0c54159800d1bd90a8e96582a3234604f40828229062200346f3822d24da37aa151d1a3040600346f58df51bce0a8c21b8df68547076c0068df500da04f4082804b014649143ac858b1bd221a41288789245e0c52101c13d001a04141218311064e49da09ec00d027a49ea0cdc435087e1804739413d827a0034082804b033601d489c8203255e07ac15183970132027c0ce844d0b0e17641ff84b7066a0d1420291a3099e37ac6f98dfd25d20e646fb87d5220a0fd21cbd139001a0e5c29e43f587820e963428468872f0034082804b234637ac8ee8dfd018e111c05187550eb21d7443c886910461fdc3ec8853072e17640128335068a37c41de935a872f00346fe84471bd6031c3898715089a37dc34c8dfb1b8e1d32151c44f0e6d080e0cd9139027a0034082804b0406026404f819d089a161c2ec84b7066a0d148d184cf1be237ac6f98de725d200bc0ed839700ad080e0cd9139001a14f409e819b234614cc13583e7001a012c6fe8deb1bce48b422380c703b64a5c10185d9068a37c41de93010e7200240e44203801a37f422383e7245a379c89c86af0d6a180c22682031bee0fd448e426ba2720034082804b089e4d542ec8025068a45f46f88deb1be6379c8ee802f077a031c0ed80570e8a21e43aa80a3087237da0cdc19b074a0a8c0cd813d23ee468c00681051bfa162c6f58df51be6379c036844304d648740ce426b818e012c05187550eb21d6c43c886910a21d143d187891042076c0638073001a11e401181f903fa09ac3428df688f30034082921d1bf6012c085810d054212dc26981c70af237e4002850b00ad0a8e0cd82a3074b4abc8d1858a8637394c71a862b1cb90a8e09e819b23460e4435786b50c0600346fe8de70bc600342ef8dea840701cc006804b016e07ec0cb91ad0392067439c83c10a71066e0cd87370406066c09e91a30a6600340828df51be6379c8f9800d1be60c6c6f48199252a1894316806d1bd6076c0638d7900961bf40ce8dfb23d246b40518ddd0eb219cc434867f0f12467c8d281ff03d21b4c1518be30a6e14c48774203a346066c0068df50e6e0cf421f813d001a37ac11780c7020a379c0ed8203049637a40cc83a50b0e11e42678df888f304142c285890b0e12dc006804b07860e643408df6874b00346f381db0406092c6f48199087e01b411780c7252a012c0ce80a3235a1d542eb88790ce61e8c3fb867f04d637dc0f483c108d20fac5f14203867a003494a867d0cf218346fb83c104060fac52f419b827a468c0cd42d18bea07520f5d2ef232638d20cdc00d08aa06749658453086a02dc0258deb1bea37dc6fd8df3045e01b405e83c10146175c3aa867510f219fc3fb92dd1bc904f6006927b0336041438b871505a204f49578241074a162c03a83ff08064e041f4413d85a2003408281eb0c4601d489c84031be6009409e42a58cb62a9a0f5c19b23ee0b440068105009607ac2c384b70c460f9c03a83ff080610140138025066a0d148be8df11bfa379c916802f077a111c1cf87d50fae1f7443c887b10461f3c399878b06ce0d9494c800d252a18e42d78d7900961bf48ee8de90332490c00982a5054611e491246238336468c956858a83d71abc0cd86b50722180c8fb82d1001a0414025819d03d60f9c03a8403004a0cd41a2917d1be237f491683bd088e0e6c49b87d910d21d6496580a283d707ac0cd800d033a47dc8d180c90722483c0068dfd1bce37d42f180bc874b1c5c1d2458b801a4cca29cc0b70162003494a810524c611346fb8e97027a18ac01181fb1c810b4616881eb801a07aa168c2d10336468c00692951be637f489c92ad24b50b460cd91a305a10b5e72385e31c3d0b461e080c9086a02ac05b800d252a012c37e8d791bfa08f429c92af23ba37a492d86290c4611340ce8dfb01461d543ac875b10f221a442887f70fb21eec4108d7b1afe15dc2bd82d105ae162c313c4bd097643ba29cc00d1bfa0e4494a86b50d5e180c6f385e3255a496c2268d3b07eb00346fe8de70bc60e4435786b50c0608f406484350096067422b8dfb126e028c3aa875910f221a43fb87d90a71066e3138245256e00341fa819b03d50fd600684530a79066e006844f07ea468c3c292af001a11540ce8435015602c4965824504aa37a411a819b017a1014203840b0bae37c46d986750086024c13c92f08f0b003422783f5001a11540ce8435016209140828795027a008c0fd8785046a1f7e11c8e1e8f0b4b2c12287848f2b003422a819d086a4b2c1228de704721e168ce80bc8c4f003493d43a580e204e409e80dd074a02e229ed1a31be50fd68d18df4874b034c0b5439787320c3e8e6874483d7468c6fb419d82f2468c6fd419b80da0f0402580bd0146) (ReplayFast.packedGroup 6 0x368c05a80b30cf219f405387130662384429e84788b1701840c1833e8a7b00dc29b45399bfe48f46db45378c1a0172030c00300c214c671f82db1ca61c4c1988e11063a2ea223cce3f1ca61c549ac4403801a080c6cc43ff832a26c44d4878107da4a7a1efc75b01450cfe3898003066204f410182a38e2e1c54113816705460b6c19f83df0a76386c91e8dc887bf2e6c562831d040236d219fce071b7a39640a1853b13290a8e71a8db91c0239140a1831d0a7626a209ec00d1b2e36646c9858305b60cfa030c2a31c3e0b6c0018e21027a1c5c389833100c237fc0688037063a2e6c29d83df1c610fd621b923880b70edc02d42a3800604f429987170e260cc403080d1006e0a8c1efc455072f16142c385a90a2e016a151c04d02ea01a40f882db03320c643ab887b0f2e07b40fe82a286330c0c72a8e151d3e032c9334303886e028c06780cd1c0d0a8e01b80d100de1c5c35787150d6e48540498165242610a406d83df07ae463a0f8c7130e2e169471a8e011c8a390418e853b0b2630ba030c71300060cc438b8715085e059c0308715044e1c5c38985a505460b6c0f8853b132a2ee45eb8b9b158a01e40c78db485471c4c38b85a51c6a36e47008e451c82102c18e8593181904f60068d9705b61c5c389813d00c3115404e40038006003404d8d8e8007000c03082a285af39e473a87170e2a370421781670816050c4e942a3801a367410bc0a72319026e01d913c80c301840068da3000602cc0568183042e0b6c04d8e3e842f475c74c4127801a1c5c2c18da91b264d246cb821702ce02867418d8a80c34ab4001818300c20e44050812705b604f405391b0824f1c4c38b85a51c8238046ef8e671c8902860c1871707221c54217816701420b6c09381f19b92386c74f81430816264a09ec7130e2e169400685831b5236946c9859317ad049e29d8be281431c4c38b85a51c8238046dc8ddf1c8a164c6574061800602d495c80611cea3a04050862b255a38e2050c6af1c4e02d495c8e811ce6178c0068d9d0d6a180c38b80a117e204a4504928302c901863578003016a4ae435a860300c23a6c9198e970e2e1c4c0c18e110b4a3a642c98d4e80c3000c05a92b9016602b40c1812700c2026c09e8e4482630f6c02e409b83f6035404d41278d5e1ad4301800d1b2a36ac6d085832469000e95680028137006402c40038d6a1abc001809b266605d47048e751c4e38e4740921d0c56180c73980a10bc604ac5f8409b813637bc093819c8137049c7044099a67238ca001c09901364ccc0018131243a0e440f88e7526163a0431582779cfe382c38b87130b4a39e42c98d2c83e348741c8933305b607c499c91d723d507c690e839126524d22098c6af0d6a180c16b80d5026239d47138e731d02474c2f1862b17e204a4504921100b104c616d8e890e2e1c4c030809d8b0a37842c3406185b64c4c1358ea68007026404d82d7086a02ac04e91dd0d6a1abc37e83030ad648749028603000639d46c38e2d1d1a0a8c74d82db0bc6028c5ed87570eb221ec43481f10fb201841cd40038d5e026c35a91dd01320b5c181921d0c0648142b58435015602740018e271ce609dc740833d0bc6028c315875901422fc443481290fb228241cd83b72425000e902843501560b6c18c800317ba18ac70e80cd01461d5c43d87690f2e4d1c0984319839a48a2001c2db240a4ce421a80ab1c6638740cc80cd01461d5c43d87690f2e07b40f981fd07d6465c096800301b2486c6f18dcb007e48fa181c3031cea4dcc74c43038e261c5c2d283031cfe4ce475343038a76176c9a48e0b1d02164c3158d2c85af003435a86af1b2a36746d18dab05b618ac5ee8583243a180c1818da08137027416b8df71bca033404d92b885af4ae404c809d08aa026c13b82a304d6386c066874685473a5c0668e1084ef39e40668e0a84d714ec9a44269801a364c0668da4827b1ad43578e3d0c060b5c99140999c7e04f472384431c3e01340068d9701aa37a404e91dd1c02026413480a3017e46c46dc42699c8e110c70f804d0eb221a43ec8269243a161c71e84b7067a0b5c1cf42699c8e110c722853b267d02667008e3f1c8e110c70f804d013a026405180cd1c81026672384431c3e01340068d9701aa1d6443487d90132483419e82d71c820e6c1db83b91c76018e01e806281331d6c42888210eae21ec3b484431c7214ec04c857a827b4ae471f8e41086e387c026800d1b2e02748ee845508a604f405180c31b72080e01b923e827b38fc71e833d1bd2391429d8437001a365c8ee875710f61f9c1f88407081638ec6dc803d247d027604e82350466389a04ec7df1c71026e229920508aa10d48ee80a30eae1d643ad887b10d221443b487890f76026c04e80ab020b091495d409d88aa02ac006809d0542041409e8d8e820b02ac00681051b3a04f602c801702150416055800d0216005c6ea80590b05027618b8453240a041497e809d1bcd041622992051c4e02761228199233a073a030c3b700c1026e3ad885110421d5c43d8769086a38e471f8de91c823914700853b0b2615d404cc4b7220d0036082813d263a468c04d8075040609ac04c809d027a00340828de71bd609a46f4824906220c540fd83170542009c18c840284d3080c0068deb1bce076c04d91391be60f9c135809f0132))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0e44487108d03221c388462d90fe1c42314c87d0e21189e44287108c47220c388460190c21ab2009c7350025177e39980128bb71cbc009458b809a36fa135c16f04d5160e38092a88aeb15948ae453d8db245d229cc073228914de024910a812f01bc04b409380de024a1fec07507f9100603a840083f701cc0fd41f580e607d20fbc07303ed07e603981f8812301bc048408f80de023a04ac06f012904de0388136827701c409d40a387ce028a0cec175033914d600688988a670d2c89145318076443223cc00d1b5510260068da8880700346d343ff801a36921fac00d1b450fbe0068da087db00346cf4397801a366219fc00d1b2d0c6e0068d94863300346c94303801a363216bc00d1b150a8e0068d8e84ef00346ce426b80d203640a0812c84a7217c3cf41f18e5643820f5c72b21c5079632a84288337174c1c4419190461ef2051c1270146035435c91d9053d04f63df87ea824f0184051ce0d0007468c00140a1804a0e32030c00d1b35000e00192af00c24ccc127800d249e363a04ec1a1049e0b42030c0a11cea000c9578e3923ba02740308e810c56382c0068d9d04060b5a030c19b1c1605bc72680cb255e07ac0308e73009e028c3ad885110421d5c43d87e7067a38e46c187130e2e1bf473c873708aa169473f853b0b2609dc1f88bd70aea1894316840905aa0b7431340a18e2602741988003255e02847298e111c7e0c7497240c1834206fa050c003013a1c4c1988127255e02840c882db018204f402c87170e26029c05585870b0a16a428b805e83231c4c38a86990a7238d209ec1f104d60b6c72c8e1b063a0642060c7170e2a00e401b9211007a3744218899513360fac4c940a180060184127809d0e260cc40938175255e07ac8ee87370156115415181f1014200dc18c87570eb221ec43487690f2e1f641f7885d255e018405085d700b603041cd8e931d1e383c29d8dd8824f4abc0068d99027a4be423c409d813a003404d8d9c813b049c001809d01364abc0068dab2672365a04ec09d0006090422a92b6818310fc341409d8182027473a40c18182049e006809b1b45030604d812681431c4c38b85a5009e38f47498e8f1c1e0b6c2c988ce80c3114c300400380c237d40018def0a6637ac38983311bca0c7406080a11bfa37ac38987150d320c0c6fb40a19bde379c93880a107da4caa050c0cb02e2013403680a30eb221a43ec80a1019605c402680a30eb621443dd875510f21e8c18e92e723c207f40f28de903db01cc87641e5801a363c93881e904020c045d28db3038a034429e8ba08143115433f86790ce602cc2eb85f30b0e02846f940c1800601846f78713066237ac6f2831d1bf637940068d8f1bea49c438b87130e2a37dc2d28593185e0fac6068203085d018603080031cea01a4705816f018249940f28e4d1c16389c740871306621c5434c8e790d0a07b403991a7016602dc74241ed8196013411680a30eae21ec3cb8e39033218ac0f78c4d1541079673a8e7f0a7639fc7408e0b1c9a1c5c38987150d3239e42d285930d0a34ba060c0c10139073601d805c818311540068d9d1d0a02cc053867d0cf200ec29b40a1896e47e204ece0b1cfe14ec38987170a6a39e204ccd410cb634ea030c061000614cc3898331013202747168e531c22013418e80cb0182060c74c409d8132060c38980030662018419f80a11c42381c0f28e59009a02720c8cb9b174614ec3158ea681331c4c001833100c214cc00687170132368c7168e531c22013418e80cb0a62030474c81cd1c221c5c6e281670b150306708817500d24b540518c3517521d5409488790ef606542c98e9681331c4c001833100c202640c880a1018207b400682031b2507b6299831d03da38cc38987150d320c0c71741ed8e2e1c4c0f681cd02ea01a4065804d0886028c3ac88690fb20c7400682530b0e12dc90e91fb1b41094e039800d016e07dc0fe91e283db003438b87131b56073601b80d1072e01cc6c440c18ad614cc0ba80690e2e059c6eb80b70b0a161c2c484b7039a37fc70e92d11b6a013406080a30eb221a490e87d923f6383a0e6c17500d20c7406581cd1b6e050c44683fe839b05d4034804d07fe050c6e5844301461d649138869067a178c3ec839e81431c4c001833100c20284101800d1b26160c99540a18e260cc438b81671bae02a4050831d11ca0732050c71702ce028470d932f23b237420e6c31d039a110c04e858b1b9107367538dcb0a76050c4d440a1801a364c0508da883231c4c19885331c42381c0f28e5d009a027472c8403009a05d40348dbd017e028c3ac88690fb2375c05b8587096e48748fe409d8a6605d4034853b186a064c0c8857701464a1c41040998e26000c19880610a6605d4034871504a60c6c19f8479013a01bc06880b908a21a64902853905b607341fa875710f61e5c0f68199013107b6068803700de1c5c38a81ed03fa024c88584288a73391c7008e41063a0c0e3428c54813b000c030871306620c6c38b8715044e059c2ed853900060184389833106361c5c0b385db067e02740cc804d05b614cc0ba806908a2177c43d8757060607360e68e8e8bbf0b6c0348797267207b41008dca8bb7380497a8db88b17050c4db4479801a36ac6cb8d930c560b6c6be431b86364ac45fc4061a696000c030858b001a) (q (ReplayFast.packedGroup 6 0x3d5600e80ad02153a9e0a581411ea93a9605780a505053a8e39f86269b9337243114ea19bf2124a74fc8350c5a1a942e34e9b90ee1ba274ccf9f02963d3274bc14102863cda74ac1471ec929ee12381a903a9296e120885c836329ec534835d14b506be0d781b10d813a4e86684f30ada3a3e40b88270b313a36035822b24f92f361a18bcc9d17178c1ce4e8980da11043dc4e85847205e469c4e838b1e15e2740c407081e3e3273fd08b078e427273ec453076539e60128e3521a2040a73ac63f1c3d39ce2e58e6fa1d21ba2735c48309ba0d3c3604e67874200a2732c5610a2211f48ac4e638b5e171272cc049119d395620584071e71394e3618e51a1ae0bb49464e4f85da098487e46a38d120abe39f8872854f0a9c35182ae9c8f14ec1f8479b8e6a1e6a722c24304fd390e12183129c831e243404e3d8c5619a271dc073049202e271cc24d03a503a6074917c9c6f01240144e358b7a38ce36f86c09c6305ec07181129c5f132c716c451076538062258e008447088c143c0d301250a0614380a9050138ae2b3808d02d5389e12183149c4311548814e1f8b5a171a70ec47309d2125270dc5ad24493866392871e9c2b1c8c708c55d0e3d383e2ae84ac9c17037409b4e098d5e1c7a703c4550cf538061a583ae9bff1ef4423438f8e421c7a1c2c38500360e3a6fcc7810d0137de391871e9be315242cc4d9f8c72367a6f7c805106a171435484929bdb1c2c387806700d636ca6f5c37f096537961bd8de388fa12c26f0c37b0969377e39585a09bbb1c9c2d44ddb88fa12ba6e5cdcb09293766393871e9baf1cac1974dd58eba1a026e7c8270b2d372e3c088750dcd372640384949b8f09241884dc18d5a1fe26dfc7290e3d36f60c9859c9b731184320841681fb03f42594db78b7616e40144da18aaa368213dc4ff09260d5c219427384e609ea6cdc54b1b3536d694583209b6709841074dab8f5e1dc26d4c5470e3d369e94686e69b4b1d5c40d4d9f80da01ac6cf4da390de211a6d0c06900ce0bbc0c781569b3f16bc3194d9d8e561c7a6cdc4750a89002602687dd241246cc69c8009039136662b3914b0172365e037816687a70d0c1e983ac9b2b010c0484d939a5617641a291129b1f48c43eb430f87360c3c02b4301845e0c7493e8191060136362b0816a9b173e6c2f18f929b1300dc0484d8782f604e26c2c6550861360e02481bf004e03fc1c645a7815602a433c45a38b4e1c6c2d1453781aa14da6bfc17b021535f60df828f053d22361a184df111935ee0618033081e01fa2ffc03b07c601722fec5fd0bfe1b026bcc5c10d8134f62b2871e9a6f080c0b14d2f85620aec657c34f069a1b0263dd2bd073131360358235238d2fce2af842897e315940b34bdf88fa12b25eec3290e3d2f6e1418729065d2f5e22883b4979b0f541d74bb988761ee25cdc18101712b160c1810a95171f0418f4a5f848a09fa51cc2450d260a0a504c64d0e3d27162b1871e9133061444c49938a2611f48bb491f8b2a119a48ec3370731239608680250759233e1a3838a914f155c341485f88aa217a161c2c3057a1b0244cc2512235223622883ac911706142c348898b9a1b02443c67f0c352216207807c91070f8402f48818ac612ba43fc5f3076921f605480a7062121ee112871e90f30b1c18a4871804e0e22432c7b90ebe1d1495e886490d317340df4867834a06fa432c057000e0e62430c7b926cd217e128867a90ab1dec0ca485386860ed2428c4db22591d263a48056909b114c424c343075d210e19b839a90831e5c341483f8c7e18b241cc34307aa0e2a41bc7f708cd20be89285c4905b1a0c3cb8320868f0d241a386c0904705dc3dc482187b60732400c8010219207623a835b0925204e26983d90765202e37c861e90031b8416247f5809a46b23f9c04d1cc91fbe05f921a817b10fc05e4739809e1ce23f5c06b25551f9e06492de8fcb10ec96e47e3845e4b9a3f0c06d26611f7e03688668fb3013c92147d588724dba398d1810e61015e02580568c671bfc31946318dfe18c2317c6ff0c5d150e38085428a7f1c0429f45c98d8a1722096c0690259071e02681c680ff019c03f41ef80d607ba097c069025d04ce03481328737013c1cd407b80ce01ea1f9c06d07e50e660278398873f013c1cf439d809e0e720e5c04d0395073e02681ce839301340e443f180da0fc203ec06700f9020603380808fa3118486544998d8e126224bc6c7092d1256363849483e701ac0f943f780da0fda374c6c30dd1151638085448a831c042a042e58e060b92171c70305c50b8638182e08ddb1b0c37644938d8e124a3e6d0d521a5172e36285ca8b8b1b142e245c78d8a171a3e5c87110c91efe43888128f5721c43d547bd90e220da316c8810c591eee44087ee8f3b22043ce477391021dca009c86900251d8643487608f7321e493045db90f2176a3d0c87910991e7e43c87e48f2f1f343e547958f9a1ee23c9c7cd0f411e2e3e687928ef31f343bc47678f9a1d9a3c4c82f10591e16417881c8f0320bc4054777905e1fd23b4c82f0fc51d7641787768eb7217c424475990be21023abc85f0fe51d5642f87e08e9b217c41c4601911618023a3c88b10851cde445883e8e6b1efc42a47338f7e2002397c82310a51c4642888208dfb21443c045df90f6177a356c87b0fa1) (ReplayFast.packedGroup 6 0x33f23e5c7cb108e18ca997c4fd09d231ca996c37908654cae6da90d6a65309e49695327831e3902992c63f0d054c8e43686e6a64313c466e531d89fa13fc2748c74a5bf13cc6d3474981921d228fec56123f9480e2869202989b05d46264e85809a3a12741c43b1d0502f606480bc9ff318e47fc516b85d645aa93dc04d24f5442e2a5910aa41f05dc90751eb8c7247aa745c4471d15221606188848fd708d43f547e5819a1f923f1c0cb0fc51f8622187e08fbf10fc3ef47d9846e1f628c8c55d23214b4602492dea49f10dc968524382fe4b32919c17f026d3b7e0188edea3a7159c92751218e52490a70ec6391cc537f607192329beb18dc8e94df38aa238726bfc0e31afd37a600691209bcf01a40368df5227237cc0358de9255e379c9aa8dfd0d6a1abc98e531f8276009409c80b50bb205f400150f98d8643e2075c17f01d54676391919c843b108c10e931f0126006400d81f5016e0ff2187c5e3061d4c7e05480ab03ea009c1fe531d8bc6180c49b531b88a2132c1e9531988c2165a3a0c74121b54c5628e85a0a62721bc37448fb8a46147c47d836311dd4c4628f86faa61f144c256530da3a6211442c8688a617191c70f530984820762983c647260b077c70f9303906a1e3a97fc1a103ad4bf63dc800b07314be631f85c49b47368c37352f78d56124a39cc68d055e1bb233bc44f049619da187c30f0e714bd622a81850b09481e0cc9206a5e727bc1758bd4939b152c4e64ff986c6398a7f1cfe31ff2190431f8cc09ff33f8c6ae864519953f8e31b863b0c72330a7adcb0d0c8633fa4e6c5590aae27327abcf5b1ff13a567ab8e951fc54bc62ae84aea5df1b8436f83b0a5d3323c32d8c9294b30d8c1b08a58a5cf323c1ae8cc8a5cb18fc2e592e3a35a1a226c4c0d11b114b8601c9114a5bf085496ec5d325b7068c0df52d980aa2aa28b5c54f22d54b5e360834725ab16fc01452d38e521a62968c339080e0fc290dc5f3243514e60d4853881d703ac8be52cd889a1612965c0e3235d4b262b0872724dd4b1e06d82b1021519d60c083128ce719cc05b8674a587010c0474dc1878a103c01980c308720cdc6e0922d0fae482435687fb06ca14042334dc1878a103c01980c309de13d41b28dc108cd4aee27784f509f633ba95bc0d50bfd4ac60e6805f0156006c1d652ab8c8a17128fbc6cb0b5a47dc37452a98c8a43aa914c5e324514a8e2b3816aa53f158c2594f2787723c9a94cc54b08ea124a947c86d0a9611d494752978c7e1a1a94ac6f90c411cf639e86ec9c8339042ce4e8da5461e64746528f900a124a7abc14b02823d5a944c65121e9414e851909b0c56414a943c26105da0c9293fd23100f53b7e0a58edea4f701ac0cc85de9dbf02fc03e4edd9db63b7c1dc8edc9dd33ba477383b91dd543de87b856709651cee43986ec88d71cec235527783d20b7a939c3bd211549c60cc87f4a4df193c38f526d8ba21882933c64f0c4149962ec81269e473c8c2068eb6a4c7152c8835261a01e0f04805501da03a0f0480f525b8dce180443552598b5e18e42e347ef80d21fba92bc5ad0b893f7e2b18dda9ebf0ef48444f519ea23f7c0a38f5e9ea3052c0a08f509bd711f42b18deaa49f19540468432a49b15949844ecb9d5a3aec75481431d713ab69268ead028e3b2a926c14b02823aaa925d0851dfd491e2a88598861f0044002830ea48b191c2e5524384f20cca920c3611df942161e083c7210948fe3a291cd073148f6329871ea47711cc249523984ca0c9291ac21504fd1ce639c81c88f831f04190523382f648be269810ca45b0cdc1dd8398a45308ec0e4474988ce1d243fd5205806e48128d4c03d2351489e00d8021004e489686884b08fd31f4c3f4521da2520eba90dc453075d485605580a90cf9484e1a283fca42345cc0e9520f8a7604ca906c3530d81481e11981cea40b034402e5203832647fe6da86eca3fb059c6c680dd22f947ee313875b0c5d47e60ea801f017147de43688350b89205640a8156a3e711f48f8c6e10d81479632291e4a3df00e402f51ed88fe0e228f5c3611cc547a62b085a4a3cb0d742e251e386c237ba246c6a9091a17128efc71d23bb059c0b2803f0125475e20a87771075106e31387570835475637084e4a3a7196c2d9862ea397195404682268143005c05051c78c8e0bb412e8212a3773b8c81783bd206146c60dd8618a35b1ef442d51a7901e1302876c55901e243b28d2c0ed092943be2d686c521dd468628d8f64a33f1afc14f519d8a323d928ccc7810925465e325871ea32b159c21751939f523e740a18f34a3231474256518f8b5e1b3c875518190da1ba28bac06f00e609e47cd515d80de01c40b151598e3a089a5f8c06f00e22fc288bc06f00e2445a8a2c55d0a22376a898c07500de10ba891c6c3251d446e05780ad00ea0c5400151178ac2059a886c3eb0a7d442e280910788ea1252882c6d5055543b623984ef0929435600e80150205434e38e8166a19717ac3604fdb8c4e1cfc3434f9b8c9e089a74ccf9b119524be11380af125d24ee2d785c6925f0294142474385561d0c374492d925a18fc31c893a925b24b431b892e9d2f3a5c74c4f938d9e3e4a7adcfcd028e3e4274bce971f56051c7ad4f9f8f621ea27cdc2f511d13a6674c8fda9f270aac37387438e8621da7b2c6d90df5))) (q (ReplayFast.packedGroup 6 0x4feaa4dc6dd0d824b562de92d4a93319341ba8428a92f4f7c01454958d9e5232a49c36f096552460248389291f009c0df47838e661e0aa46c5af0c7243aa39dc73b0b8d469e8d3886aa91718e4a3a54898a26376aa43c04910cd52163679474a907193421954818f3a1f0aa3fc4830b7a4f22a3ec36326f63fe2a3dc4831c6951e694984668f3f4d5c94c474b8f3e1d2a39dc74d0e7551cea3986ec9d1b08ac74654778c8e18e458654758dce51ce436893b906a24eaa38c2cf053d4fa636a93e8a8df148463f546d8f024a629f4d3e90a81432641e878b219151ae9ab8e1ca8d301540f152e38c720994971893aa8cf34c42a58cf0a8cb02249515463853a05aaa30c0750171517e3de8e74a847508c6ab545d8aa21524674545b8ed220eaa2cc5151bb5515e20392aaa8ab159ca25545386c2329a747c54909ea3a3c8665451808a0302a27c261289b0bb4a0c4d5d9aba18dc31e86391661512e326838e8c6316bc3184e638dfe4494731544980aa04842ce88318ece20c2a23d30303c546b68d6868c967b099459e54458b661b4c32d81c50bcd4fa69f484c0a887113c90685d8a883125c9ab8e62a7230fac20a538fa71e4e429b7c6c526dd50fe1b1929926ae172a9dcc363277150f622f841498c7142c27a8c6298e314142778c70a877120c87d543984ca1ce2a1bc0e7021d373e1328ad28a7f15246e7853ea7330bb40c993990d0550d62268d2aa867097c3445431878e078aa17c4830d8150b686b8b8aa857097c39c5429859245a2a13d1550a81509623d856d2291426e22e909aa7530d6c9d4485784c21a2239bc73710ad508e32d8d4ea8431c64199541f889a0ff2a0ec6ff0c59506e0928164a7fb068c9fe45db8bb61f3c1b3541983260c92a0bc47507d613f41ad845d092610543ab8808a82b11d486f54138aa6152464e4e338b6e38ca9f8c6ff27e12beea09863b0c7a2beaa09ccbb0c922c9a7adcf5b0c6e18f45875411a2721392a07ccf10a1231ba9a1c50d19e14c7612e831e89ef13dc98e9343281d200e2a5880289ef13dca09941089ef336467784f718cd504e276850318e1504664184eb1a31503e66f84f118d9503636786cb1721502e22e939aa813174438f540781a60a0a688c4f51a21501627d850f18e142dea0290b70b2a406aa02c5910b1e405aa01d019216a164c85c5401816e02ac14153ffa6c234aa69fc7010dfe34fa9fec23f03e94fee314915521bd4fe69fc863b0c7a2c1a9fccb410c92333a9f7d3ef0c7a18dc5a2539b8ada373c8664ccb999618ec31e86371605426e285939a967f2cfc31d863d16092cfe59f86491999423631e863715753e2e84d908d081a3e2a90ec64b071d16ee2dd85b724394fde31b863d16514fd623e851509594fce0928544a7e31c046a053ef9ae6190c5a053eb8aa215246724ccba7d6332c3248b3ca7db0d1420053eb8c82190c580535b88fa4d6a9f4c7bf103135766ae86430c7e2cba9f3c6cf172535766ae864716794f9601f808ea7c715542a489f49407280c3238976a7c311ec29f535b8a2a4d6a9efc6df0b7e1b029eec05502454f5e35d86b127ad4f6e28490e90b8d4f662a48958935326a42a489aaa7af074430153d58d86369a9e9c35709654f461ab8e6ea1d343a437353cf808e0e229e6c6cf25514f2e3658cc8a7931b7436053c78c7218f44ba53a58c724e928b2c75d22c932e665c85530aaa273a9e2c55b12b532e665c855b13f54f0e9e18cbf0ab628029e1c5530aaa275a9e0cd490aa6331a9dfc049008a12ca9decce90a9a329a994c63b0c72327a671c64f2651277667185490a9e2772671cce30aaa276a737c6391cde398a9ddc6470c594ee67319199a33220ea4f8c55913e145be2b3916ea6d74dac37353b7a71a34aa9dac54b0aa234b29d9c64506c63a824f8c54b0aa227c29d8c54b0aae32da9d7c7bd0f894eb6024838aa7571b2c6d353a988ea3a829d3c3631bdd4e9631e8adea747157c2d0537ba6f620ea9d0c5570c4d4e7e39b886aa73b16b436590eaa737064c72053998f2e4a6a750c6c71d414e5e406876702454e56406876702394e4e0208096a41b0d449064c878c16185c643538f8c724e3a9c6c0b701564e329c8d3910c8e19145805391965e1924660538f8c7a18ec57e538d84fe4dda9c5c44f0c054e2603c86810eee10629c3c04101214e160c7882ca70318ec31c8cb8a6ff18ec31c8cc4a6fb18ec31c89cea6f71e0424c537986a617029bbc44f0d314dd632291f69bf337e424c5373a16a42bc1dc90a8a6e311d48c0536f8dfe16bc31c9146a6db094434c51fb8dfe16bc31c91faa6d721b440b90cca6d31b743015367831a26b29b2c0b5062545068a086e681fb158c1c080fca6570bd49955361816a042a96fc6cd25bd4d7e011802503f602dc2ec5355816602d49aa4dcf902e373a13dc4ff04f61bb29aec12502cd09ee2b3886d100a09ea8c0c6ff0b661b2c4319180a6b71b642725359892e4d5e3c0883aa1e343c46cd535583f6009c2ec4da38d96368c6fa53538f1216729a8c44f0cf14d3e316934d90da1bb29a4c4631c814d1e42288590d0d4d1602c83e4a68713cc2848c62a6831214360480388ea366c4018492a67f37bc4364e7f9cfe3c0a99ec639186d4cee2cd8825a2aa209299cc0f10dd54cde39385a4a667450437653318cb6) (q (ReplayFast.packedGroup 6 0x207407f808502d5547e24090faaa3b0dcc23f84b2a6831b749a0551b80e200a27c4d05120c208047c4508b903a021432585d30a5e10cc0b5829d23de422aa09c075282554262a8859ca63b0294057827ea53b4a740b352ed816e4bb2947c03d00bd20762b08565281e159c2b085650a8e4c7430291e70dda21b440286c327e2159c2b28547251e4fe440e82e7269d54060bd810ca9f709740f154eb8c0a296a8e1c0b32385528e1738ad09c8b21f47224a5fa42a297a976c0ab04fd479e042872923ce158497651e7810a528c394856525d944fe89f91e704020cfa442c0331109528e04294a30e524bb2a71c1a303f14bb60b3816b24a64bb2a51d40f0ace0214a5194e2a9d3015478c54e38a5e06f402f85d321173e2484e908b1cfe103c63054a3853a0b1ca1dcd7f02c550c63498332a82f059c0b5807121ba037492980470006504e1a28028a63b341c98e8d58a75708241289236810b192c03780850e52504c9d58dd923d24404295857f0afa453ca4e833125a60b1c1288314a827192c2b280ff0e3e1adc2e984b2a757021490281bb00821ca432593ab0e3e0c64297840300c21ca4325871f053a045c18153ab8e5201bc2b380930152029c05580d3293a21e41985371991e0714533531d9aea326466a94171a8947c612481faa2f718ac0f7481d97962f8c5db881d17814376013802322fa46f405a90778bb2000a042c64b0ba602142b280ff096612d435b847d1bb214b2839c2c503020432813cb4d2a0e50ea6d3c2ed26392396781906103b640da042d2050c9602146ec88e517530a7403048e58ac2468c0b244e3814e528a20dc24d03a90826128867c826b11441d74125826a0592042c06f09c643ec20d81bb0ba6181432585cd00de0104a8193f128ce503c5d480850ace10a41f38e010bb2447c05b80b5089e09fc18882090d321c4c29290dd0d821b240924525aa122d1a092d40f11ca0494a338525169a369c9b84ff597fa0bd45cb441b8082138c0dd860500de01dc32584010126034c43e92150d32000c38d85cd21f603dc86e940f08364a3a401c6c3269d082607b940f28ce506c902807704121e3c43686ed168e35145548d071932200c12e943120e5082640b82091796366c5f14209902e1ec43ce82e705ca1aac2a28b2304122a325a6c28d23e1106e8139501169a356466a941329d6106a5a6c2ed281a3fd45a65027851a45a415d86c09feb1c0c9fc86ed27aa21b4a09879d165a354c0f4821089c7503c3259205037600942e985b90c0a138c2b3902708520d447fa50278d2e1c7c29784029feb4fc4a338ba9204e3fd25d4cae918a2308462b8ba918960ba431e86c72755409e186917b05851496292946711ca538c09282970d821b2481394fb1b4f0bb46d35027a04e42e418e90769feb159c472817b22f9369e9f886c30dd2369c436863d102e35046cd8d0091cb059414e852f29c5138e013801b004a481404980a9014e02ac069887d242a07548be8d2b0d32000c38d8165053a0a6c2978ff5195e138c472528fa9d24a3a839cef720de0ef48395261a4c23b5a7e2cfc51e060454808551985d20bb45d45515a1f6540ca8a55178dbe53e4360551581ee0a7aa89c2f517f154463248212aa1f0d0ca814e5183264a6a5a6c6c303fa4fe45fc8b4d17d61bfca098e50aa1b28cc52282f514ad50162869404841309741045467a8ba519aa85c0e70d8145ee389917b0d3154266ba81e917f9541e3709340a6e32b445a38b4116262c8c59d8abf05161b0c9b8550581ee00a2a81c28f052200a2a80cad1165a2d1c57493f90e060b9ca0986c3281a369aa7cc29329f153fe15886c0a9fb135426486c0a3031b0c8c054fb965a2c8c2b68b1ea9f30a5401454f7849e0752a7ad17b000553ce3508492883735d464c8d3f1a0e106c5fe54f1a0fa1654803509988ba16727fad09d213240dc83f90951e0642847fa823b0bc605d405e54ef997e0fac698441b8c761b1c173845d0835504e2a89412a82f18eca0b54ed8dc2121414a86c09bb315846ec540fa9ca141ca0754eb99320d6c68354e99816305c1ad8c20a9cf1afc16254e59932341c27e8d58a51f315c6258c21186a4a3c8b654e3a0fe418418e901098c714046315195811a4652a70c2e705c9537e2b08df681bf037c07086c09b0b159c6c254dd972a0bd45fd4d4d952607146a654db8d9a1b2c68f54d98ac23672a6bc50518fd4ef69d893bc99af141c66b54d58082024aa69c56109ce534639585a899bb141c66e4cd789f6335a1fcc3f92231364e21783f99b260fe488f54cf8a0e2c4aa66c5070a1e31aaa65c5af21d55326287850718dd337627d8cdc902311d42a58810a98b5324a6254c7a98e532628284ef18ed531e63784f919c1531666f84f918d9530e56284e4a9831b3c5ca51778ac20dd48bb847f27d21c64214911f0b450c4e05480a7062552fe1a183b0a97b16bc31754bb889e5182a5cc0ff28e152de367948aa96b1bfc68054b38ad611cc26054b186ae47daa57cce10d9a5232a56c5171bb951ae39185190b51509ea359298a7d315842d44811a84e18a236ac54b08e61b549f484c1024a20440b291a5900a4692a55c2cd065d52a671487f8a94f1584a52c7230a4616a2a51c0ab0b0d52862b284aea93f13ec68a52df8d864b7aa4ec729229e0cca9fdc6ff0a9a) (ReplayFast.packedGroup 6 0x47ee36291faab53195487a4e4f8c86393a7cdc06f00e63e6aad3c0af015a0c42ad2c47b0a813d460dd931c88b33d4422c53278aaa4c9aad1c4a907155686904839aab3f4af475e438f8c9e0e3aacec6ff0c76156c31650e9a1d238729f1c9e50aa227fa617c9f90aaa34c24d4c9a90aaa153c6174d2da7c627f42a78d2cab371bfc31b93d4ab330bc42aa862cab2f18fc344559581360cca739c63f1ce5072600881c8ab0b47343e74e638c72398a6dac6cf1b69124601a8490aa6707a4172552da6d20e9c31054e784ca539617a90fd8e060b9c87e53b781ca530a908c24d24214c6e06f8028a61f0b140c0950b23e60432105c2e9041546b66f7932290e30064438519b807e025a886c2ed063d41c60dd82809fbb117c3464fd1878e41c27dcc56306fe12b27d9d4e500513e9e8d685ca9f470714a994f5d8b2606523f4c33907e61fa41b34037806e4eda769d077068a000a768d1450aba1444767c04709593b1623d910c87271b3c37443039d8a0c0c1c94ecd8aca12ca763c47d261d3b160a58392975f1ac4a73430f888e0c3a5d5c1e917560fac5d74ebd82e203343af4eb9849607ea6e6c6d3038a54b24abc56309691dfe36385590c591df63be814702823d723becf4f02963f7222cc4591e751dee00d805c8ec33d047d381431f6511667d781431f450e4e7ac81411e950c0e0a38fd8855f0abc34641f5853a0cca0f3c55d0b5104b6010838881eb03d4395855d095216a207ac72b0aba16a409680bf2b0a0c0c01884890b120c5c0f3914500ce07d498d95012b124b1406b839302de06543bf876101e90e4e7698ecf1daa013c21c82b5056e3b4476681710472466a0fac72b0aba16920f3c115025b02fcac2914506061cac18b855d0b1216942d4851d2636565475e802d03ce06543be923100fa1cac2d285a9263601dc6c6802d03ce02fc18b8589032a1df4918807b00aa04b422c8fd10726255a0f3c16f1b9904b60fe840500961cac2d285a9263602fc03383170b1206543be877b23a21ee41149501258a3ae401180d7025a07d40f395931f713af62ae95850606451439585a90a3a56542d285891d8e4c6c7628439009e02fc03383172a024b1475c8023002e009406b816f032a1df43bd91d124621ee40968ebd010210140cd4ebd845207f40f38ebcab2b01dc6c689c8ab27113490942d183520b42ac8c3490711563e3728620ab1b17bc360558b8ba64a527ced31f05450c0e395855d0b52147428f830319325614395855d0b52169498d84a90a22050c0a58dcdaa023ae2181d58502961cac2ae85a909520c0c38f872b0aba16a42548511029605440a981431f3a3734395855d0b521444ac586cf0d9a0b1c5be558b8c6a1cac2ae85a909ce4f52ac1c0172b053736a808dcc9d733e8c7d283c11d710b8614582e09f3b54047ce4ebd83ea3af2ac4c1830221561e16082b706555616395855d007a16a428e805e9f7701ac0348f469f733eec2058fb8ab0700941c454038e4616a285bd0b7280556060d4824703a555fe06d9283021555f68c3803b01520162abdd54303b2039c059810aaa03038ca8055798222043c053801700b955de225834b076955d60609573851a0b1c022829e801300241cd800b00221fd2ab8d571188206344db55718326062c5005103848a3604881491f877e247aab7c04d055955b606d810eaad7093c0ec556983020442ab3c5072a5d37c62b68df0aacb10dc23455638aba1c9c98a44998ab203c424c556181fe45a2aafd39709315576588850116552c2628685071611556e2b18432aab30bcc0e082c4aaaf0b1c8b455558a9e554e175862caaa309e4aa7c72906615536361855b05de4d3a9a3d3470c5d504688f9410aa970124a09554985d639026afcd5f0c8a3332aa3c64d0caa0a021d2c0cf074955160ae8136a66b012c99a5543a2e6075aaa0c5fb179948b6222922caa7f10fc19e8398a467038c9194491866e0eec2488364aa7b031c02b553ba366073aa9cc5530c5954de84185e320f54c662a99318aa6b04a42c1553385160aa2892d12525550abe15786e8aa63191c39d552f8ab24f52a96c28b05ea0aa2749c5491d2536160468d84a94b157ca5254bd8c7252f2318c6390c6152662b194989cf31cac8f449dd93e22772216c0271cf10c060b88300885710b438e842aaa5700ec8b153bb8d8a4eea74fc6c51d3d54a62a68622aa4f062c3ba552180720172a8ac8350b9536d66da86e88eeb153c23a80f1092a1dd48b54d71aa2a35c43208cccaa2b18dc31d8cd08cf302cc05a86789b2f01c46cb443180de01d421854e5a9f2541aa17c2f5063d4ede0688092892f11d424b40858376021296fc55325bd4e36240917ca3cf10040014ff59fea315a89fc48306a9422e370942e9ddf485434c4d93837a5452042c605010920760b5816701ee546a1fac28d1c690216a90908b09ce2074042864b07ea4e343938d930b410fd684591e7010a192c1fa94e50e4e37640de93b700be000c16b8e45227e0e5a1fad08b23ce0214325938d0e4e376400681bd276e533402f94f500060fd416b94e308f23914315913f1ddd4e36a07908a841707a4105508b8c96422c39391e7010a549c889911906e24e342ec55278c96422c39391e7010a37649db800310fa39140e69525872e44fc16b552386fe10ca845d08b2a43)))) (q (q (ReplayFast.packedGroup 6 0x3d123bdcf3f0ef610ec0c18f42a45b10141fd477b842e1dec034817b1e551dee9168f2f2b161dea405c73308cd1dee33d8f3b03923d142f98f3f109e1dec9168f2f02da4c040ed8f331e6a15dc34983d91015213e0668f2c8ef7175c33d8f3b109e3aa41ed867b1e7602d4053877b075d213e2eb867b1e763cfc9168f2f009a05b405a95f9109e0ebc700833506863cf479c806d1caa00bc2bb8d3910c21f4c33f83671e6a170c94a55f9a45a3cbcac5c23903023cda427c84f0aed45ce5e68f38909f19ec1ec8f3a8cf73cfc9168f2f009a05b405a80b3087206040bd81831e6e3cac7a18f2d047201a40668d392412589475483c1256619fcafc917309723d04ac58f450cf6213aac5d62503923aa28b9d22d1e5e060479b823902da05ec79580691e7e3cb406681831e860134b128ea907824acc33f84391a7248248b9958b0bc6589c7a2558b87360cdc79a958b1e71589e79f8f2d019a05ec795806902da48b4797804d03023cdc11c81831e86589475483c1256619fc05a80b30cf7175c33d55f9a45a3cbc0c08f37047205b40bd8f2b00d23cfc79680cd03063d0c02696251d520f04959867f087234e490480b5016657e2b12d6272c4958a61dc891cac4f3cfc21c817b1e5601a40b6922d1e5e013479680cd03023cdc11c8d392412060c7a180b501660edc959867f07c63d0425c95f9873a3a2c2eb95f8ac4b029c0e641af835e07eab11c5fb03a948b60598f35056e461a8b9c577042f085c7544813897248b42bc87110fb507260e485779e82046c79641c99e5a02cc6d88f3503923cbc15b81d92c22074c2fc84c922e5072605a96051e6a1be4b118f3b018a05b402581811e6e08f40bd8f2b00d20f7c3888d39245648240c18813039212dc2bb83b7109f0f74427839a83933a2c1cf8055039115de7a18f2b02da02d4296852b0b1215dc29d8f3d0bb234ac1a2847f253d588e1ec84d307a60eb4296852b069a157425948138bae178c4098f3aac431a1479f561f8bae296ab0ec2150505586e02c8ea8ac33114c1da56178302044ab0ac44d1e85584e1e080c90872013c12095011e5601a452d85d70bea0e6c7a292092c220b0479b823d02ea34e2b08c1d30046043ab07c43706720fca741ce831e7d583602e8ea8ac170394a855609896e044ab03c4df1e854ace21d92b2ac0b10f479f560381aa02e2b00c171045e1ee2affc1371e5557ee03582351a714ade79a82b71e5d38de1a38e3680c757d4066804f086e01b495b8f3305a2018c3fd8d3902e205cc0b78f371e863cac07195fb2ba24b147a055fb8d0a3d146c38d8d25e94adeafd8f430a6e395406a80cd086e4adc02c8f41002e247c3fd92092a7e12dcafec183021957ee29b8e55019a10dc2c984670ff64824a9f84b9256e3d02afcc67b1e89018e904953f096e018c0b795011e55018e168804f00da10dc06687b90fee0cf4904839b0bae44ec06684371e82247cae88e550cfe1a141f080631e8a57de05480ab0cf50b46114822b045a08c47988f2f05a23d12afac3b91e7200f41db805eabe70c9c79a484f866e3ce22b9c0c900ad07fe7468f2f0342033c3d087f7109e482422383c108da07fc2eb81d706830adc79a41ff8782111c3ea9217073a07fc79e857306823d0a3cdc23703de1e6c3335235847e48d2af8c2b31e69507e19e83391e763ce41eb8062a4e301ac93852a39e7e3a362f18447019e1a141878ea922763d0479695d1077e1fec904839b073a0cd419e81ff09723cf47a1844d1d1a0ff2187c0cf0476076c1e0830ea46710e479f511f819e3cfa746c16f1e564a8c919434182da1a14067843906820e6c90487fb074a11b42028589283e490c0128f2b02ea3cdc160810a86830cd488f41ff801608c434280cf0872013c3af88610e661cd423686690aa60cf419b83410022002c0678439009e36b46d7863b08321fb43ab87470c4e18cc0ff91e105ce3a32af7c72f0cd557b60c08111099e3d041df8f3eabd7111c2f1806b047601341cd87dd241246cc3ec82a12bd657a469c55eb818a3cb2af4cd7f2bcf3cacaf2c16f1e59432e2f18337088e0e7a2f8c5f12195578e1ea921aa183578c78c83c12181578e1dc83bd1e4957868b495df808a040aa93c9cf1962327c60795271775464e3238645160d33ae283850d19d50c0e1819192abbb312c5fa82f51721576e5c78c4905ea2fbaaecc4d1098e1b02aebcae92bab2afc17a8ad0aabb135c26e91728bd316b42f44b09961255727ead5d51faa103479f55d5881e101c79e55d38c061872ae8c4390b2a0efc23655cf80920e32ae6c4071c7a18acab2c7f91c520fca993c2a10fb138f620395649c2708dc71e49d985de384c99349bdab9a276428289bcab9b13e427789baab972dcc5e582f5184157265ea8b7d05ea30b2ae3cc0b05de0b9c4c855c582a6471aae1c2ed05de25aa20ec41d2b2532862ac855b1941570631d93fa9f2f0fac03c8f96ab7f22ec31e88fea79311f49e455bd84a6083aaddc4610b3956e623984ed092956b632895acab6f1a043ae8154ab6b11d48a9c0f109290b7e86b915305bd56ce00a95b1803e06fa7a3c1e91d2b01d4037807300e201e47b98f4707d604a44684e118e4e38423b0ce950ec156be28e8ddcab5b158c1bf8430ab570dec7634de18aba14746f04e998a3a4bc2463ce99118d) (q (ReplayFast.packedGroup 6 0x44799824102620b74124912b1e750926797804d088e092216ec00900223ccc1208f2f009a0b540718f2b00d2074c098960304932f5c95a413181c63cac00480111e66090c79b823f1e620b6c1208f2f033202dc0e98025243e07cc315805b8bb23cf2008c0111e5e3cd407280e700460adcac581d68023002405480170022076c9518ea902623cea008d11f0012016c7a1844900223aa49518f3b01522082008c2d5009a038c795806903a634e4904927d236607241248f3b0bc648a43f9801105424d8c1cf424985aa038c795806903a6002405b80e701ca00946d88249076e44b2124d301266a175c017917280b75814026911f05aa00240718f2b00d2039c07281d3004a49f43d291b300b63cdc79696210fc5016e05b82491e620664914805b1e750b5607195e680b736c426f912b076900260048f3d00b605d601285d8801307240ba8f370012041c18a400980123cec16a8f4508860b7400e81c900b602e405d81751e6e563479780e31e56074c01283b50bae0fdc2c38f4280130b547a2958d1e5e178c16e801d0392016c05c80bb02ea3cdcac68f2f01c63cac0e9843f07ee3d0caf280690fe6002415095ec87ef01a40bb93830fe50b7600e81c900b602e40ba8f372b1a3cbc07380e5004a36c41fb8f3b225a0f6c75481db05b90fde00e81c900b602e40ba8f372b1a3cbc16a8f4525460b767998f35056a0c9c18942d580b6039c0728db10be219f202dc1751e6e5634797804d01c63cac03481d301ae005c6d68daf086a2f5caae8f310fc23cec3fa8f4508aa113c79f8f431e7a05dc29d95f5067a0f7c69c875f0ed6482409e920f025e016ca9f83f707e20b5416e85dd0bca18923fad2a315111f863fa958d1e5e2f5caae8f31086a02ac0ba8f37009a038c795806903a6114422584531e863cf47a281770a761d7c09e87e1283e3aa40ed8a899e6a383479947f5aaba3cc40718f2b0fea3cec228844b08a63d0c79e8f450a7618ac54447f59e7e56347978bd72aba3cc40cc8435009a038c795806903a6035c6d68daf173a3d1422a844f1e863cf40bb853b2bea0cf41ef8d390ebe1fd43b59209027a17742f2920f025e54fc1fb83f105aa0b74312c4bb0c4a488a5cec199086a038c79581d3002e48a42f1878d24e24af40bb805b1e860cf43eac44d1e79016e21a80ab07361f5402d8ea882eb038c79580d700462e740ba876b1d1611542278e831e853a2e5ce80e701ca36c42f8867d17393a0e79e920f05b658322fec4df2c3105d65ce8bd701c63cac0ba958d1e5e013403480e701ca074c6d883df1d063d0c79f8439086e3cec79e84df0bfa55da741c43b1e7d2e765ce8bd7909e3cfa5cecf4501c63cac0ba958d1e5e013403481d32be2580c1ef8d390e2248245ce84b717ae3cec2f190cb1d160e7c79c83b700221fd494780551d512f5e25b80e31e5605d426f84d31e863a0c7a04b9d81c63cac03481d302ea5634797804d2c061d7c09e927d236600945eb8f43173a178c79d957707623cf41ea8f3f0a76493c79c4b9dab1a3cbc01181c903f63cc45ce920697af580c0128bd71e765624ac68f2f0bc601340718f2b00d2074c0ba927d2366008c15092072c1b07ec79856038892111c2218f431e763cf4afcc4df2aed57c60e495f10dba1b7c08855f19e8a038c79581752b1a3cbc02680e701ca005c0118db10d8216dc0fd8f31033257c43f581fd037d57c603481d3243e581495a558d868257e2ac5cdb10392044436e958c83a7074c7a2958b0bea562c114802303a9074eac582290046074c11e8f372be2562aafcc02303a557d61e095f51d51568608d8f40ab173cbc1198f310452557601181faa45b113c2ec4e5582f257a415a8f36835b072408641ab8096163c21d884f0f721fdc3f3922d22f506a672a8db12aba3d0c0d581ad2bb23d042c78f4503523cc401380192b160ebcaa083b71e7244e4ab2c43d1e7a3f548bd862b06725592ac5cf451e6202ac22583a31e7a18acb06953d8796324a72ac027076a55dcb0c83b11e7a3d142288f43086a3952993c173256539561ec83db07aa3d047548f391caa163c19c87e70ff238a41f981a30c563cc295bc29327ae4f7a93dcf3702e23cb242fc4470bc60e6a409c1db2a7919ee2c981731e7610e41f188131e8119de79c8f3b066e10e40278075076e213c0e4844d0cee3d14796867b01aa580c1f48dc304863cbc7988f370bc605c4ad095fa8cf701d433b8f451e5a3cec79c83b71d520f9442f85d70cf5217e19b8439009e0e6c95e8f35099e584cac495011e5e0ad4795823b1e6e01a475e4677889a3cec79c81c9048a580c1f28f2d0d26072422682452c063aa46d88677099e4b14ac48017004a039c2f595168cef00bc19b8439009e213c33b885f1e623cdc0358171046a4ad452d92c51e5e035c93d517b909e3cf47ea843708cd1cbe3978e2182e63cb2397c447046e01ac3978e210cf7178c33d4e2180d608dc223872f009e213c93e91b30ebe4af41e081c9073a12dc52d8f2f264e0442397c04f109e49f48d9875f257a0f040e485d70faa0e7400884b702220a840e792b6842f09041418439089a085c79e92170fba1cbc10a8f31046e18ac336477b846e45ea10bc5d7042e19ee52d8f2e842f175c2f18e211e89072610b877b1e7e19ec79d80b5078e3ce45e685f30392) (ReplayFast.packedGroup 6 0x85e06b8f31033208cc0318ea91e6a3cfc4278f330022064402580b7086a114422584531e863cf47a28e550c5601ac3af927d0e6a1e64333877b0cfe07f414140d780c63aa479a8f3f109e3ccc008804b0392370c11f923525a2114422584530cfe0c9c79c8f431e7a3d147968f37078e01b411d81712565004600881c901ae370c79840d79e7606440318ea91e7e085c79e92170fba46cc06b8f2f0466481c05e812b854257a206bcf3b0322018c7548f3f042e3cf490b87d71c5200440e480d707d23d1403882370c561f7c79580bd0256234210bcf3b1e7e10e40318ea90782213c0088191009600240e4807507d23cbc10b824905aa3cc4142810504863d1479b927b2bf64824915839d0fb212dc089c2a102250b560e48dc2849300440e4807507d23cbc79d82491e8a091405c42498872018c754884f009600240e48f35064e3cb479b8171047e3cc4afd922b25d61f6211fc23f2c39085e00881c900ea0fa47978f3b229e1a4c7a28f3f0d2a1a5c6d8871f00c63aa491a8f310e5e3d0c1e0841d1e720cdcaf540119e7606440318ea9016e10d416a83d5002204141428f451e7e19fc10b8f2f14b6183430282491e7a11347a1872f246a3cc2124c0631d520f04427921724121fec71e84691e7210141c284a51e825744796421783fa10d40318ea9042a3cc43978199060900461ea84350322018c75482171e5e3cb40628f3f04923d1422a844f00223d0c79e920900da3a14af98f368493018c754823b1e6a08541938f3124f61cbc05e82488023018c754844f00223cfa10bc3d504f2296c2fa8f451e7e018c75482171e861cbc79883412b010f560c880b714720a0c7a28f3f0cfe4bb41ea82dd1e5d0f560318ea9078210d411d8f35064e3cb479b8171017a3cf42268f430fca57bc3ff42dd94b649e4302957485ab02dc6d882dd05064bb434a82d485bb088405b8db105b90c163cd8f430c561f5216ec71f0d2e0a1416acbdd1e69074e1e0857283233cfc0c89235109e06440828f452c3e3cbc2f18f3b0bae074c7008f3d00c63aa4798862b05a23ce41a183b12a7a134c7a042d18c56110c01783c71faa0ce43f495cd0b86221a0e9c3b72c3e3cbc0c881051e8a08ec0e483d907aa3cfc79c82d11b86074c7988f4300d606aa0e9c1c91b863cc47a085d72bf20b5479f4191ac3e3cbc2eb81c9032219fc349827504f23d1479f823b0bc63cec0e983b707b20f547a08f3905a2370c05c8f3100ea0b56ab285951e590b46228844b1e863cf403681aa83a7213c0e4960500c63aa402582d11c02114479e8f4300da57cc79b81790ebe1cd470993fd1e610646b0f8f2f0bae064451c82831e8a02dc11f85e31e623cec5e68f3903a60ebc70083351e7a3cfc22180631d52213c1e392e92b99074e0318ea907b215da0c8d61f1e5e175c0e482711e7e064416a8f3b042a3cc4035823303563d0c22880b90042074a0d5c3d51e720f647a083b700c63aa471081aa85ab587c79785d705a90646b0f8f2f04e2175c0c88f3b05ab178c3398f448323175cb0f8f2f1e7e072470082d108a206442298f4483233d0c79e843700da213c18b80631d52012c11d95f31e6e05e493e8191060a0714152c2a515450b4605c8021075d0926b0a8f3c83e71e843d140639e7e3cb400481c900c605bc8be8f2a80c706b40f98f330a6e018c1248f4309be19dc29840639e5a3cf403182d11e7509260f98f33049207cc79985371e720354796867b039906b600481ac85a307cc799824981aa20820f9c009039236c40f98f3b1e6a0f6c0e692b10216017c05584db0562006c89641f383e63ce4120c03d110507ce21c82d11e5a213c00483b9066e09049628f430b2607ca120c33707723cb421c82d1109e3d042ca81f39e6a013c7968009039204348d784b71e6e0e6418e87db24121bf469c819500d204fcaff41a988720ee442140059e763cbc116804f109e10d4055800903923a347a2844f08aa3cf47a1806d067a57d4710927d0f7234e48d9874524120e64b0484b905423d0400285ff1d5104ce0d49622826304c42288f330266074e26f83b4826704cc7a083cb109e009c19a834306963ce479e843714f653dc7988f450d0a5732099c3d91c5d04c61a0930881c7043408584c909aa53fa06bc24f0bea47e202dc3432bc5015e0b98e888023485c79e400580ae00140e3400983a6035c01280e31e5601a400482d500223d1412282510496093c7998f371e623cbc88f82db009a04c402d8f3b0bfa3d0c9168f3d241e11048e4405b801200447a2824f1e5e016c1258f31002e02a41228f330482162c15081c9022200240088f45049e3cbc1258f310332074c00b82451e6601340718f2b04a23cdc16d911f01ca0b5403480e701ae008c6d881f302661db43b5879907be1fac22281fd1e8606fc270888883e700240088f45049e3cbc1228f3303a6013488f82d501c63cac03481f324664ad20f9c00900223d1412880e304963cac79b8f3105b6005c054824f1e5e06640e980591d5202dc0128023243e1ab43f581f303fa06fc2ec85c30ba63cf479c833d07d60ef401783668483076cb0d405b801200447a2824f1e5e01340718f2b048a3ccc88f82d5016e01a40e98025245634e421f805a826300447a280e701ca36c42f8401185aa00240718f2b00d2039c07281d31b62))) (q (ReplayFast.packedGroup 6 0x18ec3618145082e052435086e727aa21d40a89352829318ec0a48e4102864fea0a4c1510292167441290de828b18ec36187f10fda1d5c43791551056189c373859d028a1a8486f407ba7e228442ae85fd142e158c4eb89f907d6280403d89c90a2615dc4f7407b8bfa285c361855d0ac6275c4fc83eb0c76227444f8a010a8e139c22e939b12c609fc2b8856f00aa1bb49a7886d10e621d43dd88450f221d543c48415082e0f3c2ce835906be02fc0c98205073e1f5c918820700f508166d185b30c5e18cc33185e3040a47840f045fd8ac6275c4fc83eb0aba28042a384e70a4214544e4940b13dd17961ae85af23ae4792103c56313ae15744fc83eb0a8e258c1db89f91402081c50b85150a7e16044f780550ada1be478242079402117427386c321b24d3c43688730f761e4420b820728d11776176821304c209745534597aae240422c5d50320ee1b022bcc02703f115de27986cd26d515ce27f93d48a7f00ec02f453788c21a1a270c353080112e62b1944a88d3193439390e088970bd40c58db4887f0d8c955438187024a7a20ec6a521d50fde38d8432861f062c8ff419f833e0c3c69843e98dda04743b28874879b191c12e85c70e7620f43cb878b2536046c0f1430f8d921b3468986cf17021b2c69d83e91a6a0a3421f869f0dca2a3420e844b2a5a180c306839118fe143c02a83cd06c20fdc18743cd879a1722225c927151a34d4146843f0d761ad40d38d410c72112c02a8c7f020e38dc39d91910a0e33a2225cd35151a350492c883d0f1618e40d3892703c6112c63f860d1a86041c12f802903722c8a225cd350a1e1cea1e6c83b0ed20f3220ec6cb1a7617bc69a8a8d038210743678b810d9634ec0e8828d124e1b34689869f23e6541c67480290a0e06e4a988b22883b003420e8d40887f16f41d4908b0c0600340e08d41151a107692c930303bd0fa63658d3b07d20704546860918fe143c02a86ed10e61e440ef43e98d9634ec2db86cd1a261b2430183a9124e0fa487d43f788fa33a21f4c6cf17021b340838d12833f067c698430f86ae0d8467485111c1d067e3678b81051a249c3658d3b0d9a344c364830f1a8619c43378d4107d20fdc67485070dda21b441a841d087e34d48f5819e887f0a342db9026883b350420e851718fe47ac3028d34883b1c5c6ee43f78a2211f48a28ed11c1e03e496b91c11da50fa636486cf17021b2c69d830f1a8619c433783f707d2249c5cd43e9924e0fa443e43f7851a17d416243e9814e5272187c67f0d9e2e0414686cd1a26196436185a71a8218dc1f48c7f07ee0b1c61a8a8d04ca1a2442c885b10de1bb42838ce91326399465b89f9061e56721fbc6cb1a7617d436486cd1a261b3c5c086cb1a76249c28b83a70d3e0b1444c84e508fa33a430485070e7634d21f4c50f0c6e1b2c69d86cf17021b3468986590dda21cc39f868907d20b1c61a826515190fa612a83b7051a17d454681cd11ca018416a43d5858e0cba1a0c3450bb10c3e17782e713290ae62ac82b8860b098488642d5899217c2168c559137d0ae60788dc884ff152429f85970d424502124d2bb0492141c2868cd884934aec68c92bb0a02337a123cd490c7e355a11fc17f22f908de05981d4845b43041e38f1e845311f47dc421785e219249c441ff86ea255a0e4c52d095d071e23983630aae124a0d6c3570b9506ae17693ba83234f8c2ac855519dd04f638c842882671c043638810826319548ca412f81a6010404992210ace4a146df828282570374aa241138876030c205853b025e1dbc3b5813d0ea20fc4003807c813f1c6c0b5406382fa058a004c0cd1771001600280bb00c63aa40258009039206b425b8f3f1e5a027c8e681130216046c1a08f351e823cbc15a84d31e6e3cec0b8823907824bf2089cf3f035a10e421d96071e7504162c98578813f1fdc79680631d523cd4ad080051e5a3cfc0d680bb015602940318ea9001207246d884d30992135426780e31e7606947a183c10872035c2c984671e7210148bd835307f9001600281ac80230d0c1d64005800a3cec0318ea909a615da002cf3f0722004404f8f2f00c63aa40ed81c9061e00147a281051e6201cc12580b8820b027c797819900d610e40318ea90782004411681db223e012c00481c9020a34e4432922b096e044c0e341058872018c75483c10022027c797822d03b600240e4812b038e1e348da87451026001c08684b718f5027e00880631d52027c114824f1e8a3cfc21e8685020a3cec0ff81910bae19aa082c1051e7e027c1238f31049e3d1405b8011223e018c75495410bf63ce470082d11e79041604f8229048e3cc40d08f3f00d602bc0048db11e6a04c479d8133020a17e406b413180c63aa42fd81ab02623d0a099c0631e6a0e441f2813303230d0497f4133801207246d885ef01c504160048db11e6a068497f82b901af0a5c71b409f9e7e00440318ea9013e3cec21c885d0bae17d47a282310d0a07fc335409f8bf604cc2fd81c908a647e2008cf330022027c79785fb14b5027e79f8f330392085c04f843d086e3d1479e824528c1027e799819101ae3cc41198f3f109e018c754804b013e01ac69c922b240e0a8400481c90215027e10b80d71e62066479a8f330322072404f927b04860c9c05c8105050a09fc03a8f450cfe07f479e862b0f35) (q (ReplayFast.packedGroup 6 0xc06065830097731914a1f4b9d8aae51f2544c643285529ee2868d1094df5324a6245e18abe1782531c5531b7116ee2dc85ba85270a4c9ef4a5986860d342594a39808a458a097c21f025d110622084070b26493ca5487e6827b157c09e85a88843010c1a28421071108b611690c107860efc1dd8f16845b08b451c83c9078a3c7251cd0bd07963c4a116c22d217d27669259092932b157c4c7c65106ee10a24b3c7272745255e1f091d2849b09340ec48d1831a064c4d8489d8aa60d8c27f91ac911314349999170910f4cfc37648838aa656ea1a4c515069214f2432c64f1a79216e31487af05c1213e3698fa290871594763482b8d0a4052414d30b275e4a6a412c0850c3914de32085369043064c2809246903301dc9ae481385164412408c6c71b91200639593e88fff469c37346a38d461ba23fac475220e1504076941a8fe7155c9d342b98d8e0ae23f8c36129d11fb61d386dd08fa13923f5c0f11b951fa617886430c451f8e17786228e831d04adc47e18e4e157c2d2422d845a43123efcd6f1aee196c6ba47db9002042a3ecc6390c8e2b8a3eac2f100f2156c87282128f7f16fc0fd47bd8c2602123ddc50719c11e966318c7118ce13e466c47a3808e568a3d0d4f120fd1e6e06d94c28f33090c14180a71c4d1dee186905a8edf04a4175818b05ea45ac6d582e08edb1acc37d476b88fe547a3b4c5ad087d0d2623e8ddb095a011c1c4802506920d141a184e5030646bc08592c7000647ca3afc28d204d1d56381828b10c51d4639282cd23411d1694d8a3a8e5f326464284f318ed1b462b2816a8d5b453caa7467b899e5402335c66b0cef059c929816a8ce31154104466b8ac24bd2333c4cf2b1118be39294aa8c4b17d4ab545ffa3aa041c73345fd8bfa25a417389668bfb0bb4174898e8bcb0bc41778adc8b370bc41758ace868311341a045778d8e37e225fcf1708163c520d8c4bf036229ba2b8ccaf075906c60d884bf06b6298a2b7c0fb01ee4b52261c047119d12fe52c81b088bb103c20690b0882f1c0caa944158bb210aa1e8c2f518150f3e2208e4683a7074c21c923e86bf0d8ca204359851a08161fa949682a31c8429e41498c8a18ec6b0414585d637548b54091807e024203dc563028a05240a8820500f60fac6a285151a2501ee2b1814502a2081403d84a5094e15741ac8d271ab2144c64c845d1ab2063464c83cf06be34aa1e7cd59031a40921afc0b5015644e4200802500363ec480f9023026e024402e83bd1d590d660a48563028a0544102863b00f6129c2ae85210a2a50a468d8c7708ba139c1ac82cd040d0d6668d818d27e22764616420599aa14546564151828a01ec25385630aba139c0a88cb719aa32fc23d856d031a50a45b391490f7e20a46f841518aba05240a2807b02a208141f5835f06b235621afc521190a0d662b6818d1d1d0816a378d4482a3052431d84b700f64fc4253855d0a8e139c1db81510a5a0814698845d031a50a46988207059a276461a4207853e0a44087420587d611ec102856d1a9e081c2a2812917d509fe65783b0840f1b441ca88190f7e130a102c47b1d8a206440b87bf104e12fc6a7845d031a166a0a8c14900f6158c2ae8547076e18ec25b84e70a5a181c0a894ef1a920d74102841508be182c6ab42058b5e1fc43de91e482a311740c681511a6a16bc1ae8a8d00aa0f44a2d92aa82a30fac2b6933b219905260a2807b094a158c2ae84e71aa6333c6a08d750a42145464985811a4211740c6856d08f6166c41487bf097e35ac3038d6106ba40820a2c07b27e2158c2ae85470d8605146a98ccf1a8206340a4882717f2555432293f9037635820a4c4e7213237c464985131a410516361807b27e2129c2b1854709ce05140a882050dda21bc0a48cc70c72081a102c4e70dce15742b194ef27e205440c68cb70d86139c43a886f0f1237c4656851318c2052466385af0c724f6a0a4c56327e2151c0a4862303764fe20a8c3eb0c7615742b194ef0d86129c2a384e702a22e04aab8c3505de426c96f835882a30fac2a3863b0aba158ca77818d0d9e43e49ea886d10ea054441a87891a6a16742d79456828b15742b1807b028a081431d93f10a8e139c13f8c850a26346c36693d50aba0bc459681bb28ea352213fc07b028a4fc42ae8563040a18ec253854709ce09fc1af851310060bbc1788c2d163e555c0dd8b7d290a34721afc4e7094e18ec1af86cf16be555caa68c0a86bf151c9ea82f115ea06eca3a8c8c86b331fc2898d1284ff063431d86cd1d2609fca3a8d3484ff054496f4205996e32fc6308513195a06347494145a7e2158c0a282050c724fe40dd8cc6840b15742b18cbf094e151c2738205198e16bc9ed820789ce1b3c5b3880305de555c60b42058ac632dc361854702921a049ea87850d4215140948bc08293158c17881bb160d051636193f1094e151c273863b029211740a282051a6a05440c68e4082a30bc40dd8b22829318ec2ae85470e361c740a4845f1aae05446a485af06ba4794419883b0e8e1ddc31784190cb201e434c8b2d04f2553462041518aba052422f8d570c7618146a781510d96151c17893d4829318ec0a442058c7617920a4c55d0a8e052420a841706ba01e46a4815183762cb20a4c6c30fe21d5c437862705de3104aab942c828b4fc42a384e708ba) (ReplayFast.packedGroup 6 0x302c7328df90f6621bc7c04e65825231fa3aac55f0b5111c693e8e65232a1b0c5db8c8d16be324c36785af0dce21b43aa84710aca03fc259835721d139963108e6524fa2d7c36791a7176e3234637940f190a1544373886d24fe2bd4aa882790e52227463095a9011a473a93fc2e9277549f6732862116be2edc6468c9324fa0bcca69927ea4fb492caa882551f462bd2732c3d116be399493e522b81fe48ac9784e65976e302c7328c850a1a4a0e1738193265539965db927f09f6399293fc28b1f2539967328c76a4fb2d7c5db8c8d18de302c17391a7192618e48da854b18fd49ee91584aea4e31cb487a524b8e560cc28ffc6592a5931965db82eb139105a62b3816885a30b4463289ba9f031ba43678b5e991747fc7c08c8a98cb15642a78c6487a3491c5a7924707a22e62923cbb705ea2d7a417c6c5105d48fe657912ca193432498547cb83d21f2a602c5552245205640a85448e8f07a4602463190661d1c318523b88fa526a91ad0d1095d31662a7855b18b126e62a689b8a11312cc843c48108fe06e47c3c1b30051126e2b186c12886126c2144f81a3fe18dc64445f58bea17ac9874f239f0e3c8c20584071f013c8e843840f1f0912fe25f8f23080e103c75a4f879f0e425c2069088a3db12cc7dd847d0a59204e07f8fbb25e201248f647c185ea064c3e08812a35b54040b24ac3a35a2e641768ac2a4670a5c4bf522d9afe0592915c0ff24553a1635d86bf1d0948ae35f9470a45346ac09b522381a6025290fd30b04ba432290bc18b1051483e132920b85de062c19251ff8c7218fc64851f9ab86268c1788ad2a3cb0d8c4dc51d7856a55a244ec55706c6227434f86a123324aaa8eac7f3264547361ab91d2a367141c8d94169811a36140b483e727e54726323863915dd0b462a582d0a383141c15c4fa39f4649628dac6cf22453e8e7d1883c9ec70fac7b151b38fe64d320bfc18b02fd46b617482e715a5469e3808c7ea32b143464241c7887e4d5c0e3517b8c9a444a879c70121e545de07d9504a2e7036c0865171ac16043225fc4bf1d6145ae1de90408447088c0b54365866e0d928b2c55d0a55458e27d83e89b971a743538dca83e319440f8515fa12a40dc2f190a0a293191485e51418e360cca782c729232d0bfe76b8f050b263c020bcc1791f250aa63268dbe83870a2c0e182ff0551449614e887b1b19447e28380f10899441e23a82b8a20b1cac19946d58ad61b52811c3bd204543e6277923aa1cb0994acb50e18376188286cc71b0d31433632d8856a19710e41cc50c58126058a861c1891da1430607f8fbaa17f1b2c31b865b0d4542f63809528a163194ca6f489d8c8a227284dc6450b5a44923fac54b0fe9426607f919f1d99422e36b86faa04f1c9c34c50258aba4c5249dc639127540862ae95aea03f0ba4175897a9fab174c310497f809235f239bcaab05e225fa343d4450e6e1a2222dc65d08b61a1a7ddc56509693ee605580929f670e5482f4fb18cde3b4a7b1ce1d1bfe52f20a3cf63028e050c7d84f63800a05047b14fa38f26082a15fc2bf0a7d3e7e207803307720cdc0d4958506cd3d4e033806d1ea5015e2c980569ee32d147a2c25d18a93d0e27185a29e83111c1ce4b4384ba09945a14cf78d8a1b1c67b4ddb8d9a376a79fc4370816119c949807e9e7b01ac033806d1ee53cee28e8f398aba12d279bd0d109653b4619b8ed09e6b422c7d94f33a15242bc7c8883721693b460278447241504ce17581329b1f089c415c7190b510fd64159004857f00ec0d0809b2afa016410180a50152217436f8d8f057e18242f780c1053e3ccc78a947b1da10d461a883f49e671c54798d2af044d3cbe32a91129e5b10e421e8437218529565528a2504c22952795d27f0fad3c7e22a85869e2f10f4342846c9e2b036c941810c9b1f0adcabe4d7b8aa64f120f7c199046607ba41bcdad1b1e35ea411c0691045015e21b80cd00ae20da6f8cdf113413c4e2b68c769da300e498d4ec59a0e14046ac4bdb8166029c0c08bdb23853ab60c0810a9d5346f40b14e93a37a0592747c06b045634e2746c4b7280a13d46414e8b80d6019c7b8444d8aae0d8c9bd843e82ff0bbcadb417582fe11340ba917c9d1310bc9618428966719542194b05960a33143248b32960b191c3228b049d0b15c43014775831a14043ba4e638d8a18fc20b4a8b85ea2a2c6e64dc99bf23e7c6e645918d8a398a0a2c515045104ce23a81290e0604cc6e4859102893a0e31f87e29ccf142c9ee468d88c21a32096d16522d5005600a812c9cab280427f89e69c8f0c44121936c9c83279c28189c8907301242e988389be337c44db4e3d88fa383a717c5ed179938862aa93849c270bd44164e0d9aee2aa41328c569bf30bd41704df185ea26326f2d07d20b61a148414ddd989218e46284c3ba67a30ea4fecd730c72359211ac239046a40a2468c8d11876062c4fe49c19346064c4e04ddb8d9e2df26eac5631411370e3668d1290af190c42b47f38c8a1fca6dcc54b2b6901ee2b2807a841718f41054db58a9a3b122f4c6cb0bd10e9621e83a49b6314748bb4daf880e583a6d6c4392c5136ae2c4819e9a7b08648af4d118ac6524a66fd1cf2a492fce3268bf299b3144c6f24c7b80ce3eea638c47d1da110b6010842c8dab13bc36a4c67852a542a5ebc6392771)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a61dc8d10c7251f40c59367187551f64d6819313f5266eab6820692ef25dc17882e9133551de175896492ef2b2c175897695ab2b5427d94768bcb17944d5547795b20bc44d3547585ce1c3c3868be7183622746f791cd1779458e0c6916295c70bb41738aca95ab0bb417784fb12dd269657189a505e22b52571c2ed05de25b24d8d47515c60bc44d8547585da0bbc4bb547198220b9c5de4c1b978e0b9c60d4ba3a8b62e8c17589b0a8df31241738beea8c31ac4742545b85de0b9c4cd54578c9e3842a28c36b222550ae36e86bd2856540aa27ca11172631442258bf8a6a31af435986bf06aa4d44301544ba7e2200aa20c6dd074e11f428994c2a87f3a648c8542d96ce156c4c6541f864a507c18f41ad835a4262300c6c30b5e39bc245860097933074ab389b2961f30745b78cff161e0b7c5e4542b8752180a632cc6519f14f4e14e93d30b95507e0c58df0a837543ca4d4c2f985e15242a78a0093e715242aa89f2a76b1afc688838099674ed4659540ba36a2e0a241c0250752120a1c0c28f1c7a0e04a8153eb89ce16a41244b69aa260c7a5a8cb6916a2513c5584cb3a7d633b24fad3f12369274e65989f50a9a274a659c54f0ab632ca74cc37d06da38f48688e98a7fb376c89153f3895a4fcc25a53fb874e1b7423e879b1bc54fce23f8e3c929b0ba45134949929225341788a1a81bb15846c680dd02cd05a61ab8168a7c74f8c4cc82f1158d4f8e17482eb12e94f6e9ed899905de2e7a9efc67902154f764fd82ef186d4f6e17382eb13594f162ae9388a5eb1434a4f4a798aca4f12534d2f514f2154c53453c79a022f2c61092771625326e27d8c9aa6d70a2ca99532388fe43ea3b5c0ff0ed63b32978c51d100248aa658c025021d267659c8287843e0a1a4c5c10f2ada120497847ed8a261fb24bcc98b141a25e44d99277133932861318860993b4dac2ad8cb094d7153c64e495394d6254c2a6895894d7156c2a78a6a93bf277c6509322a6bb4d744f0855713a54d762ac855b19452de627d8b7896f713ec5bd527f8a26378a5d0d2c9059e39825bfc64f12d52b265d082ed05ce2b225b5cb7f16d52eee5e28557177533d69ae927e96172dac67a8b0b24ee30629e2c0ff29114ee62838cf8a6c7141c67e49df9942277a995d32b26c626b29dbca0b0efe33f25b6cb8509fe2db29d3c2f115a14e9607f909927470a7c9cdc37d06da540a9c4c6dd074e144c23e879b29112f0660b82f517814d4e663855719f1120e24194c29af71afc9db4c43971613fc5b94b49a2ee540c14f4aadaa32528c57446ad8152029c05583150d592aae55682ed05ce2aaa556cb4905d22ab24c1c9830aaa156c5b04a6d9af629b42aa8952971b435c43b879710da4fc418f93530356575a55ccb8d156a18e455c4b8d8c7a191c5c647d98fb24e9462153858c7a35829c1d383053d280e9e38a02a70746acaef49839306154c4c34a9d86c6305a528d477161618f467a4a3d8dfe28423e5c28b0f9528c60c7929a94432a745188a21147a0b7c5284aef8aca03fca8e951f095d2bae9c18aeb0c762bba9c1c63d0c9231728e4c555139132268d38c851392566457a4aeda3922bb431e8c88938b19544e2537b89c616929b6ccdf06614dae4f9854d139d4d8e1788ade9963153c6584c9199220b9c1768acc99232b941748ba497d319e418a4b299aa230f45c38b2905be2fa2578d363192218f457853638c6e190c577494985d60ba44a4535d85ce0bb45635357861a576c83f53539892358459a8bef05bf07a416f4b7f8a962dfa9a7c0db2bf94d362588f370aba14b299fc0d301214cf606f810296730104022816a966f2cdc59c533ba1a212b259bc6370c862cda415c71d105533662898cd922fe03e49994d698166029c1414b399ad218f459c533599be000a4d1c96305de295a4b5d387044d25464e089a312d64a6c4a85333a1f616e43af4cdb89f6141c66d532b85da0bbc4ba53238aae274293fcadf05d22e7a5d0cae105d22e828a6d14d29d92b0632295388823104410745fd8bfa49fc17582f115814c6e013801b037d4c5600b8092a6032cec1748bf4a5fb0a34163957505894bd62a8855714d94bae15b8bdaa5bf1b0438b84aea5af01ec25952d1824e337a963c1292b814b0e8689516a5830bbcace52bb8292331a959d1ab090d10b600d842ca5630a7c955c0db2bc14a8ea28829ea5270a3415a92c102192eb627d850f175938f60808e3ca4ff0bbc2fe49dbab3a42f44ed4ecf9d9e12ba93ec50f18ed1eee27d87baa32b13ec2868d1aa1d30b1cab04f818e0649fa732c1072bc11f5632487d49c7b03e40144c658ab2152c4f94c598dfe35825d5c2ef0efd26e6241949a8fd731644dc89be8f6f141c3f547b386c6172a2a1c0f5193111c61ab82e58a2238f20aac2f1277503d65af86cf0c421ecc23891a7191a27246328f8101ea32142aa91230c72324a07acbb7051631944e487290aba1edc273815505e613ec63b91451cca38f407685a118fe15ac2be854f1da603d43b891550f5e150c172926f08d22bd45d58c9282ab139c63289c9176e13ec0aa8c768f6f32343678159a64620d492c8c9282ab45147328e3d01da0b8463f87b70a9e1d7407ac15501ea05627c0cc6f0a0e272463786cf264620146dc8c7e9bf31c9c3aa47b396be11c4ae38bb71392) (q (ReplayFast.packedGroup 6 0xb7e16f929b159905060c480c911be1f3413786cf0dce21d43b2886d0f621bfc4d994a315ca3f1461e8bc914a6070c6038055023e04840a0936b1749070e2ae851d2b56262a0c4c26f01921b3c37388770f2e21cc39f87590f2221b43ce86ff0dca0b3c46e81c30b120e7c2ef863711be0a043eb8265288a50e434490610cbe19740c488630c12116c17692871b4e394c6f6826728d2240c6378ebd0aae202a22dc8c508b62bd2431c61f126e0edc1f183d907ba3bc482f905d00a63b420c4c2fd03120c8a3ebc8df073e1b3c373886d0f62289c93b8a448bbf0e7c06488df165116d6ab68fbc873f070c46e826f01921b3c37388730e7e1d6443686e5059e237c14094a318aa295ca2288e111c6187c1cf825f11d2302c22dcd9300aa006c02f8ef0873f12dc37f86e5059e1b0c4598ad7116a22dc5698d9308b60154012801b066a0ea402f80611dfe2b6c4dc839f08ea1bac14487d701e603bc43185b50bbd238e28b860920c2097c57048e18dca2384304852b290923864718cb11b25237e0dd826e8387237413780c90d9e1b9c43b879710e61cfc3ac86e5059e237c0dd828111c218dc0e18265288a1a24830865f0a5e0f6430483b707ba25d482f893720ba0dc613390c30649070e46e88df019209bc0dd88e10d9e1b9416781c32b36151c5348d971b2600941b8896121fe286c297861f0dba0ea4a614a1b8b7218241d08a21227e0f9c6d148e18192324458748df91ba09bc06486cf0dce21cc3ac86ff0dca0b3c0dd94a311be2384a22896112ea566c2a38d971b2643fc0128c4b0dba18244ccc3a90a5e530a4bac2cf159218242978ac300aa14fc78149618dca14a469b48e1949a292450e8a3505d215ca46fcc1d1922527a46ec26f0dca0b3c3a2485582ee21523a2d09917e20dcc6c942df92c2112c520426fa96e52ac36786e710ee1e5c137946f15360994aed831e84df52dc0648d6483a748148f7816a8193032416f81bb03a61d1413782ef0d9e1b9c43b879703160c3c94d95d484df0bbc37f844b061e286c31e91b50a9e09ba3a2c6cf0dce21b43d8874524ee26823a2c1bb12f9074e36786e710da201406482df037626dc0e987450c7a1bfc2fe86cf2a5e30823a2cad71b722b6a0e9c6e5059e032416f81d303761d1432581788e8b1b9416789b70d9e1b9c436835510e61e4437f86970c7a0bc47e28c0300aa18140ef81c518711a5e56e8ad3031a0154808913b1dad0d5637f86c3129e29349b38a1c85bf0324372808503a7184c06441c385ce0bb450d40c98d9e52dc37388770f2e074c0648c490386266416f89748387112c0c58745158d03260e986e5296e1bfc167864f01921c9c0bc93db0386151c2af91b50c76549a0e1c64f0e3e0c34aed8e60819352dc0e980c90d9e1b9c43b87971e2e4f6caed83208193193c36786e50dce21b440282cf135a03240bc8c191b7230c20bcc55d1c222d44a548e688193237446f88e1149e26b436786e50dce21d43c4876510d61e9c436867f059e1b0c78b8c37111215542ce843b27b62e7cace828b0386303c0bc80c901da03c414f93b5183103260918e67019221820e9c6cf0dca52dc373886d0f620b3ca5581d312fe0d5434b94bd1cd11a5e67a86ff1bb211a431a91b517760b7c585855715f90d5636786e710ee1e5c67a8b25158e28ec7288be483a71b9416781d316de52f496441d3a96e531437294ef06aa159c0e9922c86ab52dc37294ab298a53bc0dc81b3059e1a5c14f829127fe457435e86b30d7e1b945a483551af6525c1d4861c86ab1b9429783a107ba0d5234bc6cf0dca1b9ca77886d100a03b40e985470d2e498c5ec92831a511a5e37f9329178a0b9c8da41d3853603dc25b81b90366193c1678d9726ae0c34aed8b490a5e398419a89b907ba0f641f1871f25fe41e483d8efb20fa1a5c816802f03a653c60ed905aa9df1b94167852926ad53b68e99413026153a64028cf924c634d2a62c6e529720a24aed8f9292ff03fc4bf9098a97b44ec03054aba96e3122a54d1a900c13f162aa88029c630f8c0304d378dca0b3c7e28e312ada34da5b7ce6925912d4670886b700c212cc8c891ee95671bb443988770e7e1e5c5a8855115662e1c8668b8496a32d445b74a0d81e228326e5c0f10ab2372c3bf49f5996627d2a3ad47517d9528e31e863715c951f62a7854d13ad1f8e31b87e296532fec16f8b44961f1bfc3678b29161e15cc31e947d1599527e37f8ae5165218f42b9549d8d6635eaa4dcc9d23692c9616f82f524062c92a4bc6b31af60e84a8154939c6255b40b25485aaf23f12862c1111c6255b405390c49f8b55b47e24bd185de0bb44b24b19963249dc5e8547d85ea480a9b3c63d2b31055637f8ad9134e309c0aa854f184530ee61d815a9e2f51f40c59367186d0e0635f83808f830b9c3e040f58dca03d26e4c2e71b91227627f889c819f033c78b441d8d3a1072082c43b02090b7613c82dc923f033448f4f5d819a3d723b5cbf10ed54e965f893a495df2fc4577417d82fa04e2a0bc717282d3d4e0348f5299ef1b0c67b4d1188fe344213dc55104f50d2636c834886bf19141af444b85ce112a10bc55b042d15ce2a88572a68f18dc9a341d38782074a20ec705083905de0659600801305cc004410582e60412089c1770225247e21c891e9ebb05cc7ae4bd78aae) (ReplayFast.packedGroup 6 0x2c6c2a787e28387032427386e52455055637f84e7179e08a457d8bb106f656ac4218547236a0bbc1768972829b03d4064850d0a1e13ec0a086cf0dfe139c0a6855d02aa56ac60541558d9e1b943618ad917fe308c3098c290dd221bc0a989a70a9e1fa20a6c6ff15ba053431e85470aca179489140f58192143c0a086cf0dfe139c37286c30dd221b441a81530386055417283571c3a03d49958993271e3274316415581921b3c0aa86e910da13ec0a094950f622c620e1c6e50192139c0a986cf02aa1ba4436850d0a1e13ec0a086c303860aac5768c8885571bfc4c9938f05564cac65c940a85571b3c374886d0dfe39bc1ab8ec70a8e06ac8da82ef12e5070e37f80c9162e4bd44f481ab0a9e34220aac0c90a1a143c27d81410d9e139c37286c30dd221b441a81c302a6055417283571c3a31220e1cc03184a264c8ad8c0d0bca56744d541ad86c63d8a0a0c1bb0192050428381ac828306ec064850f01ea1b3c0a086e910da20d415586c303860bbcace82fb05ca264c1ab8e1d198d0bee06484fb292a34720e1c6cf0dd221b441a80c9055613ec0e186ff05f60bf4172899306ae4df470e949a85fb52344f542fb8d9e1ba443688350556070c17e870d019213ec0e186cf299627aa0a0c1bb0192143c07a86cf0386032427d82ab02821ba443688350d860c3cace82fb05ca264c1ab8e1d181d0bee06484fb0d9e309c31c82fa861f1ba443688350e1a0bec17ec2e506ae38749ed42fba996309a0a0c9a7028226b2155c0c905560b7e283934285570324286850f09f6070c0dd8c850d9e1bfc15582df13264e048da854719724f4476342dfa91a3452155c70d29964f7213dc63b2995070e0dd80c90a0e1b942738153035b525467c41898a0e30820a9c56501fe49ea0a7c6cf0dd221ac3d3828b05ea0aaa0a6cc252b56300a0a0c4711cdd03260648b930282053c064945b289d050636786e710ee1e5c06486e5059e053c0a0814d15c6054c0e181890359070e36786e710ee1e5c0e1929b1b4e064c17a8be683872b2c9418b2682a72b8c36786e710ee1e5c3728a3f02a60bd40c49203152105360a0814f0d9e1b9c43b879701922b8c0a68153035b544c6d38b3d063d054e5118aa1147e0984a17414d8dca0b3c06486cf0dce21b443b8797029e05040a6817915c619341868aa302a637644fa870b171a09745a04153a4d639820a6c179029a054c54b8b2f1b4e0bd45f64153835a1fcc5808bbd05ea369a0a6ca7d161a369c17a8bc6828306ec064814f0282053455186cf0dce21dc3cb8d7304ca2da20a6c1410192053c36786e70dca0b3c173814d02a62fb40648c1b011a1954173870f0e1a21b46f78357222651d20a9c6e5059e03240a0814d029e0b9c5f680c90d9e1b9c43681530fe651c20a9c0c91835050606486e5059e193c0e1814102a635843228ccf011a0bf46a9827b08ea35020a9c14105be1b9416780c90386193c33f814f0d9e0bec04682fd02a6354a17ec0c91a010bee36786e710de1b0c18782fb198242f469942fb8d9e1b9c43b879710ea1e2443681ad0fe632ec48589090326480c4108551064a167417e82fb0876478c650430f8d86328c85e8ce4835b29f43f98a7082831b940648bf1028253140d68645199d0b7e37282cf0192070c0a786cf0dce21b438682e7035a51d20e1d2c924d60c3473041ad8d9e1b9c43688350dca0b3c0d694c48313192c6ec80851c6239a20bcc74512fd054e2b986a704f5053e0648c50828303fc9da94b8819303240a0814f05be1bb443b879702a628cc0bc825d241626320bcc965241e2aea0a9c2df0dda21dc3cb80c90282053c37282cf0386054c0bc825d1b4e482c6f84179819205040a782df17a22594aeb830e82a7192c376886d17a21bfc50c863d02a605e40c441c38dda21dc3cb8ab903860d5412e826f241626221aad4731569053e0a080c90dfe1b9416782df0dda21cc43b87910f2e28cc1fa908d05020d543a2837105da097494d8da7100641840a7844b28d20f42225c3e30a2e3bc408a85b4829f1b940a78ab286e322c455d8d9304ca42fc00d8ab70c122abc02f80551de10d5651983f5211a1bfc4bf835505021bb443b879710e61cfc43688350dca22bc55d8ab51562099470e91eb2b2e42fc830862107b22aac32f837120bd0fd637283f50f7a2ae21fac6e50f7a1bfc4bf8abf06ab0bb41378b6b10050b7e0648b5684df18f4a3941c3a8e628ba0c4ca2b1756252a0a9ca2d1f8a252a0a0c1bb019205020a6d3a52b1d0506376886d106a49645c740c983121b3c37388770f2e050406488df0299053e304852e829b0534132920b12fa0bb4a0f414d8d9e1b9c43b879712c6062c9438a268193050431b818904de032436786e710da1ec446f814d0bfa26dc6e593c6829b0a0431b86cf0dce21d43b288730e7e21b43ce886f0dfe1b9416786c305be070c1aa89b7029a2a2412f87e90d1219641fa82f102a6084a0a6c6cf15a6015408f8121029a053cacd43558dfe253c50e87e90a9e292a16fc6370d9e1b9c43b879710e61d6443686ff0d860d54a2282df08961a5cacc8c40889725444b489ab08c62a2216fc2df0c12112a2efc18d15b9112e61c959915c10b7e30489ae8283062406486cf0dce21dc3cb886d0f62237c0a089790316112c16f445b80aa53ea1cfc5b72791))) (q (ReplayFast.packedGroup 6 0x8b439789ae936714cc09389088b7f01242548d7c894f1af429641b5836a06ec138d1210c3506d608f81b504e244840dc81b300ea07e41a290d11c1e147c8704271836a047c0d981b900ea07e41a284a704f2488413844a7823e06cc0dc807503f20d1486889b3228212b20fcd50303f109c613881b3037201d48688533094e555c14f929f25224d4420044a7844206cc0dc807521a216fc0dd829b2ab6443c1f3852d094e386429a83ed07fe50d41dc88e3081106d689081b493b7467c25941b5836a44140da89b30376276631089cb8e4a422a4d9c9830a5922cea0288b2894b467c25841b5844209e40dd811f0c421c9436b86fb036a12a4252829f0d7238620dad22104f206ec215958f1e4606d463049af8b0226124d6c9ad1dd60f2482049ad87960f1477349aba0620f0481a49a78f4a25924c5c0452679262678d8f271e412616471909e93070b34392833292f339fc2a14975a52238e41984971808e0e2a4a5c8af07591b8e2e9822c8b173f4483a411f823e1ca42c5833123ae252a212c7290662100caab81bb03661874394854323e2109411685f319c5162e4a582cd116225c4aab811f04f20c9c2c58017021d162e087811101ce00948d580b50c0a1734371858a92e30a744a548f5808a06943608a390b7206fa447c8ff11da233445d888f1e8e23d2431c863201d25be2e9895a92cf22bc1d9496591ca299a11cc233047608e482c48df91be3ba24b0c9772895256ea47838a92a310cc695494fa4f24624196411f8a7e047a3b3c0250036040a08fc94f023e1b9429587671295253e08f958f037606f42e9894b052e1b9430f85b7036e1b94537861f0a56100c4a7822d0bee542c484494f8dca29bc376886d0d862bc4644494b933624be146883092170a3436f85e5058924262fb8903995e44a42b848e984a22fa2099c6c70265238e63f8f13190923866378c8d18c22ee463f4425870a4444212915891bf237c1e383c1207d237e8b5904491bb3ac475b83b91d6522c61638f5483eb157414e85d109661adc6ce41b5823e1af429f8621036a157439585d311ba14cc45886b7024e07d425948dd916222de1ff83ed07720fba458c55d0e5650221b7c9d911623d7c78040f589520dbc07a41b5836a22ce28584f91a3106d645b853f0a5a22cc31088dd053a06d246ed0c725b23c9245bc52d0a7e4b6478148b39aaa284c552818d00aa3b82406d2e9192d1af635e862e8f3306ec30d46bd8bca0b344cd45e586164a4a2dfc6bd0b7a16fc0fcce3d053d047ea63811f0bca14ac0fc8767858e56242d141f98bca14ac31081b7037607e429290508d2f1cac34445e5859a17920c8c25f1f45047e3d28697059a22cc3b38191116e047c50b879915511d9e3d28c75138e31b4641818d21da03c49ca411f93fe2a4c87680f100aa20343b3811e832306444f28cef031a33bc53f8463289122de68c89ed0f322a0a459c7a5154a32546aa8a131a46340c02a818d01e24e5c876469791661a5c64c88b30d2e149c3d2909d08c6356245acd59031a285a34bc7a50a4e1c9437d86b30dae0a7c339869725d24282459cd770f4a149c39286fb0d661b5c14f8697192d22c684283b91df922be05b9236912b01bc03a842a90c70f1c8044831853e011488a48218596266a274c82118e631ac2748c809043208499784eb1a2d20869908cec8fd30ef47fd47e3859a1c941658f6513351f5e09492488f9b06ec344479988c6063402a80f12a1220c40914697808a040c01283b1212a47bc30d8f030ba649ca344c3330f320cba2f2c99b059a4aacaab45b581e216b422645919b6e53e48f941b5ab5a0dfc2b186512a3a10cc0208f37036a023c05585d922850aae38782ab14d6272a238c9e70a9e33a2225c4fb163d0fd627d8d1c87030e042ad854d12e10e064b6854f15f10dc61fc896686ab256c2a78a868263472c8e9813103464d7caa5421786ae085a18fcb730ab22632187c25d1f450bf603982fb80de24ba0b4d263253203b40b442ab8c76276a0e1cd290a9e27ea0aad57707c9050679d81b31d3103d61c0829e81c30dfc3b540c981c203242838d0101ea0324286850f01c2354c64982e506ae15744c993c52b56333c6b593751ac103d606484fb1a42038607080c90a0e2dcc07a80c90a1a143c27d80e109ce05040aa81c305561574ad58b5e855708a437f898716ba260c5b082ef06f618ec9fd91230d962e120e1c50f09f61bfc4c28b5905de2dd42a7861316f618dc9fe415596a62d3c5aa81538aba56aa0a0c0f50192143428784fb01c2139c5ab815302822d7c17283570d86264c9e2940d0dd239bc436898925822d8a0a0c6ff1706261c5ae81410c720bbc2a3859122460d5c36593fb1709054e27d898502a6153c5ba415385de2de431c86ff27f903d6064850701ea03845b9414197062ddc5ae863927123b1ca588b8481c303840a080c90a0e1b3c374886d0f624f1a0a7c3a107c905362738aee81eb032427386e502a503860a086cf0dfe032427386e509f6143c28680f5029a053c0aa855d01c208a4ad58aeb245647e43f5912281c303240a6814f175a03240a084fb0a1e143407a814d029e055436786e910ee1e5c43786ff09ce1b0c6f0837b1c1e038423f861303862b54155863d22460bec0c5854f250e343a17dc89521f50aae37f8b1512de) (q (ReplayFast.packedGroup 6 0x116476583bd0efa001408f81431f4113de25892df00925642243d341137200a2111c44508763c7208fcfad077a3eba07ac3c70fd10386012838a803314fc00c84f701c20b34111856701ea149c8828dd7023e555c6e98164823f006408f84f701c2088c16680f50a4e375c8828243090e087ca034487803213dc0708223059a03d429385671bae494c0b340f597e203d484c4223803203841668223090e44142b0899d1b19121e00c80fb01c2088c1668dd7220a158414386768447006407084f70a4e159439282cd01fe0a7c35c871f21320124111898281c313dc00c852b0cae03842434657803213dc29580ff0a5a36343958565090e06ec0de937b012513de27b82cd104113de27b811f1fa913de00c8487023e13dcaab82c7037603dc30f890b021a4bacac344f79336006427b871b053a48b227bc0192182200427b8403090e4a242438019037606f486244a3858e55d448544878c42047e08f84870946184408f8019090e128c16680490cae149c1c2838b220a51541a281268caf12941668bf101fe03d414f94910d720e3a251c0190a5614b407f8d8d010a010c25185e581fe15940b287291baa38ac86e81be894703fc2b28165010a560ca4891bd2aa1121e08f80190946121a252c5650ace0e12251c729059a1bec30886af0d66515414f80ff0709121e08f87290032121c04284a301fe1bbc25744a38032021408f872914de0e142018a08890f047c00c85650ace02141c2411f8032047c24384a3094a0b3430590991c5a39e429344a58a660064295852d17e203fc52c8bf32112363459c8fb90759128e2438729023e006425182cd2132149c8828dd70bca4cdc0c291c50d2a1c7a251c729003214ac0428bf101fe3b3484486b10d6e1aec59c871f01820f52243c729023e0064243909910021e94201871f0d2a0cb425284a30c16459c4b344a3894a1ca4243811f0032426440087a508061c7c34a832d24de3c1425191690cad128e2528729090e047c00c909910021e94201871f0d2a0cb49378f0501f6128c32bd31b129512963948487023e006484c88010f4a100c38f869524de3c1411684a50c16459c97f89a6894b08b432b8542890f1ca408f8019058e0b3414e80851f7629bc201871f24de1a5498d8543045a0eb44578330823f00642b285610a4e047c00c81f58c22021208fc11f003215942b087a50e5207d48b4829f0d661bec4bc41f5823e00642b085670aca1c5c39480f701f60cbc1999121048609f4349931b037e121c00f81a5080207d42fb83b083eb160422b8b9a823f00642b28717059a0a5c30e811f045a17b42fb85f30d8232bc67192b2823f0b3416385428033006445882cd023e0a7425281f48ddf1adc23f80490d1f37541c444a5836e174c0de84a483eb006414b81f50e520b3408f861d0d1e1bbc459827924de49a48eb8fb092134fb400191cf23164e1a459c019058e223e8d5810e8ddf187438b8563093e1bbca48468f823e006414e82cd03ea1ca4163888f096612d435b871f0e521a3c0d089748d1f1a3c29686bb0d6e1ac430e83d51d0a11442d2488f80320a7408f82cd0aba14b416384b10902043a377c5f119c507d600c81f5059a06dc31041f5803207d41668fd48b7f3c241dc8f0a894b43449a641f580320a7445882cd023e18840de81f521a214b425840198a7e0062251c0c1094912861ac861c87ab1a3cae941b5a4f2484419640a393563b8a00cc1b50946047c00c855d0e56028c0f384a90b7e0a7c35c91968147006408f855d29a2128c00c81b5023e15744ed829b01f20f547aa851f0146150c2ae864b16a1028e395849d0a3e12842ae80a3065a337c8cb88f50c3a17dc1b740a38e561574377931b232e0fb41ff80a3077214d2377d17b0802049c34a8e1086e319341b843d580321cac2f283d48caf55d4252c90b0c39128e08f84a500921bbc7aa89e9036a047c00c84a50092195c6be81bf0536128c0d3910e8ddf12942e9811f036a006425280490cae1cac8b386208caf15742549557053e3d5435c950301ea36741b98656894b047c00c84a51c1e1ac439586fb0aba1adc9368d9c894f461452d832c894b047c00c851f036a1cac2ae84a10d1218842e185d10c3e36742eb890b07da0ffc16b8f9f0bf60fba250d2210665006600c84a10ba6129c302811f0a5a129407c872f0dde1eb61d980b502191bbe2c0822d13091286253811f0e520064296872f080637540da931b094201241c444a1803218740da811f094e14b439784030e52129408080c1037e242c19986951b7e12840d285f70bf308b42a14019894e182c39481b5023e006437d86110d5e1acc98d84b9053e0ec40808389012e4b6c88e8401045a238c3d64019894e182c0da861126360ec425381b50c22047c2df86ef0bf2160447184090032184498d8409097210040df804129c61eb63d6869313051eb68298f8b18b91af62f18c5a803300640d2849d1af917e630885bf06dd129e35e861f094e17e42e989d88e5f22cc39745f9894e06d44d989d9036e047c25281010f5a025c14d80f9139617e4447822d0e5e2592447c533266a24223d6c7ad2b5a43422fcc5b70bf617e4116872f08061b0486895ad111d26ce25389cb036a047c75289b3009218844f4c1b706e607e24d9c4a7023e272c25281010c4206dc14d80f91366) (ReplayFast.packedGroup 6 0x4a240158f551b26006c012839f050e0ca21cfc06303ce3d5406c802b1b26006487f86d90b720a3e14d86c083cf3d5406c802b00c6364c00c90ff0e8a187c01286dd1331018e031802b051e1ca419940639eaa0a3c98d80d90056018c14f9177034e079c07d895b00321ca434a90f5073e150c7b284e711c10e7e1cf8f65281e39fa1cfd5d906dd018e14791ab005603647aa829b2636540c02093610e52453c031832e851f00ac147862086533aa431741e781b200ac4bf40d986520364395802b0032079c497432981b21cac0158333065209e406c802b0e560cbc5ed8e26865303640158019233a4384015869701b1079e28881e681b300ac03080d884fb1c5c38a80031da6254213ad2d100050366015801904fa1c9429e892f04fa00ac06c89831eaa05be13a816e85230ca44c141b5809225ba06cc02b04fa1c943e6861b0056006413e87250a7a0a3c06c829f0372445206cc0d904fa00ac14781b900321b6439286bf036a181c29e829100420e2c44a429185224f7ca15427d84fa0a34015839f1061121e80f859b133d0e7e06c839f0ac60aa430f439f8ac60aa400c839f0c4110ce32a9130873f37ac14d839e81b300ac00c8487051a0364392853d1061036606c861f0032121c06c802b1cca0a34219448784fa00ac06c89830e4a006429e828f044215a470c43299c4e18ba147c7250d1109f606c861f0652036401580190dba09f414f86bf05220a3c252427d84fa036400c84bf0b6e011414d81b703763a9424344bf81b21882194c0d90c3e00ac06c84bf053e006423e86210ba612cc38d8329065d12fe00c80d9053610ce1cf862084fb036430f802b08660a7c14782910d661afc13e80d9094b006429794c30c420ea40de8f55005110ce06c861f00321b7413e80d90c4216dc4c5432985223ab213ec0d904fa00ac00c847d0c42174c8a084b284fb0a6c07c8101003203647aa923b0c3d09d6457862e82df09e45ed914e81b300ac00c80d904f205bcab9828d10621b84146847d23e60694434416f81b21ca4015816f016a389c197416f81b200ac13c827504fa3d545ed80b881b31ca40158332812f025c4d681db1e020f1477e4097812e03641e483cb20dd036677b83c51de9025e2c58ef880570b1c015809701b20ca488040fd82de468c15140d981b2025c01582cd00320d0429780ff01fa37ac94a40fd8d6e03f416680850bc90d068ad940f0805036604b82c701b10ca63338e7881b303640018327072e0ca447491f486530c9c38a925525a508e614c84c2812f025c0158567055222c416680190682025c0158567055208e204bc019059a22c40158097010a0d02097c16d1cf1025e04b82c7059a00ac310829d04ea1a54097943a812f00ac04b832911620b3400c8341852e06f40db87e90c3d0ca61668084812f025c11cc2cd0c41025e0158097094a1ca49379490812f0b3431082c70056025c1668019044614bc92594d911624b2435691df235646f2111c47d2499025e16686210e520cc416686210e52187401580970be61a64671871d053a46ac7494097859a0b1c2fc402b859a0b1c00c809706520c9c01586b70d5e1c5c00180d90226088c11c834106fe169429742398e2e1c5491084328447000c89c8319263e003438b8543116e0d041a28421081216943d183ff1d96088a089d13929860094a0840d9a7fe009420040bf81b2044a015c097065222c416682c700320a5c14e9221005606f40db85d30fd2187c05f8dd503e210ac297940f1c0208b46bf8761139102fe00c829700561734a7e80be83630bc403c9510817f025c166801911620a5c01581b7037a1fa430f80bf0b4605b62bf857d229d02fe14e80190056174c6f180970ba215a45ee402b812e0b1c93c829d052e0ca445882cd0032187431082790d2a1a4c6df91ab00563754234852f04721aec26d93688057188413c91ab0d2609d433f83270c3a1b7493c9221292213dc27385bf0c064b540fb802b0a8601ec29785890b3e138409d811f021606c40b68055097e02fa27bcde304721aec27b936884731b7436085ed2985088e2c98a00817f31ec46f89891dba23740268239044602fc3f7846b1da917ae85a83c7215116fe2f695d889ef15a426b85a2890b1b7489b879a812f0b1c24281bd0376025c38983310dde462c0474097890a025c166801911620a5c0de81b70fd2187c39485d30ba206ec19892d304a24854047842b26ee2e6a242c2cd0c421ca42428397237e0cc2242c2cd0c42025c394864d0e3e187414b80190662195c24291ae884b10942df83bd078e42b2212d0a71e0e0f048524097803222c414b84f7037a06dc0dd80970dde1fa416384250e560cc416685d10c3e4eac96944f7853a00642129145070a0a5c45882cd058e187431084f7036606e432792d30bd617cc24388b70a8513de212872b09ee0cc20d8c1b112ba25544af942712b11fa62db84868efb378c23e92d68ddf1c4c9b646578e3a1c5c2f892d2884b0a5c45882cd003210940de81b70b9a195c297940f0806121c30f87290ad2465a32bc425037a174c0db829d1162006479b845980f6378a212c29d059a1884394833108b214bca07842509ef46ac8d7445980320b3430e86dd052e22c416384592b06524443889091c6d116600c82cd053a0a5c23e84b30c3a1b7403d84f6823f)))) (q (q (ReplayFast.packedGroup 6 0x155c1b194f323a928fe68e94b31cf128ee1b1835d18dd28d6acf8398945f11cc3ff4a2d85d22cd2515cf430509288e0618f3e944313ec93e4a1d816e45e22c8c51d0b510e0e083838306e6164250dd31523f90c9e001832700c128662b091dc94271cac2ae85a50b5214442714a098b02427c84a909d1e060f0447149fb87ba16824fac1c519f927ce3818a4493db4a644fc49ebab920f441ca95dc93d31a7498949df8dc21b0415a8002882307a4208495d8a2e2002427c84f157d025604a921512b9276e9fc880293b326345b9911f0a0e1a7c8ea49cd8a0e279a4e1c9c3274e26824e5c7612245270e17482eb12f926e667e89b919f126ee24a8bca93734c2c58949b589f6349217dc0731b2e1c7417d497592ea29524d9c34713311ffe36687fe935b2efc1f58be08b83007c01085c09357080c04d82268f0f0d1cae741ef8f0e07ba4d3c2ef1c4125d65a18c53168625d2106c25f0419256632189588c6318c492c499d982a313c1f58c32933306946bc437d97e203fc844837d06da3e1a0e4c0ff0aca07244c5d1ab131305aca6a80a7130b45f40b2428780820a1a009c0ef0025260e978801892ff196c1f593468393006407f856515de144c0e448ed91da200a4bcd37f1abd23b647691228e871b3c14587428e6f1cdc174947692eb097c57349738c8218fc607496f92de27dc2a689d492df156c2a78cb492db063443a87891105213e1c9939f288920ce92b884f1065259e1db801892cb0d8c84d495f837206cc0fc495da4461a623e5c63d0f95213e3d3884e92b704a46e4495984be1a8a0e1c9f3038507260db81bd1e6e43441bd81c892ab040491d45f982d617e40b2490b921626d41758ba692a3517c3114909857e242402e494b8a2611f49d184b092170bbc173899e85570aac36589de85571b0c9ea86e726ba2734436886f0555242643e82c491ff023c069856891fb17f440148f5830a391a478c64712d90eee07c810100520d1c1dd48e1832623823b0c69f05b911c623885590ec105560aa842891db1b2c3678b6c8bf3010c2fc48e1831625ca46fc8df0c86191c62248df95ca18fc56f48cf8326062c4ff48b38d86141c23a925a8ad3485481344c5898a15a457348b1a1b210a22b4c4c50ad1225676e901d078e408a434c64d10c70dd4aad482186c64d6421f47ef8dd221b489193bb0c7e2d123f4ce050c591f362ab93b28f4702341b58f2e8ec3152c4fc474586da38f2377c4a90d2d179608a8fcc89ef179427b43c991c60f22356c9bb23ca270a34bc76712e1199e2738bdf0e5d195e08084a487933f3c80d81151e1d0eee080933a85970f241dd82ca8793429478383c321510eee1e483bb1e1118ae9b9862b214e0efc852462b87760f1485645f98bf205aa1a0ced7068240222fcc093014e45f22f5cd450a96341a2f2c2e905da2e9a2dfc0b726c913de56782e715cd129e25384f71ac5123631385771d421d34246459b97d6310417a8b8a8b1734149988d0081bb03746a7456985de25ea27bc63f0c8a3342270d1b5171d133645f81e911a5131617882ed136912fe0c6818b187d129e320863f19891296868943e87db42cc82b862b21750e7e85a8f0d078242ba1a0c3bd20150ca62f58f0c85bb1b148a342d790c63b5a165cf0d077a42ba148c7df21450a0e23a90ee84e34a9c69a42438a0e326a0fac65b1ab505be38d8166825f04bc32186410c7e2bf2097c12f16621924661412f8c8a191c58140dd9a7615b468f40d99ab235142b68d2680c713ec2868ca88057503437440198a7e006401580d900c6037488b8561220a375c1858309253a034c05c857d1cf1037600c806301b200acab0957301ba1c4c1488f6513064ab419f806b025e09e434982dd0cfe184498d895b08f20c6c09383ff047601342698de904d20c6445b9326825f018c00c80d90056558406e82912aae260c38986e1051a55cc09781bb0c0e500425382c5024e0c2c18492531b3234aa097c7170c3604bc0fe81b3043e207416b83a9282e0fbc25b83ed106e0ffa097d4012636499206ec0d901ba07d4015806301ba4484ab995b101ba1ca406c80632aae03dc00c86e1051a00ac0978f65099223d2097c01900c61b8406e872901b2555c07b828d2ae600ac0df88f50c3a136ca1893d681bb018caab80ed00321b8406c802b2ac20a34ab980dd0376233c09780751b0a18843928f6509ce186c0b788ed11fa23c45ce88fe82df0a34194412f80c60a3400c80d9005603740dd81e728f6186a06ec0d900c6555c07b80190056558406e93331d4a260c752940f0a5e17342e98b4d025e136c116412f80de01cc7c488ba81bb018cab995b100c60a3400c86e101b2555c07b88f50d7653f4165862080c70364015801900c6375c06e91c50afe39e206ec0d90032018c015910529b2088488b9105025e375c12188010506034c73c8d8d01ba1314266829b11e9018e06c802b0032018c35c829f01fe0a440b7861103760d020b7c0190056036403186b9053e03fc148911b0e2605bc0f3894f04e21ad41d4936925f646e20b7c01901b2018c35c802b053e03fc148911b068205bc4c143418056018c3898688852314bc1a040638056018c89081bb05210ca62df836e8523188431781810521079e0d981b91691018e06c806303ea00ac0f387250666036403181e70e4a) (q (ReplayFast.packedGroup 6 0x167e58fc7000a20dc7e445b98b7225c6083802892ab470c97685868fff15742c8468989c61ffa300c6431d4650ca184c1a10d1109a607c895484671b7c46540fd8c0244840848019051a1b841628309020e1ca4aca95572ae606fc96d931b034e45f407e8d83080208cc093833284670a345a694fd09b60f9207ec0190e5219fc1db84050ace19348a5871f01720cfc6f3831b07fe10d40268233063209a407e88608c030a3437082c50e525654aab80192ae620c4289847d1326180489088672336009c4b84a4188ea0d7a51dc6c515811b4636d86d10e464c42368c28d016202b436d86d10a7a11f42c287130e361b049ad8e2f27e928be3818ad094370a3450d9169036608da246c6c50919286e14691ab20e62174059810c88370a348b480fb01ee03048394237846e106c4654237858a08dc8b94a19a8aa0e124f8ceef03990b0e26482c293bb0c2c19747cd88ea1f32440c881071212c2352c45f1f4d123624686a50d4e46642e249d999aa0d8c68349d19476514a4bbc129176925c6a0892d092c31b1470d48cb81b641ca3ffd2011d111e0eac283648e8b01cc03782268da30074056810c8d1353dc52d869886f3022c1bc8f2e8c03144c23e804503f21d142ff83a1225e4d122a8d1f1255e0b12279c0b3016a19f2237c6bf1e690d5609780c883930e2c4b89464832b159c044932c825f006437280c7027e04bc39481c90ac2260c4ae8ddb1cf24fac373886d106a20140ca92590aa1065600c85890cfe0edc18b84050c9a11a41fc820307fe0c6413480fd032a1e0c23741c9825e1ca400c80c70dca13cc273860117e2159407f8355095e1b440e486b710f513ce00c80c709e6159407f94891bb61b9c436886b106a203c4b043558e5219341ba90f6825f031c09794d3018e1b941aa812f0b863f8c4c186ed0e7621b42d788050aa334045208cce825f0d5409781b9036600640638601274a2fc42b280ff21a23cdca4483571bb639cc374886d106a15449e9460185be13ce1aa86ed10da20d492c84f28aa31914669412f86aa031c097856116721cac344829d1b1a024c14388ca825f3d543728355018e15440e485c3025e13cc8c78c428aa3031c37283550b8604bc7aa873b0b5e0724279416f80e205ba1aac0c706aa02342b38e2b02ce03dc07d8071053a079c01394ec8917023432a872b21c6505c8894355818e159c00c86e506aa1cac4c185e11cf24fac6ed856b0dce21b42a888ff106a491492c89771a42122c3ff455186aa031c00c8e790ad61cac2f085670dca260c9f58b13145e2c7a1aac35510d621b406380190aa2139c30089b986ea4302300c6e51612310c3ac86cf05163e049f888ff0c0232ca2a8c35510d6203c4368835003215444c98961a4b225824d2c3d90c0525866908b931aa650946a0455186aa21b447f855112ee258455f4977906a49647c08bf892c31b3ca458b408aa31544659826f165923fe41a92591a01232e8c583308fdf159c0b2938d253d0d5637686e90d9e0d523ebc3dd23a51d66286850717851cde95f92cb02c91c1650c8a1b22f913ce5258cce86ab2e2c621850909e62d7c4c98b7c84f7191c16e40c7818e0322136cc4b26162ba2063c0c7003209b435086cf1bb626344c9831f16e609ec62186ed10da20148a9427b9bb61cac2f0426d8dd221b441a925904f6031c136865500320d542b18375132610c484480ed1aa628448b18d2086ab284468093391a8109ee063826d0caa157ca468a1104f62fe2136c3550e0a523413647058d3e1a743678abf1716263439b86470aaa0b72136c35504da25dc38285e9985e272a136c5e906aa00640638993232a1ca46ea8c2f17f2284413689608bd3270c1aa85e90e0a107489189f113ce301467847058e0a1c2c3f745e98dd221b4402883506aa006437285c313ba18344dc85e90cd3191c4e545e9961225f46dc8b2286ab0064063872b06aa1bfc31c85e7291a1a84367898d0e6e47045b945e78abe1642223c04111fd0d5600c80c70e56157c5a08a1127ce191c178841d2ace1644680427b9b3a49240948d4084db18e432387d7164107ce1aa855527b1031e064827b018e1c3454340c791962a4431f863900320c5c4d281fd04f629d45b38a490d9e18343748cc910e607142d687910eb2179c0ee81df0bd208c406384470cd207cc13649a584f6232c4e889a51541274613d89d1151227642e1812f11962a424e8c27b11962744550d19315212746386939d13a109ee13d80c8952f312c1778a0a95234f0c4e54a538bfa272a4b6c2f105b909ee465827b14a62a4434f85af0dd235cc4b68a1094a72e2c5298d5295231914286873a92db14344b6427b84f62a26306801884f719149ce940d04f635aa543cb670d9e43ac2d78cce9197232c5b386cf291a333a4e8caff05e227424ecc9d705e22c1a465c0c911961b3c00c864525521ba42d7886d106a172c1b189d3139625dc0d981b91a02250425248cb80321914a1689cb0e6e06cc0dc88cb094a2762541c3632a2929f69dc880293d31b0c3e187c513d218b2538c55b139529ae146949c8beb1b7c2fa412d85d604b2534c29b24651ede2ac87b6902b153c40a4a59819a4c9a52ac27916fd204e577881286bf155c1af4a538b5e4f32526c25f0fa9292e6a9889d1a012926322863f19a5272e20e89ca9483) (ReplayFast.packedGroup 6 0x1d4400c43c38da62e5a1cfc39f078626f22cec6c30c26181404f8aeb251910366738cb506b631f21e7c339081a0f3c3a5807c87e706342aa859c87870f2c1e190ac873b2264037866a8637198c1f9427d923a0e7484785e3205d09169c28b348027006c13e8013048a13640014245803600940139139282622da009c01b04fa009c0098c97048a18949488479072e1a141ff42458e260c6c47486790b4e09dc00194bb07a20914198431b8d6a1abc0128479101a180c1d4834b2c2e000a009c3ed0036004c2a1860b16be006c13e802703ae4dc418d44d980320c3213ed20500ba02ac8c5827c8027184463e8085138e25dc00943ed80320322009c7131f3a004c02e860524290f8e321943285770b240704295943e3114527825f15bd0906ac985a082c7288417294c8813f1ba43658c8e80bf06ec976403585be3b1200bc019059d004e309864b0a621a62002c05f0482027c4b6862b040600ec15f853f227601641ed83e30e861e1c05280a701560ac415d804d04fa001435d80e722e2378c26c8f35216e168c0cb917d02c63a5c4ff8e551f9a00d40094005840600ec02c80ab04fa027c4b6805f22760aec15880a50e8609041f1853f07b6005c25b81070d8254ac2e6931b03fa001408b862f1f21005e02f913b048212c4101803b00b202ac13e809f12da0aec15880a70152005c12a862b021a5404011802502c61b042e681bf058e0a543df85f1044e456438c86550b524fac1fe83ed11a10a564b6803b00b2029c086809f05760ac410180ab04fa1b042e6829480bf0a744b6401792da005c02f803d00b203548358117053a3efa02fc09b00bd1d0e85a81171f95004e08b8f9100ce103c009874f1dbd0f8e85481171f8d017e00b809f12da080c7bb8e4d20ca41ac15d81171f7e476406d8f15014a41a46e0906709b634bc51c401787c646a4101853123de073402f90691eee41947df80a7002e103c76f874f021a48bc90484b71b5a419a1fbc71907ed027e4b6829d12da18ac167801907c625b431582cf01360cc4101809f0e5635fc74b803b00b227044c389ff0e86265a4e0d12f216d25b689d820320fe045c7e0896d23dd18ae29f862b040644ec4b6c3db048241fc7bf907d20f2370483d47ff853a027a3c3d03d022e3eda315c2c90c56080c14e943a8c57080c3158723007614fc02c8523294a029c05587ff04fa168c8b3829d052e562408584b70db2185426f8787235607f400281171e6518be41b90ae8c5718bcab840138fa642a431590af06ca0cdc0094951822e046c760492989a6043a2fcc56529423eec24085f8911f44cc030445d88ba3a047c745f78b5a191c4b6427184e2347226bc3af0bee44b426b857090e318fc4a847f18d8e4e82209c37b0ed5084e3628649106a1e7431692450826084a3f3c30d0005128623e82290ac63b3c7ef8993190624a454991ef00aa00648ad80f9187e233c76b831909420b3a3d2c3a70dba1e6a06bc0152b0621c406b46ad881e44240d443c9808221ec0df42cb8be639f2142c437080e1f9a0b5c10f0222005c0538058824b02cc053828481c3006416786f90032038418686b90d6a1adc16782cb0dae55b496f853f04ee100c1e885052b95038600c82cf0596181c14e8019059e038409285650dea1be438f94a1218211fc0248389084e05aa092c019059e0b2c36b82971cb2006416786f9053a038429f8019061a04943d283c907a2562447190b88793006418683292bb6572c3f8950c824b158408781250221038600c82cf0df2006416782cb053a181c070810f286e005c012888081c3006444782cf0596181c14b853f053a1ab4087943701c20f22356c7a500321ab24decf09077e3c2a447c019059e0b2c303888f00320b3c37a82cb052e182c36b8a3702221f04a1b80b3014e1c743608a2b0f7e25aa3e0d5890b411af605b8d80879344ac11642cb80320b2c29f830d00060f9c13b89eb0a690b2e165801d021d0b2e00c82cf1382291c390829d059651541e488650aca262a1e4c019059e1be45238019059e0b2ca2a89c1070a0a5c29f8a290032270418683d1148e0b3c1659455070a0a5c29f92ff0de209fc1e487a50f8242a4786903d215e076c83582870d263e4485a90bb081e1af21e4c72127d10b2e00c82cf0df20a5c00c82cf148e270416583c90972560c43886f11c6d0f26070810e85970a7414b853f00320b3c1658f3914520f4418683c885970a7414b853f00320b3c16587a514521ab61e8830d0bcb40642f28f0c85970a7429f8019148e270423482cb07a20c346bf8111014e4e1c3568e9713791ab68548f570d590b2e1658e2d0b450f262c083c8948f270430d4a378e46438a070c01701c127062e98019059e1be400c82cf0c220a5c29f8019059e28a44e042cb861a0b2a514c22d0de209fa4e0c673053a06f40db9225101a006418689c085970b2c6f895dd2b9657241ca80f10a0a3f4a4e0c3d1298e42ea3e0ca611452291c51b87c114b924f64e0818d0316300a14ac29522a10a46339858101b20a42222d031088a40e2266c4cd12792a6602c82bf23060b122dcd169008a06dc2dc875e943f287c12e9160943f287c1308a98954b159c1544aa19812317c548c9c715e609743ea42378db60a348b481b7046d2a1e0c7950894971b6c50d4147828e3f840a38ea71f49))) (q (ReplayFast.packedGroup 6 0x1b847f39039018a00b40a1803d00ee3f9c07d956100b6059c01080750ace40cc1e785cd071a40ba02dce25034a28e471b8353205e0f3c819403d80a220c4254851323762722007c051023640dc0218445001204547da80c502f604ac7b3800f027e361a007d501099235fc06d8051005a12dc3708071206238940d28045266638dc433902f237607f4795891c8017482448e4009822a00f2003d03120523134afd800f2412028c1cc4001814e001c0008f6701a20a344b64001801640e47fe90350b2610ec18a80bb00ce016c23387f90fee1ff491886fd014a3d7403e8001005a0024771809b2056095c04040a5814a3ed47fe80a71379016e81a840f00b640ba052d035001640e47fe859308760c5405d80310296015c817805b28f201f202dd0350156101420592132065015e20794791109002e271800b205e40d426f9031099e40dc6e080571ecd002e81a800b087a10e44e0903a8017002c26790368017002c27380070d661afc15e80e509be530a005c00b1ff900f614d8fb4801740b40058ee3007a016c8d4903680b7002c77180d5205608bc02b8f6700ce12dc0038315206a029c05281171f6a137c8dc903129f2013c19a8a3480af03447718ffd0017133c00540079ffa001c77180a90017046c81b4007814e03447b38ffd000e04fc0a58143132e3ed2003c0d11ece40d402b902f081e001c81880d52056002c18a88850ea61ccc1d2903b07b6137c1654057800e40c400580ab1c4a0d0c1eb84d6800f03447b380a9206e002c81a80bd205e016c81a84391ffa03447b380a9206e0c54053891f0ff61fe490492311dbe3ed402b8007073212dc8b9405781a23d9c02b8ffc817b3ff40688f67062a40d405d840f0066247c3fd87f90fa648c41b2849100fa12247da813f25c102a689d80430015016e202840b2b2640ca02bc0bb014e3b7c195807c80873ff44c38ee28017010c005404787b21344263923e808740d481c85931ff9002e81c805b2062002c7b38ffd00ce013c81a843b062a02ec0b98043001234e43fb804708ce3b8c202840b081e40cc817803d07c2066a021c04300ae3b8c06a902b04564d2c8144057a06a10ec18a80bb0156011c3fd8467080a102c2079033242640ba023c051062a40d405380a51c4a482408d811512da40dc7da80db22e612dc37084c921960cd451c4043809e40d421d8315017640ec021902b01aa3ff4771804720660cf4205846700ae1fec3fc80bd1c520c6a023d03b008640ac06a8ee31ffa013c18a9035014e011c06787e50fee207c0548104819f010c8158ffd01aa3b8c81a843b062a02ec05586610d5a40bc05e87fb08ce101490940bd862a029c9048f41015312dc08a8976808f3b8c7fe817300ce40d421d83150176029c0048d390fee482408d8467022a40dc2028fb504fa011c2548345070d010e033804f206a0c54118868514b23ff2005c05b2062013c81c8315206a034c8158ffd001640cc0368043207608c43428a58808740cc19e8ffd01a640ac0688ee3009e40d481c83150cb202a4021902e815300bc14284070ff61fe402b87d31c5208ac1004043a06601b47fe817301a640ac0688ee3009e40d418a8043205208ac05e80a914b1010e021821925b902a62eb867f2bed002e81a843b062a02ec055800b08ce1014695400b9ffa013c81a843b062a02ec3fd87f7241202a4004882300163f9c1cc84b72a0102a6069902b015608c4115903b205202a41fe80271d7102a6069902b045640a4118903b010e07b202dd0390152016c89c903280b740d421d80a7019e1fec3fc87d31c5248c402d902b01a603547b38ffd1dc6102c76f8fb5023640dc269917280b740d41178231045640b481d805b1ece07dc92788850a7604fc0be8fe680b70344771903b062a40d402d902f005e101c19c82019b5e18c41b340cf862a40d405d84670816101c7b3902f01a640ac1188200815340d481c843b01523d9c06880d32056033c771804b1ffa40d421d80bb0fee208c08d8fe71bfa40da067c315206a02ec23680cf0cfe40ec2f995f6815302a47fe420180b640ea0fbc05b205d02a60339035207210ec18a80a911e612dc47b80090096000477180d5205627ac8198a2303fa08040fb902893d7012c77183db0a6523de18a9035017602ac3fb8467081e102c817903307a614cc81b83d702363b8a479d03902e6019c81a843b062a02ec47987b90fee27fc23348f3862a012c77183db11e623dc446c4d30b450c5681a80ab1c4a0edc4f59037078a0efc817903106860eb4446831510a1223681a89eb206e0efc81883c5205e0edc446432b937a3ed218ad03513d640dc1e2902f07963b8c01e83bf20620d0c05294f91ffa165406a85a3062a0cac2cd902c93ff101420583fb206527ae4f580ab13fe40bc26983d2862b029c05480a529f20c524ffd035078e44ec77149eb876e40d4051903107724a3c817419b868a066a4e0c05b206126f609f8143132f382c7f34987822a133c9a78fb484fb3b8c7fe81151f6a45cc25b84d304fa40c24bbd1731f6925b67fe8ee3022a46e47da48e98d8a18fc314478784be43223a8c60f003117168e685c48e931ae435782c9153201823a1c3cb0e9119ae9aa917c8c5f159407f90888c57392c87e41a3858e068c95691f10655189616486db003217c43078a1a8be3) (q (ReplayFast.packedGroup 6 0x7b6280843f06c61e7a009c01323cd06be2e9876a833735345c44187a7561cc20bbc805102e02f20b1d1fb1fb6101c417414b9ee22a9a09dd2ff019d04de37c8ef0821f0b2436d828d251e018472c40578186015a057c5af105d025e2b1851301fe46b204ac2931c79017e889820302a9003e087812700be184c0a5800f012a06ec9f889d3299a276a04ac019037626c2007c1630dfe049c087805f0ba6003c1c8814b0c0a02bc309864b0e4e00640dd80950bfa04ec04b859d026e01c486a811e82771c2c15541378e4e043c30986050296017c2e6812700320324146864b037602540db81bd012e04dc0838f35020604ec6e84137821e017c309801903761bfc093860502c617f42ce80970d86003ca6d86ed026e21b49ea83952b3a18f457b416380be174c3098162826f017c37f8605021e448c31d8cc8824f18443de4097829618443de89e70c221ef4087805f0296181430980970f0221d45058e4122d9025e04b89d706b6272204bce4113d9017e3088136808f03c40c5955e801f061c0cd86130c0a003c01283af0032017a007c1870e4e025c309819b0c2205dc3028e01015e043c52d812723d2168c325801903760254976931d0ba6011c9998297001d066e0cd864b204d066e3098097111a0b2a0c3c0970b46061c14d814b0c22184c29580af07de1734a7e418782961844309852b015e0fbc2e694fd030e402c77f81151f85061e15880168297025c0a5417d941e27dc1f589d482ef16948b285a2826f184c04280af012e043c09b814b8aba4cda09bc96f27e200640dd84c5167e168c27381370296339c20680f10aed052e59f84c50296307c6368b1114fe09740c5805524163644420414b967e1314883413792de271c4fb89d52752279205cc06f1202047c44d400f819235bc0078000815f184c32587270c0a14c44f84097837604ac04b864b0e4e255430280af09e61a62057cf1f0d31025e0958137021e02bc05c8605012e297c2bf857d0c961c9c30887bd012a066c0a58479286a174c2e6817d1c863fd466a845d2155052e3098530812f192c30286130ad207342be810f015e02e430287270c961a6430887bd012a184c2bf85cd0ba619f4127943529ea08240be80c91fea052c55484252436132c7358329052e025a05cc57d0afe192c13980b90c0a15a205cc6110afa15fc13987bd021e192c39380b912d6092c34c40af8376184c00c864b0e4e4c7430280af0d3104de09b86590c961c9c34c861300323d4209bc17729d605dc08781f70afa15fc139819b035e04ac3088613010a488c0f686051ade50d433f8589030e04d45e680251cd63c8c09b829b060627520c3c6590002178c849900b21223cb44ce806d019a488c7c1840b199a24344ea8663030e11aa0fbc7270c0a184c71681ed02ee066c0d786111ade32646938395232e15742cf8d0709d642520f6c177033606bc09586110e4e181430981f71c5a07b42cf919683db07b464c41f7859e041c99941ed8a621b8a0d7c613021e50d432587270006061400c8e468337184c087943503360a1c2988274833706ec00c92ed0192470c2e6817d8ebe161a0bbc7270cb2192c34c410f8c221ef42af81bb021d05a64d68bf6815f02bc058867c829729948d38c5f15e6271c604807904ba36ec5484143a9e23bea095c6130031043e32685d30c0a111ca4141059406047c57640e5919e315a06ad56d286e4a7a069c1410366195a068d4351cf1033e0e28000818b062c61540bd88ea05a205dc85f0bc654ec3ee40a9995e1392052cb951722196c5c940a38e423d92040c68f275901f636d81b9037633c43a4807d010202940518a1a814b0a340dc874922d201f405281b31e6a1e642b7892e8103183c04040a585f64352051c53f037206cc8b4828d125e03dc17d856f06b22d2479a834d18c6149c504408180fa33c4339858b1842064c80a407d83721d2436d81b3037645a41468cf10e42182c30b91672276292c261807d1f3624bc5a48caf184231bc0c9834080fb06cc0dd828d0d26296c16281070586060496284d326f2170422b827280eb099431f8e9f0f1e1f0c0ee95592501016e97f800080870b1c890403f8cb60994343403da2e6043407384b080674fdc59386431aa100b636583c2801f3c8c53981c516c9002e54089f516e500263a583f0800f36b4019840f0f0500067fe80071dc6000489d9037022e47647da400780a2045408d8fb5206e036c02190390012001c2698929021a540411980b51fce214cabb902f206614ec2209034800f0024028811b206e010c81c81151f6a40c4222800f0016001c4188489095240bc8dd802f030240b47f3806902e6036c062804b005a48845ed92ad1ece07f411a8143243100b619b802f00d205cc062804b1c4640ac11781771a721f3c904836506d20e641cd8645096e12ec25e810f12c20a8416c8300800f06040598445207205cc06d80c5009604fc07f802d000e043c29486db058900b609f902d1fce01a42c485611bae059c942902b063a2152003c051205a3f9c222804b1c4a12dc26484d5035e001a005c00f00a2046c81b8043088a002481c8173022a3ed406d80c5009638944b6810d0dc212dc26494fd005a3d9c037803f1b6e01bc8188e25034a34f4433821f1c6e40a4815902f2376002c747402d9c4a036c08694fd0992) (ReplayFast.packedGroup 6 0xc6003865505ca14440a7803108420fe42d140318152053c0039145006214441868543010e03247fa82cf2a4241fc77d83cb20f900c600386550aba10ba003c0a9059e001c0a780a900fe12a401880c90122150a05fc5bf0626060471d8e431b1d02461868ff520f641fc1df907c80ff01fc10a80a905ca07da03fc007012208540a780a900fe32340638c9880ff053c7ac821503fa12dc807807f20160efc41b90110dde402203fd00f006240241e284d3202100c61a193ce8013030c205800900fd001e25b80a9029e08548a280bf059e07dc7d480911eb2134c8058007201a0cf401881fd201e030c205807f0e9e4824865853f24c1001e0548215228a02fc0fb82cf0122134c8058f59096e12249f69009000e403a05fc14f1bc6560c10a80a901224514113810b016a484c6bf81f7059e0c0c7d4900f20263d647ec80bf2019089e054814f1bc6560c5624091842a02a41138091014e46e2113c0a9059e451410a814f0152362411381f705ae150a113d5831b2a029c085421581fe08542b28164842b02a46bf41f781ca031c78b417d938a053c91e834882d3352c0e28b86829f02a47aa81b314f2053c1b6837b06ae089c4c980a908fa38f49cd943f129607dc3f6860f279215ac16785ab0c1a05a40978a07111235220b4cfe327e24f0c6b385c9105e20ec3bb821502fa0bac0b442159ab235dc3e88cd483ef06cc0a7836d1c7a522438d871d129611f49cd8a7906f6089c4c980a913321b64167821504f21a6490a81f714a908560a7836d06f6089c23e939b13321b6430c41f7842a47c4198414f8a2602a4763927f0e3a1c6c0fb8745029e0e24167895f03f30e84abf83e4829f3b1c38e81f70e8a49fc38d8513053a257caca814e83ef02a40fb851303f21f8c13c91b083f302a493f8ec70e360e24167809b008a06cc4c9927f10864cfc28983e507f60e8479181f90192243a1c4c29d2341089e28980a913261c5c76393ed000622bc357847d0d721ad496f87a5179a0e92054c47d051a06ec11389930a2602a41b683890802000c1a2c0490dc2041c1a282b515310e2614681bb044e02a4370847d034a26cc0838e3700920db489487ed021247cc2c291450aba0a7437085ef058a569c6ce8221284102a628986e108fa0b94763927f0e2e01140d2838913320e84054912f231a0f921c4c47d0fda38d40838109225216121bfc72910c9089e0dd822706fe187215ec2bd00c1089e0dc8107044e0e2432a8563051a44c491d4389875211f414682271c6a1b840dd837f071210fc25980f924ce111221fc47d051a089c71a83a90dc21c7421f80f9088b28e414e80ad0e8a006495282c4887f089c146847d1c6a06ec1c4845887530a3411385ef23e5089e0dd837f0752112c11342b3853a12ca113c47d0e2e14fc0308227053a0acc76984b2844f11f438b83a906fe06ec22280250a7e018401386b50e2a1b8430192b91d720a7411384b3084210fa222c44508971ad437080ab039a018415b84478c0619bc31044458bb2041c29f843e87531c5c23e83a9088a134c256444588fa1c5c9df871503760e24898847d0e2e4efc220c1b312e10d1621f8345282110fe03091af00050176030918300b9109635a89de86ff0a3423e8425087e0dfc22087130d6a14f49f689de888310fc212828d0b9e47ca21fc43f051a516428a847d1d9e1b843a482c90da20c5221fc4250a2a0a34370847d0e2e12ac1a389990c1e012444044258a2a4fd438d9166881f0afc03044078b5a09ea1fac6dd090509362e98e588487410c8248f6b106e411a0a6c71703a6100a031c24d26120cb202fd19500be139c3dd814d15de06ec4e1405f829a003c03186ff00be28844da863722461824a6d414d87ea018c0a687bb232a017c1218a2109f6246c0a080ff25e5090e31c89ca829b16bc37f805f089609ec22587bb06aa0bb40a690e91385053627d8c2c80c713ec690405f80be05342a684fb1959017e031840700be36c4510414d829a018c6d586e910da20d492c84fb1a19053602f8407029a13ec685405f99ae1534121840f00c6151c27386e519b629bc32883770c12017a207ccdd00c652bc247854b1b5639ba206cce50a9e2782203c4fb13de153c6894063985e5014a33840709ce13ec684854d1372018a203c6e50a9229ea1feca0113de15b44fc43f194ce325c12f8dce87df08ec05d43d98ea241c21ebc5150a420aea1eac23706510f3e38182e71c250f0e177884124150e9623e879a873323842ef8968872b2fc431743418db20a641a382c909864f3c25c8341090a186a1c8c2ed0c8e1e74ae28e9e870f1b1441f437d8a8e16a21b4c55d1d324fca1b3c64515050d961328256807f18dc01f43538c7e0d74352407d859201f21a0c6b108fa0aec37d43358a3e0cd453a855b12c60ce628f8bf101fe05042fc43359026254a195d4590e3614f2194c2c914950c7600c831b8c2a189218ac47d034a0eea0c3d275030d001e1dc8006860343a44c142fb8aca0df2125c54d049508d6176823485b30a841aa42c38a96125a15ec03b12110ac61ea862085571b144b2429b8e0222ca14bc5071b950a4e37f87ca850b0a34a4b427d8d6e5182099c54b0265095e320868c849f1904a1e424b8c764e4211ac6431b6508ae2ab88208433193445842018cce503a0fbc51327f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c453406785d21802032c28d058e4ac2026c2ed080d012e026804b03c1008e011893e80c70d5c1ca402380c624fc011806900ca211c425886f0f0a1ba437689330d421b2c02f893700ce244486f892480cf139c011860904522414281891480cb008c032806d00ce01ac0ab8637126618cc34f86e910da1e7411a80f482af250c0ab89370c0a24ca0abc06d00d616cc31989330c7a03d60dd88c281d718dca0e406580ca03ac0ab88e681d7008c1c988c880cb239c03280eb004603d40abc06900ce01ac163955703463db492e8fe881eb04bc49940eb8256250a032c8e700ca008c09780f480cb21b43ce80eb11ce21b441a80f50c7e21146cf88bd02ce0194034806d00ce55cc16395570366387c2e389370b56037c7f9925d1f09037e36f80df06a200a207ac86d0f3a24cc0dd88c301d7019c035864301d6084417488a281d7019c035820c80c749646ff8d9e8047018c473802301d6230a011c8ab00460bbc034806700d609740ae80f5041e1c2c0ab875d0f924a6a0aec18b004503d612987c72535008e011889e81d7008c031806900da019c492889f11ce0bbc075891508ea03d2075c94501d624ac3918023113e018c47382ef124a06c4034806d00ce15740be891908f603d60c5881481d7008c44f855500c6239c6d081f70ee103a636293248047251403180f500460b2401180e900d201b40338f8503e63fca011c8d5004603a4473830d0fce01a4036806700d60b9c46188c905ea0b847fb8f8d0f6a057c129875b046a250c39091971266367c49f40e98046538c074924300d201ac47388d501d60c3446482f51fd503ae034806b05923fa2074c92b00d603ac07490030326239a074c02301d201a4036806b12562ab447388c311aa1c0c17187b50f2a1ec43ad87c3127e18f431983210d36163434140e981d603a40ae81db03a505760ae81d483e70574a1441db80ce01ac1648f6c83ab50a40e9c8e711aa0bd446440eb8046538a074c02329c601a40358fef00d201ac7f6892b0b263f5a011c1d301d2008c03680671f323d847ca8593125503a607481d3234631ea074d3551b8e07cc0e9806900ce3d3447388d505ea23241648f4a8047060c0e992cd223a01b40338dc51ea645f407480eb00461b042c2806700da01ac7b980b708aa11443df89371b1607547b441d383a6379c04681db0e422194a33806900da019c4928911122a366c40d8757043a10641b1821a843b191410dc1bb126507de49287af22aa01a4036806b0a8a235447386ab29c1074e0e9872103b724ac046806900da019c48881db0aea250c492891514c636946cd41db80d201b40338943124a24645318da50b05074e0af816710f503d6391856101ea059c43d872302ce56a42b090b103a63cf41fd8e8b0e46019c035943527da3dbc7ba85a10772148c47d88ea83a7059c10d94de82cf468c6f340f58e4601b403580f51bce497c71f817523d103d603194a701ea537c2b081670a320aec2e88b391af9059e2b0940281eb529c07a80ff01f6537c036806700d617541c2838b083e109c2bc8f7281eb03fca6f86350ac2529c0e980f502ce05740fb88ab03b6087434a828083b7076c02a806711b9076e036806700d60fec7b98eb50a72076c7b4421d80da019c7bc8f7d1d5e0ef41fd8f7a83ef019c03591a711b222e453388ef11d60bb412e95bd0fe1059e2b081670ac2529ca6f87230b52146415d806900d607dc10e8fe883ef01a40368ff281eb1584a5381d301ee537c391806900da551c32693e90a320aec0fb80f508463fca07ac06900ce3d4c7a78eab1e9214cc07a83f083ef08fc8f441f3a6be19aa0d8d31f1bcd018e4a28725059a1d4418e8063126e232406788aa817f054430e90212ac205446b78bf51ab602fc6a7401d803a00944af91aa834b391c18482c482a3292c39091670db644ec0308151051a45a402281f30d76219c0d288310ace0e3a0d2c72122ce44ec03081f30b5645a4076815109ce06c40d241f3851a53f20d8c72122ce185c89d8151021e134c1b741a58c2e321c634844d18b504d60548328818702a49b140bf9416143417587031f8a18e46b540978dca02fc09a80c30c8e06944368835012d02fe09a8355018602fc32381fd0b864e7450586df036217f42f441b1851a00648d582c72aea264c83941358c8e07f409a93c31386272a0d2c6ed09ce456c8ca41358b86030c07f856503fa262a04bc56501fe172c1ab90c1012e47b2061d4670c8e0d5409a955701da030c17487590dda1cec43686a9100a26ea09ad5190187519c33440bf827e031c178864703fa170c4e5854f0aaa0a3405f80192aae0b1caba80c3033e43aa061d4670a8e031c9ce869f0dd221b441a85cb06ae3b1c1198d4e817f0bc432389cb0aaa153c05f819f0dd102fe43688770f2e07cc4d48391253502460488645017e030c1788a708187024450086450aa6294a05fc09112fa19142ad8a5281232cd454d8d491892281c0c7825d253652040d840878a0e13ec53b407f8c9a1a62018c5110b46157401880a90a2208a4172814f27da1f9c00783730ca60d5c6389145042a11f403f813509ba16dc0d280df05fa00a203fc0c912de34fc6b8807f017e242c7fa8c99010e189c3ab8cd51a8a35dc6ba83eb049d021e73d8e77077e39c203fc0c91b120c347fa839f1931) (q (ReplayFast.packedGroup 6 0x4cc91a401d80921b7c947828d00c20d1c12685f5003a4adc00a8028826702a4296410f821e174c30d408180920202087c5d30c3a0b24390810f0a7a292a090c0e50732025c78b40158092007c00a81bf0ac610ca058c0b1004a0d3c00d828d0042009c1a5812100063cd41a682050f590486058834f069a006c0128021004e0a3400c82b500ba3cd41028a1d076502c609082b525de02c429983ad0762000c05a85ed22e102c609082c9026602c41d5861d020e43ea099c3af20ee0a3426d912a824314fc977828d00c204cc0908141027e18720a0c7210c16459c26983b082670184099861b027f0ec41d780b10b7104ce03092ef051a048689585ed0bf6319c5d7818109b60432067cd071ab2285c0998bfc8133312454e8c2080af02646a2812118fe04fc18d8c350c1e02646a2813f024231fc30b8317019e2c8c0dd8d35026a015c674413f827e02646a281210c1e31fa09fca8d170234ec0ab8c35013235140908c7f17c60bd41738dcd0f561f1494086171a85026609f812118fe02643658d3b02822c8c04b86091a69050604c86cf1702370c350813f1a62048463f81bb029e34d4674946700ae13fc61a86ed2aae46944364099828202620b3c1b921a105060908c7f02ce06ec5918a8d024231fc12f86091a7642fc6a0413f951a36ac0a08d4302fa30d413286e910da1e7409f81bb164635041058be281331ba44368835013234d20bec17d02ae2e020bec17f1a6a06f40908c7f124e06dc2528ce9151a05046a181bb1646097c6d595570dd20b1c07688730f22078c00681f10b724ef43a08d128283003c09fc17f1a69048654681411a8a06c437688730f220edc00c8c350242116c591412182820edc00c8c35151a35140d886ed10ea1d9402a813f13f2062c090413f828235140e98b81033e34d40be8ce90152370c1ca8357027d074e0cf8d3502820b646a2419f951a05046a281b10dda21cc3c883b700aa00640dd8c3529f62c8a0a0c3b7003205040cf81bb1646182c067419f83620edc69a86c503a6350c31f8967186a015c67481d505760f5c2ba819f13f230bcab88d3105de385c9a441d5951a015469a8967186a015c67481b1076e14fc781851f0a2a34c42c082fe83a7182c0a0ca8d00aa05040e983b70c35074e0a08d35151a34ec0d883b703a62e040e28019186a016c29f805701c233a436c86f908fa100caa18eec83a71c840e98b23028234d41db81350592043c8b3913b248233a20e9c1411a6a2a3469d83b7261620f43c581e304ba074a0a0c3b7003218440dd8140826f04dc77c41d3803230d20d8ca8d09ce0edc49394d70a1e142c27c8ce91a8a34c468987e30e46157423e919d18e20b9461a819f1a6a003c303822906e6350c69d824104ca2f8c1738a8b170253e42128382833f467417291450e46170c16486d9074a0d0489c87e680af015c0bec17d1a89015e54680570912170c0e98c7f06c206c40cf89f918fe015437c853f00c2286477e41d38c2e015a0d8c057151a0d840cf81b110121d342e485ad0c1634ea0d8c4e706c212620cfc7210c16459c69d8b810b5a07142e4883d0f1601540ef417d82fe34c427f817d0dd905fe6d586e902fb21b441a8099a4b2350202bc0230912248c6a1863f01323514546826500ae1c3ca33945d0aae36ac37482af0d4621b443b843d106a1e5c1339239250208f475e87330e6a119c1b091eb23ee19b202bcd43151a099404c8d450c7e05f465b805713f20bbc4f4920a82fb02646a2889d06c6067c09fce6f1a81015e09f8d43151a099404c8d450c7e141c3768887287221b4439887706ae0d843ce873f0f2e474c8728b23087a513402b91c681334fc46a18a8d04ca18fc04c817d13f102666a18a8d1a8216bc13280990c7e12240bf94670e462f8c7d18b2321c61714006944682ff35049b782e717c505f6177877f0f86482a0afc0f10455026665b93b11a8618fc04c8c7f151a09947ee885929ae478a0a0c0cf164502666a18a8d04ca32dc1b192e50c1e0262035c643031e566403540cf986a07f41408d43019e34c43218a8d04ba064c8028141185e380c702939882830bb4546825d019e34c4a0c87c3106a190c0a08ce928ce1b1c0aed3f10c59050607f83d70aca12d457783570b9634d2067ca8d04ba033c546825d05922e040a08d3b007e35020a0c7230c1e31fc37c86071a6a0d4c3aa8cb6819f1c8c546919d019e34ec36b860f0df631fc02a853f026d033e6898e490bae033c1468a4b0db6185413f8fb318fd033e5468b810282033a0abca8d054205746a2875102ae071469d415d80322a34150812f1a6a06ec591815d02be059e3098d4282bf097c950839282bb0a840978d3500322a340e286091a75055e166875100b5050608880b32c2103d66a38a8f038a2e0a062c19319e101ee2a78701029e251c036812900f615ac6b380d90d8a157428e9563028235dc076863f02fe377c62b407b829e251c03d8581269e050203dc1291bf6053c0368fe5031a01ec6ac872b204901ee0c5812905d6153c3808c47018a12fcad2945722aa23a4629406d8376104c03695ad117e226c490890f099a3a52036c07b01f24c8c036407b86f606f40db8f3700f64892036c0f9020236dc1bd806d0a260a148bf91f303f243ea036c6130c120dec8c8829d052101ae3e1928680d3) (ReplayFast.packedGroup 6 0x1bb437486cb17ea030c03240b1817202c437641058dd21b2c36681051a3e183400a410580ba183405c800f0e4e1ba4365869d0d3e1bb46258d5b1ad62fd431c82e700ba015c9b182e50bce0d5c9e5854d105d02e637691950dd21b2c37680b9020714346a740b9817203ee304805c8173027405486ed0dd21b2c07385090172183459d80971ab5039e6a480df812e2cb204ec2df0dd9019616384e71bf20a34400805700ca22844a088c51e8e244a032c4e710020174032809d0e3a5342032c16d204a019204ec4e70dc21a642d1809d0afa0b1410488990c1a284ca6440b18f76408451040ad851a0064aab82c711ae139c40080ad0dc2565403280610aba0c52056cbd509da40845e540a38a0e2f2a04fc6512a45008e01185da810b008c75e40818046218203fc02307bd01f601192b480eb008c3dc407380464782024c14b262e2ba41328a26802b01cc02481bb002a323402e805f00fa31da024c01500ba31dc024801900e6436c43b879700be1b341648a67158601fc2968075191a14fc2e894e308060204042893d15ea4a6c8008747173102068d38af10e5a36a4891407f802a017463b80730d9a0124164828d0032043c36f8081192e188414083f115e21a8c2db86590a7e06f40db807f0c060e5c48180e72255020600a800f191a2bd402e807300be00541378c9280e70124164810480bb0054649801500ba323402482c914ce006492c874d10e6326404086ed0152532202ec05d0b6e181400a80190a7e06ec14083f1072e241c3af405d80920b2430e81bb0032005402482c9021e187c30e8085127a299c8d3828d0a7e173464c831923e61d7c361946711b622ecadf939911f10126024804522d1012602e801503820124533801900e618740dd8c99013e21cc3c881dd027e2bd203fc1c10146299a039c6df051a017415f8061002a068448385ef0d8243440398c7703820124533801900fe028e060860507e2077464c878b0d9a3a6a03fc073009200540dd8c8d18ee3264a64807d8d9a0562039c015120e017414680730342006437082bd22d203dc07d80491e6a4ccc2f7861c80e71b8402e804922d201cc0dd80a90c3a06e415f85ef00c24cf2039c01500e645a402e810723de01840229333018101ce533801900e201ccad388cd11b622ec98e825d02650176146829f00ba0064146807d0dc20b14ad38107009247bc03095e1261e09a40808db70c39017600c828d00fa1b8416295a70212041c02e804922d203ec15e93330c3a1884433856f09b64da415886911c8d01f603e80a322d101f6146804900fa043c36f82c50302017400c8e45143a21f418881cd04a2018413e8e330c4244d403f80b080fb45a403e80a380920a3411988250c3d01f600a8c7700920064746852d127a404202ec049051a006414f81bb008a18740d986df058a036cad3805d030200a496a947f22e1012600a828d00321b6c090829f037603b40228c8d0366012416280db2b4e01740148e37241a02b48ce80a91e6a51fc03e81030b56186c6c280a309ce113463040ad851a1b6c14f88cb0093048415f8061013a06cc146829f008a06ec36d80150032012438c871b226a1c8437982fd0776186c2f78f3501be15444d7858111c6414c274404982420afc03081b3051a1b6c0a080ad016621742f786c102ce05ec024822521a624ba024c01502420afc0308141051a0a7c059885d0db600643058125192e06ec6468a671e621c7c2a381612b8e01220a0c6db0df6048415f8061051a0a7c0dd917329fa17bc30d864f0611048636d801902420a04390860b00320a0434a91c3051a0692090c01514ce00640a08121027f097460541218242005498d91ab003204fc43e81cd00c22874ad986db051a0b040c08b9b0002371c128904b20c606640a8815710a215c20abd0630542417c95b83ef1c6e0cdc82e41518c360ebc0a885e320bd050600a8af4827f048436d828d25460b12099cff120960b6c82d4121802a241c00a80190c220fc41408e490b72181c11b411f8032302a082c0151931038e31f86c504ca0f0a05cc0751919020657a8c930b5e0202058c015191a1b14576801923f2299c8d380b113962a82058c0150fd502061e68c0a80eb025c57a404980ea302a00ac133053a04fc0a0813305920a340408015252a06f40db8e330b6e53f407380e30a5602b423f92c2802b0504099813f0242055c04082c9051a384429582d50162048409f8157028204cc393871f05923844295810701020a34a3f85471bb211a4007853f002a1a6495b9221009206e4014951b0172047c44b889323662242024d22104aa139c00c91c32452041408f93f111fa01220abc1210ba21c7438c81330592188432791ab027e4b142d2408182660484164808102660b2430e41418a7e005405888b6824304cc164801502421adc38b8141056614ba0a0c01502660b240908717040202c47488e8707723a72090c121027f0054058853f0459048609982c9002a02c4146852d0a5e02a48f980190a5a14bc111853f112a17340904133802a02c429f836e821f1874040c00f0c3d00562e9810f01620052024c97b133e28147d18a0e803b1ad4769938b0005005636f801d05920ad415b80150d6a111c7694015803a0b24310829d00921b7c1468347049a035c04080150ac611a434892b7037e))) (q (ReplayFast.packedGroup 6 0x254072829d202502562b1858108120aa402b801d29b621b443a88170f120254a458d2d11a24f842cc8d16812b015c78b81c30b324f8468a408980ae158c32a8431211203b406c80dd04e20ff400e854f10da20d43b98e1f0e1a036c61d406f80421954431808b0406158c1ba8431211201bc84384ac80df03e4146849d17520812010c563004201bc43494990bb2184c05580b52356010404780ff130901be010856300de027c4c785d901560104209808e80df00841ba8563132601bc2ec80b502fd01be010818706ea158c21480ad0e2a1c640cc806f0d761b7c2b180890792074435d86df06ea158c4c989a5030a07fa044c3752182022406089a480df0dd40378095253d06660cc86188043344401083750ac6264c07f8184804311fc00d8025004206642b1886910c6027c38a83590c31066630a89930c1e0ca20c3c1870c2e183c3394189851a0b1c1194187830e0624434860d01fe48549f24189830e0dd42b1818910c6027c21587150c32113c1a885d88313169c07f93e4830f0dd42b184b509661ac435b86bb0d7e126ca21864d015a19e42d380410fde023a0c2d25102ff45cc0868481096505f635d846e82f732fc53a8a31160d058e4e8806a82c32cd46d38a9a800b0014803415d8a1601aa0acd10524960b1c8c58e79030a1c12070c01501c1055e081801482a347342e5414b88be01aa0a4c36100d5051e3b6829e810310ec040405384aa036c0298ddd142235d400e928b2415014e31c8bef0c6e18ec31c814901b600541db8c49140e27f44988a9b1d2e3b2c0a3827300a60bdc17c8435010105264a086391269036e0dd80db22ea24b206dc1b32ae6036c01486350292068c1639557051a10b44d58060829306ec16391210291036e06d95568293189430c414191e2273a09fc149198e4964667413380da0052096c60f002904861e2806a823f114c43f411386c61232087cff5061a2e82081c08d0fae0dc2061c06b002a14fc02a8ff5061a3bea035c13313920064605810f018604843058c97023e323403587230206299c29f80610e3e151c8d380e2821f006400a83d10032005406182bb020601ac36c85190226385400c81332b8e030c08791a705a231bc363812d17322ecc4c8811f0c16062c645882c825b006409995c7028204b409f80f11391050606180190266299c08791a718f230044df811f0c16062c64680e9192d04fe099801918161dbc4e4412d8266005400c8b4f13022d6c0c580f10259044e35b81130fcd04ce00a801900d6040c06194df07a20c3429f8276823f181c061406b802a006460581210186182c035811f191a1b145338b5f192e099431f94e5176d01ae03585470266519a08fc06b0186469c30881af0376325ca338c6f15ea1b1c9238e4e80d7321418b81210186469c4e4818f023e323430881bb07b2325c57a83f11c0601aa08fc18f023e155453391a701d204fc64b40e9a4721e5c074413f8c16030a099c0c30aea524a090cc8f021f00646058133028200545af813f192604842eb81030186469c53381c5007e016c64b82bb0a7e18443908215021e323487a8c6f055631820a0c01918160b9c5db413f939204fc08fc2ef023d04fe64985b30242469c09f8c8d0c720b7209fc1bb0267030c0998611192e047c57a826105da0c5c09085d7234e19cc4068a670c020a0472d41338242323408f91a7009a2bd2090c5d7002a299c5af81c5002a00642a381030186016c15d853f021e1c7c6fb86f728ce32148ad91c8821f061c1e882768207299c08180c30e2a1c741c78c970032043c1328c0a821f040c3298019002a0f4464686c50caa18d408f8c61176e43f4082c54d00ad040e00c8c0b15ea324c5338103191a0c3c5db41038e3a030c38a921d192e006414083f1002a0f4418686070ce64ba483640fb8b5e058a073c019002a0322061c01507da326205cc3572532015a019c03309fe3d6a058c7010a9e18b2056c375085500ae00e802a814707bc903409d8c2e0052032c6090029017600e886d0d86057200ec6ed00be1ba43658065013a00748a280a90d421b0c02e80ff1326282c5fa930100ae4f2c9638d6a803b019404e82e5228a31c4054847d0dda139c37486c90146231402e828d01f212941ac83a703a20d1400e40a380ca028c4c9805c8147019404e914500ae01743f6856b015a028c2a7854d01fe275a056c2e905e203fc4d040a380ca0274051805701524e3c17283570dd21a8434e869f0d8620bc8798cc707d63582051c065013a054c02e409d80ca02a404e80a301f6039a051c50d0dd9027637686e90d96040a032c0c300ba1bb4283860900ca341404e80b10dd21a7c67c80a3277a11c432a8379011a1e8c889835725f220d442c8cf9122e02b461080651a0a1b940838a8125aa00a487281d123fd028e05680651a0a33e461086ed01720b9c05140b98c7e1ba434e8760816302b4374869f0dda02c406180570a96308458994c90c124ee41e68a808163030c05880b9015a1bb405882ed0311030e37486cb26c61bb205cc6e90d3a1a7c376805d0c1209ec9dc40b1a99e1bb2056c09d0dda532439585e10dda532437486cb26c618249dc806509ce4ef452489cb01460bac40089cc80cb1bb406180650c1a5322032c0b1015202c408280b90e4e1bb403280ac818702c408280b90e4e) (q (ReplayFast.packedGroup 6 0x6cc029808b0052080c2e180db0146234418c80df2442008410c860d229a14a408f83e481bf008489c83e5020e14a206dc0e70042519c9f8801d10da170c0518ba300ba0e1c4fe4053a7e201d407380210dca0d5400e886d0182031c0d986550b8606e401480cd2226519c599871b01462e8c02e838701b60a746b98655085610549af80b526ee28744d5813900a5036e073802100ea0d54063892e8147015ca338075003a21b4aab82c72242036c051805d1caa0bac3ac40cd80ea06e400e886d100a20d41ab84410b92172c02f86a90e16124c68040c7837202342b381b31039030600e886d106a49644a040bb80be21b4402805724c63402051c0ed100a498c048cbc713c2398c67f407581462d04051809100ea04bc00e886d106a191c0738e1f0c1a35aa051c075025e025e00e893b10d9024603a812f003a21b441a9259012e18fc0488075025e007443688350542170c37295572ae60b1caba81bf25b639d42e58001032e069c05186190dbe4bf418580bb0f1a4af406086592a5a45ca060c01d10e61cfc94b9055035217cc82740bb803a21b441a8e7510e61cfc3c882a10396073c12d80c12b2d025e5a28091812e02443238075025e007443688350542170c0739573058e0edcaba81bf1cea49642e38001032e16c411d80bb039e1e3439a866d087a110c8499139212d025e0488075025e007443688730f2220d415085c32ae62a9c1639575037e496498580c10002065c0e7878d0e6a1992048c075025e00744368835012249646b9409180ea025c395812f003a21cc39f959704aa0b1c19940818e560b1c146832d2aea46ac6b487da80eb02440638355003a21cc39f807510ae037a03ac355003a21dc3cb88730e7e1e4404880970b1202040bf840501ce0edc0638aad00924434192823d02e2037c867843d019a119c3fb8075009622a206fc3550122191c04b8589010205fc0738021155a341409d8056818f015c063835501022ab42e1815502e5031e04880970b1202040bf409b8d9e2afa048c081155a170c36180e7145e02442c48355003a21b451d8b070042519c6ae862c81232ba456880e7076e02045568b4500922cb44608a270c7e05fc2028355004200744398877299e1cfc3cb82670e7a1ce4872923905ee10f440580848103050406f8589012e2b440a080df0b12025c4be814101be16242e1809101ce031c00e88770f2e21d43c480970cfe2ab45748555076e1624372818f118205ec51383250642008412c826305f22c4c5848a870102026a0a0c185033a0d54556814100ae04ec5894185833a061c3ce8835012e158407383b7033e06140d191c700ee4cdca56934f1b19068e53a83671501067e04b8469248a101404b85890c8e19fc1ab917b17e6080c1f383ff0a6a10e419b84650ff6482470f839a833b05540cf819d00ad067e0a88096833b0d5400e886f155a1b0c8a48b068333159407f898a830f21b400e8354830b039c064801d10da20d40558c2106ce4964608417f81be0d540a8801d10ee1e5c439873f0f2221b40bf8c2106ce305a0bfc17f19a60d9c682417f81ce0edc0bf8b0704c2215c8678305250e10f40668467047a05c43fb8075009622920bfcaad06ce52d458980490425054607380ab97e202aa0a0c6390c8e2d0206fc0df018e2ab4073817f004205048c9801d10da1b0c058c0b100ad0506073817f0042170c0a88645028105463618aad018e0074437817f01ce00840a889d682ff05fc9f880c7003a21b45568471277625f20bfc05701ce031c00e886d106a2ab42e1817f02e61834136417f80ae153c9f880e7018e0074436881710de2ab42e181ab01b20174568938f168a2c4c094855f0e4e11d46cd854107ce15ac4fd8bf282e7237c09d8c2082af1b0c316869d0d4e28f43db94b482ab00840734151a17a015a09dc54b00b9032e32287b281571474065409b89fe1662041c35b00d5013e027807381361c5c3898331040619da027c061062e020c13b8003009e1c5c10f9462809f0f9c29a804f03fa0e5c11791db015634aca1a83ff086a113c0ce80730d0a11e2055c717011a518a041c7170e6d00e639585610032020c1018d8d0b5200e428b913d00b239e492580ab1115020e09d8083220a1cac2b09124810744149258cdf072e020c8fa839d1cf104ee245813b1cf250d4193413b8ac208846ce41358a461f8a098c2a1027635ba065c0ff2942421c2fc407d896e0fb40988b8f1262331c367850d0dce21b44398875100a205c39f87890a6e095c98c888303ea197432f856b02e6032c3f6807d00fe33e48e887110af6498c13594148263162431b86ff278204c459a82e909c104c65c7828b0d9e331c1f686370dfe053c67c857309fe1b9c436881700ae50541698f9281b31b1474140d598ae06ec6b380d50326356406e80d917f903565fe81bb1ace035406e8c5701b30b9c06c40dd82ae043a06ac05701aa315c06e82e717f903766ac854918ae341c01a81770f860c9412a813081b334fc3628d770c7e05443a686270bd6035607f8e2a818308c411d81dc815b08b41f2806a813f0084a3340958826039a044c12d06510086010837513260352037c1bb025a04d2010c0210caa218c10183751326158c03781550a3a148403b81bb0b0218642b186550862422427381e507ce474c04484090552) (ReplayFast.packedGroup 6 0x15c4e1947d00ba015ca3e89c3003e4fe49f8800f00a6012c36191230d9e53044c68a4d16cd012e04d83812245010e32d895880531cac328855f06ee444c04785a5014e178434440238376007e014801f140e008c0148b351ac2010c02f847d003e3164361805700964e4c663931b00f20fac07384011f0a144c14e82170961012e03f804b0086008c010807d07d901fe2a7805680bf017c073407d803a21bc0148c590d860914311405f80be012c0218023003e4c6c0148c5900424e3c7e2939300ae10046b08b351a92331c28e8f968097008c06340438046007c01493e30052010c0258c59005229f2025c01f00523192021c02300520912011c01f0046012c00e886d100a00a467c8a072772010a025c029004633e400f8a07171e1b3c9dc86e710da2014021cdb900ad008e00f8023005224d406980e68047008c0148d49140e222401480e7029e09c2011c0291a9233e450384ff031a03c41f4401f804600a400f8053008600e46b08d651a9218dc03f8b8f072621b4435880f0122012c387805700522e3ca128d1d042a01f40bb8cf880ff007c014802300a6010c01c801d2aae43a4436809101da53a2021c029166a359412f8bef0052358459a81e905d2357462c86e500961584180804327720bcc376886d0f3a1ec4107881905c5012e073802918b20244401809f2781010e01480e70dca1cac1808081277233e45c784e10dda1b3c9a9886b0bc2203c51f40238052007c02986c301920a8400e886d10e621dc3ce87910e7e1e5c0118d5d052a012c07383b71ac22cd462481611aca0f8c86782ed2536513411e865d01d6099c0b8808500fe1ccc967846708220c1a011c02301ce0084064801d10da201401493b919f202e48e94023803e014c064801d10e61cfc01480231a92331c62483651ac9008e0738fe301920074437802918b21b0c055935328de188a00fc02917de008c00f80290dca010c01c80c126360b1c18081590802573c66382871e450306021801f00ae008c00e886d102e20142b08df90fc2139c2b587f5005243a467c40438046007c0218029003a21b462c86c301ce040c0a89353018218b41738c48818300a495d40438052015c67a8043048a039c0108029027633e2021c01d10de00a4361938f02a242f409d8c9e8047015c00f856100521b941f680c9171e25744c18e791a3a1b5467c401f81ce00a46a4801f0046010c02b801d10da205c4028835005231643618549036606e404880c1019a2fbc67c82e7017a04fc31640cd80523122060cbf1072a159407f83dd2469024601484e700be456c67540238192015c0488029171e35845f78cf9051611d48c0860d1ab5007e01480e7076e007c06686350e164e3c0608ab9080a00840ca86cf051633ac86b805714a20a6c436886b0dd603cc0778475100a1e9c249956f067606fc0cb8022819b007c073802918b2018ca3384e1018f00a45168bee80c746ac2b280ff0042262200fc0e700520074436801f21d2008467a8062803f031c00e886d0052316436194670c5a33d4aab87292ae60b1c07b9575037e277400f80fd0219031e00e88770f2e014c31a938f0ace44c406387d90e520b1c704957501fa106a063c0291a9200a40c9929b166903065f6863d158d018e0148c590d864e3c9e0862c80a7018c06080530b12039c0dd809513e600844a48a6d144e29d4324850d100503060148a9b148a06ec4a681bb13e6014c2c494671502289c27f88030c7a2a8a05fc61301cd025e30480e6810f184c1f6405380a62a54064806314ae003c55381bb010e019454f4087803a21cc39f8a27219a2a8a029c02900a62a540078a9a80a72a54029802900eb06ec54d405380a600a454d80e7154e054c5138a810c86141c376886d12ba258c178829680a7039c029851d00c606dc456836880a7021c029406380522a6a029c6ed10d6203c4368805150a2a04366847321da258c54284c10ad639e2014c05306aa0074436883500c64964437805700521b0c5d1914880a70d5400e886d106a4964029809708fe01d44a080bb858e257a031c02906aa0074029807510da20d432280630b95025e1aa80290c8a014c03a85c30dca0074054886d106a0a342e38e1f0b5602ec8b480bf0dbe025c11940bf817e186205dc0530052191400e886d106a030405d85c70b56387c14693d30e2e151c36089cb0dbe2a5a060c56527a6558205dc0290c8a0074436883500a6496403a80a90b8e16ac70f8d6b01470a3416395570dbe062404bc40f0d8100a61aa8029012e333a048c04f06fd014e02983548117498c02b4053803a21b441a92590052014c0658cce80a7007447f886c80530d5400e886d106a01d432a80e700524964048805301160094a288df92442145c813860d09e60432029c3550052039c010807501221d9caab841d003a21b441a925910de014c02b409186d6474a014c355003a21b441a92590051014e508854f00a5022e1aa80e700420074436880500ae284416f8db91a01014e6b980d918a100a607380a30abe01d40108355003a21b406080c70366014c045802927e2195402b80cd08521764083844f2442409c05d80ed2aae2e8c048854b070e2832048c40d0121033602b801d10da201403a83570882017c94c8d008147039c010835501820334372807501ce00841aa80c1018e)))) (q (q (ReplayFast.packedGroup 6 0x11d409480f10346033c161881107ce0d5c08984e70279034604780ef01ee003c67b801f0126097403c80cd0062039406840f7803e03340479467006201e4049807d0d8e4e62058c0b10f8503962a5805681a3034487340d78c8a030e0dd813a806300c409d80a98c7200aa018c02b0c7a067200bc0e52021001e0a280d70062005c10a80c301f202a4167800701ca047c89d8ed7029e01ac269900a8063005c07c80d7003200c200bc0d7018604ec07c80a90032005c0bc814101ee040208fc0f901ae047c0ae9010834b401c77d811523723f02061c5d301861df20a7c2cf01ca403a0a2c0f90031030e07c80d7053a0064061809281f301b407c80a9029e46aca2040f981ae053c09d8513024e456c0a2870901f1051606b851322b6050409d81270b5a00840a780db00ae1c0416e4101a6de00aa07cc141003e17dc02940d7828a1b6428a87e3015211f406b8101074a03e4010814f0312219a07cc0f90a2a02a436c80d7074a06a40d288488353035c9fa871b053a14f207cc51501521b6406b83a508fa1e941fa83ab01f24fd438d87170a7a0a6489640f98a2a02a436c80d7074a0eac23e80f902021f8c1868ed31eaa506a06bc1450db21454a2c832b1bc63f7c38b80d728b21c5c28a8de3028a1b6423e814f290d051628a81450ba6378a0a2c1450c2a1b6428a87e3015211f408080f9074a06242dd828e834b02d48dc40a9815206940d3c6150029069609980a98dc202a423e828d034a0404433829d02b3056403041a58dc202a423e8015291249fc38b948683471b1c0cb419f87d616cc149419d8376007a0cdc2ed011d065e2a590f0832b022c230807c82db11d411541659eaa05b400c83a70e5620ac19886710d3104d60ca8019026a01e400c813502ca03c402941658e5615842d280ed0ac2059433d8800832b15743958591003106261fd87e6830f01f42b68080813715242a6809a80d70f040354185878e01aa02ac05500d505fe282806a82fb118c035417b879601aa0bbc4f100d505d627e806a82b31abc0ac416182c217fa0b9c1892aad002621b800882e30b9c54541618d6e05f2036c61500d9056601d8a98817b152c05e41578d8a21c20aac1c90709054e381885a80c7018c00c4151802a034a0a0c0570a9e014a09fc35d00d5025603e808f134e014a025c13f003100ce04a804b00661914014413f99c6183413c87292aa2094419984f310f104c6043856300f1007600e8130827700746b340d5803a035206ec01d01b904e600e88b48267007409940c3803a030a087c01d021d033e00e80ce80f7007403d406d803a01b2097c01d0335039600e80e4824f00746b7411f803a1282089c01d13b1043600e89788207007448540f7803a1312079c01d094d03be00e84f681d7007424340e7803a25d206fc01d1c19036e00e8b0481b300743ef40d3803a3fd2068c01d0a49033600e8d3e8193007444d40c7803a2f4a060c01d1a3102fe00e8ca4817300745b2409f803a32aa04dc01d1979025e00e8b70812b00745494093803a2aa2048c01d1655023e00e8c56811700746bb4087803a3352042c01d17f9020600e8d2680fb00746ac4079803a341a03bc01d1695019600e88d280bf007455e405d803a290a029c01d142d012e00e8a728087007458e4037803a2892019c01d14fd00ae00e8d748053154c2808112804700745cb401f968e007600f8097003a007c04a802b003a00a400f8c2f0046039c01986cb29b624e466c4033803a007c0738021006500ae00f81bb003e007404a801f003a0fb4010802b281a00a49e180338c264fc466589c3224500ae032801e803b007c04b801d0052519c00f93f10056008c0438b37006500ae00e8029003e014c0dd940d010e00dc5a0802b168900de9f8940d28ce00dc5fc82e927de448a01bd40d28ce18f401588ed05d22fea019d30111d900ae021884e803b00a401b801d10da519c015801f0d8606ec163955701da4fc401980f7009618b402f805d00ad017e3728b0905d21d6202ec0e70c1219cc00e886d100a1b94931858b214239b448b93330a51012e0dd93ee806700ac00f93f12aae03b40dd8029006e0074436880528ce1b0c4e1862d0066022c7ad4037817e007a015c01f0376039c064801d10da00a4361802b006e0084309946727e217f49f7862c806f00ac00f81bb005202fc0648ccb0bfa4f0c02e402b803e00a404a946703764fc4064801d10da1b0c556862d024e4fba014c01f001e00dc328855f00464fbc01480e70c120ddc889898f22de01dc01580c900920074025886d0f3a177403c8c548057157ca6c8e7902ea46344474029804600dc00f802902aa00aa014c5fd01ce06f4014402b803e003c01193ef00a6017c015815710d900ae00e802b00cb18241f6405f80be21b400e86e90d9e0c7a02fc70727de01943bf8b131a02017c68240658e0e4fbc4be8a11142a017e12f90bf012e4eda025cb41168a42fc59d4037803e06ec02b801f001e00dc00e805f10da2d045838b45108a0fac6fa8065167500de0258561003e03243958b3901a200dc2e8871f000609d48c58092806f1cac01b8d8d053a565202fc01f001e017c1748bfb00be0bb4029801f00960074439879104be078c00680790ba2536203cc01f18a242fc0328c4a80bf007c02593f900ba02549de404ba7f2) (q (ReplayFast.packedGroup 6 0xd600186170c1e44ec1ed80592bee457a019c0030e460df40ab4031854a2a7a016c83920f500ae83c8029830a41f200fc01f0047000c39191670a46005200fc003233a081c001919d2ad90076a018002802f097c7a2400f818a3082004c0092ada50dc257400980061c6c00486fb0db6001cab680030e36051c004c0030e36001c004916702d5002614e8003000e0024913800f0c1e005c1da80b50079005e056800980061bc42b2800f0c2e185438b849f0012521a007c02300061c6c00386fb0d621b6c007956d0961003e00180070576000c255871b028d002600187e30e3a158c0038009022206cc05980a7024a07ec4b5400980de000e00e81bb003a00a4007801f000601b40998009000e0b3c39780168053000c00e806d026600240738281059e00a43bd401f80060074036802c803b007c0018007005600740bc402b810a000c00f80cd027600241ca835700620084055808f05ce015c015810d013602ba018c01f000603fc5f881b302ce5284003852d003e002400a810f0c41007600e80e0805b05e4011c00701c100768d5801c803f0214011808700a600c400f802d000600cc02b9457263e01ea019c009000604ec362801f0206050406680d70c524554003808100fa54d402b40318046007c0168009019a04ec36280d7000600a400a830d0026515c04a402d804600b40298009020603cc09d86c50282033434187970012062c06f8324805b0024047401f8046014c00f80870012023c09d86c527e21f5412e8092805300240a84023810a00a40018021002a008c0298009020604ec36280a90282054c094805680530024001802102a1005e0048003000e14b400b40098006001c00c802100da04ec00482c72ac2033401484a301b6049c2d680eb02820b72014c04b0012000c00c806d000e00a423f86190b7a028a014c009058e000cab080190176015c038806500f6032200ec00300da008417d81988013000c00c8021001200ac00e806d00c6050409d86c5019a0434075862922aa001c04080570006001c0c38db5010d00760018019004201b4086800902761b14003804b003a1594a49401d819a050400180070102021c029813900fa02140ca84f52a91002600180070e56006428e855d0f81000e00180790d8e024c004801f019e00a400e40038006006401680090276024c00e801f04be02147d1802a805b007433f860901b100a606680670109002603c81bb027600740048087019620ec3bb855702260214381867f000600c489382eb00a600e40ca802b004f092c02b402588ea015a004c0090d8e01e2004c025006202140298079019a0bac00480c300ad00260018085004a014c17580cd00f205040fe803107ce009c03e84170d06188c3b188270ef2201c0148035031a03c415c849907e6048c0ad8477005e0022014c0790eea0212013c65503d6015c98f81292232080c15140258006013c00dd5a9011a1ffc0b781e7004e009400d94ec803b024c04580690086007405f809e803b0074124801d0006555c0769467009600b46788091018201cc239813b2aea00a424a402d80f20074001955701da012c00f808100e637cc09d9575005320243a6930b02e6049a00ec003009601ccad980730006012c00e957501f90076039813b0006012c0669467003200c498d802901d64e0c144860d14d2540c093801d008200b4202805729060a0c098402980061ca4aca806100322a94306801d8006012c039813b00661ca44a78001006204bc00e809700be00a403b40338006012c01b805d05d200ca04fc01d004501ce0958002808701a4001808b0096010c00c851712ba003c9c1828d14d605942d140438116000c00c804b00f2010c150860d0171010e011806901160a34021815908d1010e001808b0096003c98d957325b600ac034807902760e340398043018e027c0f48363209901ce015808b001e04ec001813508e60d7c043406980f2022c0348072817f2a2400140b9801e04ec09385ad003e024c0118081038a13bc0e39307010e003423440738d8e000c163801900620334011808500fa0a2c007860d0276015c09385ad1c3e11d401691b680d3022c280806901e201ca014c2e9005202e2039c003058e0064029802b00e600b4306812680e7000c0258085058e007c0f494e300e6000c552808700960214011801f0d8e006405f813b0c12015c0938475033d01ce039833e817f044ca13805680d3000c00c860d024e000c034804b00a6007c02b910b10121d3498587bd027501a6042877500ad000e001808b00f201a402980bf011d030e0948196817f00c40668bab0f86483c04940698062034405f8079010e021404780c3003e066c01580cd00d21e4c130820a8187023c04280cd05ce1fc43a6802b1ff2030a05fc0850006034405f8031002a00ac06e812701b219cc06a80e70502186472e80d307ce4c3206ec0150c1204ec06a802b0126064400f40d38ca2265493840d18006022a05fc085011e0344069810501ca02fa069c30d01a6000c01882cf1cbe037c87e40d1861a034c0018031019e035407382810c55033e072807880070214068864f019e03bc39392c901ba47a4a1a88f5000503be067805701a206ec09d80cd011e01e406a8035010e0b9c3e640cf80ae03440dd8cf70276040c066803102821a043c0807900a6) (ReplayFast.packedGroup 6 0xe3088002812b04dc0014093800a0262048ca370005023e002950c811b0014092408b800a2a5a044c00512e5021e002859a810b0014ae44083800a2ab2040c0051be101fe00295da80fb0014aee407b800a575a03cc005220501de002957080eb52940014073a9be000a038d455000501be291800280db1bd4001406b8e46000a034c6d90005019e0028c1680cb00144db4063800a3082030c0051825017e002830c80bb0014622405b8c1e000a02cc60b0005014e0028280809f1854001404b8df2000a024c00515d101160028b568083001462a403d800a312201dc00518a100de0028c4a806b00146204031800a0122017c00520e100b600589e2805705fc0ae8cf08047000c0038521004303840004015800a000c52b8023152a064c00a8a9b0c222a9c0108a27250e1f243c4802b035e2a04a3385011b7a18540be402b8006001452b8023152a064c00a8a9b0c222a9c0108a27250e1f0c32182ed050201244b185551c061fa2010c075002b001452b8023152a064c00f8a330d8a00b453a802128ce0054015402d800a1b1452b8023152a064c00f8a330aa61914015c3cf1489008e9f88022804f0a740004023800600140168a9b004e00ac53a8001004600bc09f82bb09b2001ca868a81070a05fc854402f80060014551802b14ea00b454d86450d8a183c01a8a81005e0ce402189a3154e00c407d4035805600b454d8aa314ea000c307861700ae00c40d6402d80061854016402f800600ac19a402d8006181c54f8611154e00ac53a814b154616cc4bf8056804f000c28c8a850a3e2a0423984e7005629d4551802717ae2a6a013c003005629d4551851f1502155c28c8a850a46020c87c88090eae1844553814b004d00ae00194a50abe000c000946b057500860018001000e008415d40158c722a8a007c17f1e19002e54080050006007c5b9800f096e3084177800101c2183c0058029054e1eac3e29281002900a600295ca802b185c68240118006015475f86f91d91003e03f801119f2000c30a8015000600145408ce10c2a184461082ef0a7e1364ae5802904ca4a043e3873f001e1464303858b0ce61a2c788817b2175003e0028cf1001e05f480b402980061844682401f80060b24000401195020014610801100ae1c040714011802233c4001801f0592015c002800318422dcc682860b19fa256c5e540198006001436c86b70fce0624a1a84e4802300440028c21031e0bbc5408017a7e203a2008c0051842063c001800500020b245408d050c2e14fc26c80552b963b62002c003059a00060018005000200641ea40058022000c00080150c1e1854002801f006e02746ab8d531a923104a1192e28023000c00b80010022027401485011a09005e0018001002a146c00b907f0c1e46140c08005006e21f4952918d11c900a60018001002a183c30a8005002200dc00b8029184233e467e8265032639d49d783228053000c00080150c1e146ca148045000a00dc00b850120fe46140c08029189600d495288e48053000c00080150a36064c8084005800600440008037002a0274553800522d203b430a860f1502140452b8a9b153e064c73a811d0eca20ea00cc003025a0002008c0030002005400386150111001600f8a948003000c0088001000a146cab440058006001400887e30ce900464cd8011000200bc00f8d4f0006146c00b87a08023000c3078001800a461c001802d0056182c26c80170a7e3bec00c8001005241e401e81430d7a41f4008803a807b000c3058aa7002e14fc77d801920fa05ec035907f20f60b2c1e986bd1bc900b626c80170a7e3bec003802920f241f4035802c8053136400b853f00523bea015c4d9002e14fc77d802b002e136429f8efb007a41ec0278007107100f626c80170a7e00f477d402f802e175c017853f09b23bec0258041009f52fc015404b802e00bc26c85d7000a0764000804b2a6e001c29f8efb20fa061441c90788097005c29f8efb0bae0104426802a8083005c29f80411df500be00180050bae07640008017003e266c2f88617005e455c0c18e072a6e0e8c2c2402f8006266c2f8830d0006175c4cd804b0a3618548d085f1000e00140ec8001002e007c841907f2a6e42041d183db179a112477d907920fa00bc2c78cf101ea0d8c3a18143038a4a141fb8b60809719cc021c6170005010683d803d80d641f201dc06b20f5001601d80030be202cc1868017000a069201dc0b30221005e00182f3002e1c941974037863a000a00bc003002e04b40018017051a0bcc36d82c5000600dc00a801f0652001c8d0851b020e042438d95e1034221746cb9429016e01142c28160806f069c0014017800600dc00b86150a7d00e63038002802f000c01b950d002e185402a4017806e06ec00180370c22543414095d7002e3bc201bc039007600dc07f8565235900de01b950d00aa14fc00f859b1be2063476b403b803e166c01b80392b9205dc29f950d0a4e01547814039806e543402a80032bb600dc00395cb0292007c2cd81750a7e01847818efd0de60e1401c95a9036900e62cd8df10dde06340788eba806f007c2cd80372b92001cae585010006183caee950d00b6071446392ff0a36185c00f80390502440c8af83a103ce165a01cc0030c1e5774a8692ff0a36239401d8034806f12dc10384b72ad9))) (q (ReplayFast.packedGroup 6 0x9e002800107b60f840258242804b00c4016400d8006005400f8d65001a2e3a011c005003e12dc0b5401b8002016c00080bb004e010c057401380a20016000805b0009003e02d8000800b00040098005001d005e000800f8006005400f8b8f007a010c6b2800d807e3582002c001000a008c00080050026003c00f80170366075c0068001002a16b40e2801b0086285200dc001001603c40c58021003614046ab80750051006e0258ffe802f000400a8017243e010c5a240178002007c006c043172900160078013002a007c002800d002e099400d8025131a485c55f4025802a487c016401b80260014006800f002e007c0d981d7002a099431f800b0d8a006c01780250ed20d8c41d946d00ad00be0258015003e032403b8fff1c2e0714071898c8037000c00a82650cfe18fc00586c5000a0464280801b004a01845f54025800201d44eb82ef0162482a00dc00b0b5a009411540178002002c00a85ad003e0114032878701e201240d981d7002e140401a807500ae05b40334017802a007c022878700920714032804b001616d4033809100ee3ffa007c0030026005400f8005001a005c007802b00c6011436981c50f0e012400d80670126155c3b487f310761ea43c092f7055900ae33f804b002a099401580531cae00b4176804d00660322016c015003e2afc0b88ad0805719fc00a801f003600ac05b8b670fe6216405290e480570054132803f02e22fe2007c00d023604640078027802a007c03180b7007e02d2007c015003e14040078035171600fc6a9400f802a16b400f8073004a08ac0078067008a19543c38048801f005400780270caa020a013c015003e2d9c01f8cce802f004c00a85ad003e00140068017004e00840578b95243e04645a2801b0053015c0b68cd2804f008c00040178002005c011c0430081005e00985ad000a003400b8023022a008400080af1aae113403a8cd28047004c00a8005001a20a401080af168a006c6698d73004a2f5a00bc0150b5a064c4148021015e2d1400d8cd303da015a009c005002600846b64013800e00dc00a800d04ca012c009801700461f0ca0c80a31a9d008e00180151ab6001c05d87f31992025459d8d6b03222fd200bc03705ce2fd2009c003002a356c00380370176003408d8119001e0bb459d801b00ae35ac5208cc8801f015c380854b01d1001e0018001017600dc6ad80150116282c2ac818b0086005c6b64005800a162400f800f014e001c76c85951e150016000801f001e139c02d801300d2010c00a8005014e021c13b957b1dca05a40118ef304ca00d2011c0a7003e023401140058002004c00784e700da00142bf85a2800b000c00f800f09ce029c08591b9014202a4014807f000a0d8c76d81171d85008e8dc80a88027003c009801f00be003c273802309de021401380a88047003c273806a8043010c0004013819613bc68d4011a88e387a007c04b002a000400f805b25fe0004007805b006e3bb4007801f0111003e0008043001e029c786400f803e000400a805b00ba01f41328ef900f24c247948eed0cb607145c94003809e000600f853f000619fc00a800f005205fc000801104ca00bc0114001800619fc000861a802300e400f800f00fa000c33f801500aa00a40bf804b0a7e19cc01d865b1e51000629f804b003e003c014817f0806005402a8001004200e41fa8097019e0274063801101e20202007c09b0a7e09dc001867f0096005402a800f1e1a018c01582651de6014c0488f0b02423c1c0dd80c08007026c29f801f0026018c06980630132000c29f801f011e025c0bf8055019e03040168081018a03c40258ec8805b02e4038401380f60164023801f002a017404f80130059027e025801f00ba005404d853f0056015478640138096007c04d8013014500b605f802c80f702b4023c01f0166011c00a805d017d011e00a8003003e01ec0a48047017d01ee04d853f003e01fc04f404780aa05fc055807b01ca011c040801b0173012c0a640b3813614fc00f8029015e09dc32680c3001502b605e80d1015e000c00a801f005202cc05b80ad01720334322883281a3026c29f801f01a2034e00a805d013d034629f801f0006030404c808f012e01540bf80cf80963c6205fc09b0a7e027a05ec015003e01f404d853f019e02f40018055017e03049738f06819f007c03e8099813614fc04f8014800f001c04c402b800e00aa04ec0070139025e0038096805b001c01640cd800e058a049c0070125032e0038cf08193001ca3340c7800e0552062c0070d2d00a6003802880db01b42f040c380da43d2050c00701410306003838480c7001c03140bf800e33ca05ec00719f502ee0038cfc8173001c65340b7800e2dca05ac0071a0102ce0038cf8815f001c68240ad800e2f2a055d245260653ea054c5e512a23eac08c8ed8814f007c02f400b800e002a035c00700d6007c3e085610015025640b8805017a015a044c1c5008901860038cf10d8e519c00f80151716091ca73405da9ba0102011c0550129002604480610c8a0172003c01f000e008c00440a3905601ca04fc05502fe012c786400f80aa003a04cc0290a02021a000c0990001027611c80008097012c000409b803e1362005c00b13cd00160028b6680db01b4000409980d2038204bc029029201fa002c0051781) (q (ReplayFast.packedGroup 3 0x1401a40078002016c01080030026001400380150016007c6a48b8b048e0714982400b8002001c0378021001a00742af8057001611d400b800b0b5a29240088a1502be334a008c013002a0994008400d800201bc0064007800a00046a7806f000e00362b0801c800b000400185890192006c36380050042016c00a800d1ada356c132863f003e2e44a728bf4801b000402d8037000b000402180050006008c1018015003e175c00d800d0082011401e85010f0e0062006c01b0a02003200cd2ff038a009a006c00500021624006804b0046080c00a801f0bae064c414802525fe009c0e28b7d172a00bc01589570031) (ReplayFast.packedGroup 1 0x1000e000c01e4001801e001c01b8001000600140098015000e008400f8075001202249824005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42016 : (runProg 6 (evenMask 217) (s42016,get4 s42016 0) p42016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h75 h76 h80 h82 h84 h90 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s42016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R Z7430 u80 80),(R u1 Z3 1)⟩,⟨Z1079,(R (R Z5041 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5590 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2658,(R Z6304 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z271,Z3875,(R Z7738 u28 28),Z271⟩,⟨(R Z1230 u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5689 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2881,Z6600,Z2881,Z2881⟩⟩,⟨⟨(R u90 Z486 90),Z4508,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1574,(R Z5264 u117 117),Z1574,Z1574⟩,⟨(R u12 Z2255 12),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4954,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1756,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1756,Z1756⟩,⟨(R (R Z2448 u109 109) u127 127),Z5910,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3472,(R Z6993 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7465 u80 80),(R u65 Z30 65)⟩,⟨(R u82 Z1115 82),(R Z5068 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1957,(R (R Z5616 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6408,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4120 u63 63) u127 127),(R Z7765 u28 28),(R u7 Z316 7)⟩,⟨Z1341,(R (R Z5187 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2169,Z5712,Z2169,Z2169⟩,⟨(R u57 Z2940 57),(R Z6688 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),(R Z4644 u109 109),(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5288 u109 109) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2282,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3301 126),Z6866,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1793,(R Z5516 u93 93),Z1793,Z1793⟩,⟨(R Z2501 u104 104),Z6004,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3534,Z7060,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3789,(R Z7607 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1161 71),(R (R Z5112 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),(R Z6476 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4249 u63 63) u127 127),(R Z7808 u104 104),(R u7 Z337 7)⟩,⟨(R u75 Z1384 75),(R Z5222 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2212 u11 11),(R Z5739 u117 117),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6739,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z653,(R (R (R Z4720 u63 63) u117 117) u127 127),Z653,Z653⟩,⟨(R u1 Z1675 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2318,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2318,Z2318⟩,⟨Z3337,Z6897,Z3337,Z3337⟩⟩,⟨⟨Z917,Z4995,Z917,Z917⟩,⟨Z1825,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1825,Z1825⟩,⟨(R Z2556 u117 117),Z6068,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,(R Z7128 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3833,(R Z7693 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1197,(R Z5131 u84 84),Z1197,Z1197⟩,⟨Z2044,(R (R Z5662 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2832,(R Z6536 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z422 65),Z4448,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,Z5242,Z1470,Z1470⟩,⟨(R u75 Z2234 75),(R (R Z5760 u63 63) u127 127),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u121 Z3060 121),(R Z6789 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z696,(R Z4918 u84 84),Z696,Z696⟩,⟨Z1726,Z5457,Z1726,Z1726⟩,⟨(R u126 Z2390 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z6940 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5017 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R (R Z5564 u93 93) u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2631,Z6160,Z2631,Z2631⟩,⟨Z3656,(R (R Z7302 u80 80) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R (R Z7445 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R Z1097 u18 18),(R Z5047 u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1926,Z5596,Z1926,Z1926⟩,⟨(R u116 Z2695 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z291,Z3879,(R (R Z7743 u28 28) u104 104),Z291⟩,⟨Z1235,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1235,Z1235⟩,⟨Z2136,(R Z5694 u117 117),Z2136,Z2136⟩,⟨(R (R Z2900 u52 52) u64 64),Z6620,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u75 Z538 75),(R Z4537 u117 117),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1584,Z5270,Z1584,Z1584⟩,⟨Z2259,(R Z5789 u109 109),Z2259,Z2259⟩,⟨(R u62 Z3183 62),Z6849,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u12 Z764 12),Z4960,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨Z2454,Z5942,Z2454,Z2454⟩,⟨Z3501,(R Z6997 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3760,(R Z7568 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1129,(R Z5090 u84 84),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5622,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2732,Z6420,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4185 u63 63) u84 84) u127 127),Z7772,(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z5718,Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4668,Z609,Z609⟩,⟨Z1650,Z5295,Z1650,Z1650⟩,⟨(R Z2291 u76 76),(R Z5817 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3305 126),Z6880,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4983 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1805,Z1805⟩,⟨(R (R Z2506 u80 80) u104 104),Z6020,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3574,(R (R Z7072 u28 28) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3806,(R Z7623 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1169 71),(R Z5117 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),(R Z6496 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4367 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),(R Z5230 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u75 Z2219 75),(R (R Z5746 u63 63) u127 127),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨Z660,(R Z4904 u84 84),Z660,Z660⟩,⟨(R u65 Z1695 65),(R Z5418 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩,⟨⟨Z940,(R (R Z5001 u63 63) u127 127),Z940,Z940⟩,⟨Z1833,(R Z5548 u93 93),Z1833,Z1833⟩,⟨(R (R Z2584 u18 18) u52 52),Z6092,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3618,Z7138,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7700 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z5138 u84 84),Z1203,Z1203⟩,⟨Z2053,Z5667,Z2053,Z2053⟩,⟨(R Z2849 u63 63),(R Z6556 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4468 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R (R Z5246 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2243,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6811,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4924,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1736,Z5466,Z1736,Z1736⟩,⟨(R Z2396 u109 109),(R Z5863 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3443,Z6965,Z3443,Z3443⟩⟩,⟨⟨Z1032,Z5022,Z1032,Z1032⟩,⟨Z1876,(R Z5569 u93 93),Z1876,Z1876⟩,⟨(R Z2637 u52 52),Z6248,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3665,(R Z7333 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R (R Z7449 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R Z1101 u18 18),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1939,(R Z5604 u117 117),Z1939,Z1939⟩,⟨(R u116 Z2703 116),(R Z6328 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z295,Z4080,(R Z7748 u28 28),Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5174 u84 84) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2151,(R Z5702 u117 117),Z2151,Z2151⟩,⟨(R u116 Z2909 116),Z6640,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z4551 u63 63) u127 127),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5275,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2269,(R Z5794 u109 109),Z2269,Z2269⟩,⟨(R (R u62 Z3194 62) u64 64),Z6855,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u12 Z775 12),(R Z4967 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1765,(R (R Z5502 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2461,(R Z5969 u80 80),Z2461,Z2461⟩,⟨Z3512,Z7005,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7590 u28 28),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5097 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R Z5626 u109 109),Z1975,Z1975⟩,⟨Z2741,Z6440,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z326 71),Z4196,(R Z7782 u104 104),(R u71 Z326 71)⟩,⟨(R u75 Z1370 75),Z5212,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2186 u122 122),(R Z5726 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z623,(R (R Z4689 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1656 u80 80) u94 94),Z5300,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2297,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2297,Z2297⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),(R Z4987 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u67 67),(R Z5525 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z2515 57),Z6032,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R (R Z7077 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7648 u28 28),Z141⟩,⟨(R u71 Z1175 71),(R Z5122 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2815 126),Z6508,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4408 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1449,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1449,Z1449⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z6770,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z666,(R Z4909 u84 84),Z666,Z666⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),(R Z5847 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩,⟨⟨Z958,Z5007,Z958,Z958⟩,⟨(R Z1844 u52 52),(R Z5553 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z6112 u80 80),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3633,(R Z7153 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7708,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R (R Z5144 u84 84) u117 117),Z1210,Z1210⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨Z2858,Z6573,Z2858,Z2858⟩⟩,⟨⟨(R u12 Z453 12),Z4476,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1520 62),Z5255,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2247,(R (R Z5773 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u116 Z3106 116),(R Z6829 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4929 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨Z2405,(R Z5869 u117 117),Z2405,Z2405⟩,⟨Z3451,Z6975,Z3451,Z3451⟩⟩,⟨⟨Z1047,(R Z5029 u109 109),Z1047,Z1047⟩,⟨Z1893,(R (R Z5577 u93 93) u117 117),Z1893,Z1893⟩,⟨(R u116 Z2644 116),Z6264,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3674,(R Z7343 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7457 u80 80),(R u65 Z22 65)⟩,⟨(R u82 Z1108 82),(R Z5058 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1949,Z5611,Z1949,Z1949⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6336 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4105 u117 117),(R Z7755 u28 28),(R u7 Z304 7)⟩,⟨(R u90 Z1317 90),(R Z5180 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2162,(R (R Z5707 u63 63) u127 127),Z2162,Z2162⟩,⟨(R Z2928 u104 104),Z6664,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4619 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1608,Z5279,Z1608,Z1608⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨(R u126 Z3201 126),Z6859,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4973 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5509 u93 93),Z1787,Z1787⟩,⟨(R Z2477 u64 64),Z5988,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R Z7594 u28 28),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),Z6460,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4207,Z7791,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1376,(R Z5218 u117 117),Z1376,Z1376⟩,⟨Z2194,Z5732,Z2194,Z2194⟩,⟨(R u121 Z2960 121),Z6732,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4708 u63 63) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),Z5304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2308,(R Z5829 u109 109),Z2308,Z2308⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4991,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1819,(R (R Z5534 u93 93) u109 109),Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3827,Z7659,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1187,(R Z5127 u84 84),Z1187,Z1187⟩,⟨Z2031,(R Z5655 u109 109),Z2031,Z2031⟩,⟨Z2825,Z6524,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4423,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,Z5238,Z1459,Z1459⟩,⟨(R u75 Z2228 75),Z5754,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z3047 121),(R Z6784 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z677,(R (R Z4913 u84 84) u109 109),Z677,Z677⟩,⟨Z1713,Z5445,Z1713,Z1713⟩,⟨(R u62 Z2367 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,(R (R Z6936 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5012,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u116 Z1852 116),(R (R Z5560 u93 93) u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2625,(R Z6132 u28 28),Z2625,Z2625⟩,⟨Z3645,(R (R Z7297 u28 28) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z267,Z3866,(R Z7733 u28 28),Z267⟩,⟨Z1223,(R Z5150 u84 84),Z1223,Z1223⟩,⟨(R u57 Z2093 57),(R Z5682 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6584 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4488,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1556,(R Z5260 u109 109),Z1556,Z1556⟩,⟨(R u12 Z2251 12),(R (R Z5778 u63 63) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4934,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,Z5475,Z1751,Z1751⟩,⟨(R Z2426 u63 63),Z5890,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3458,Z6984,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1898,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1898,Z1898⟩,⟨(R u116 Z2648 116),Z6280,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3690,Z7366,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R Z7431 u80 80),(R u1 Z5 1)⟩,⟨Z1080,(R Z5043 u117 117),Z1080,Z1080⟩,⟨(R (R Z1923 u109 109) u117 117),Z5591,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2665,(R Z6305 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z287,Z3876,(R Z7740 u28 28),Z287⟩,⟨(R Z1231 u84 84),(R Z5163 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2882,Z6604,Z2882,Z2882⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4509 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1577 u63 63),Z5265,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2256,Z5786,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4955,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1758,Z5488,Z1758,Z1758⟩,⟨(R (R Z2450 u109 109) u127 127),Z5918,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3475,(R Z6994 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7469 u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5069 u84 84) u117 117),Z1118,Z1118⟩,⟨Z1960,(R Z5617 u109 109),Z1960,Z1960⟩,⟨Z2723,(R Z6411 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4135 u84 84) u93 93),(R Z7767 u28 28),(R u7 Z317 7)⟩,⟨Z1352,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1352,Z1352⟩,⟨Z2171,(R Z5713 u117 117),Z2171,Z2171⟩,⟨(R u57 Z2941 57),Z6692,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2285,Z5814,Z2285,Z2285⟩,⟨(R u126 Z3302 126),(R Z6869 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4979,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1796,(R (R Z5517 u93 93) u117 117),Z1796,Z1796⟩,⟨(R (R Z2502 u80 80) u104 104),Z6008,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3545,Z7061,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7608,(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),Z6480,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4251 u63 63) u127 127),Z7822,(R u7 Z338 7)⟩,⟨(R u75 Z1386 75),(R Z5223 u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R Z2213 u11 11),Z5740,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6740,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4727 u63 63) u127 127),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2319,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2319,Z2319⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨Z1827,(R Z5544 u93 93),Z1827,Z1827⟩,⟨Z2560,Z6076,Z2560,Z2560⟩,⟨Z3615,(R Z7130 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3835,(R Z7696 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1199,(R Z5132 u84 84),Z1199,Z1199⟩,⟨Z2047,Z5663,Z2047,Z2047⟩,⟨Z2838,(R Z6544 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4452,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1471,(R Z5243 u117 117),Z1471,Z1471⟩,⟨(R u75 Z2235 75),(R Z5761 u109 109),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3069 u127 127),(R Z6808 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1729,Z5458,Z1729,Z1729⟩,⟨(R u126 Z2391 126),Z5860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,(R (R Z6941 u80 80) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5018,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1864 116),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2632,Z6168,Z2632,Z2632⟩,⟨Z3658,(R Z7303 u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R (R Z7446 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R Z1098 u18 18),(R (R Z5050 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1928,(R (R Z5597 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u116 Z2697 116),(R Z6316 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z292,Z3881,(R Z7744 u28 28),Z292⟩,⟨(R u57 Z1248 57),(R (R Z5169 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z5695,Z2141,Z2141⟩,⟨(R (R Z2903 u52 52) u64 64),Z6628,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z4539 u117 117),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u12 Z2260 12),(R Z5790 u109 109),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u62 Z3191 62),(R Z6851 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z770 12),Z4963,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1762,(R (R Z5493 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2456,Z5956,Z2456,Z2456⟩,⟨Z3505,(R Z6998 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7578 u28 28),Z35⟩,⟨(R u7 Z1132 7),(R Z5092 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u104 104),Z5623,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2735,Z6424,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7775,(R u71 Z322 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5208 u93 93),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2180,Z5723,Z2180,Z2180⟩,⟨(R u57 Z2947 57),Z6715,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,(R (R Z4671 u63 63) u127 127),Z615,Z615⟩,⟨(R (R Z1653 u80 80) u94 94),Z5296,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2292 u76 76),(R Z5818 u109 109),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R Z5521 u93 93),Z1808,Z1808⟩,⟨Z2507,Z6028,Z2507,Z2507⟩,⟨Z3575,(R Z7073 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R Z7633 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5119 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R (R Z5646 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2809 126),Z6497,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4368 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5231 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2220,(R Z5747 u117 117),Z2220,Z2220⟩,⟨(R u57 Z3020 57),(R Z6764 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,(R Z4906 u84 84),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5429 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z5844,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z941,Z5002,Z941,Z941⟩,⟨Z1836,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1836,Z1836⟩,⟨(R (R Z2586 u18 18) u52 52),Z6100,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3619,(R Z7140 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,Z7701,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R (R Z5140 u84 84) u109 109),Z1205,Z1205⟩,⟨Z2054,(R Z5668 u117 117),Z2054,Z2054⟩,⟨(R Z2850 u63 63),(R Z6560 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4471,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5247,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2244,Z5768,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6813 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4925,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1739,Z5467,Z1739,Z1739⟩,⟨Z2401,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3446,Z6967,Z3446,Z3446⟩⟩,⟨⟨Z1038,Z5023,Z1038,Z1038⟩,⟨Z1879,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2640 116),Z6252,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3670,Z7334,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7450 u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R Z1102 u18 18),Z5054,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1942,Z5605,Z1942,Z1942⟩,⟨(R u116 Z2704 116),(R (R Z6329 u80 80) u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z296,Z4084,(R (R Z7749 u28 28) u104 104),Z296⟩,⟨(R u121 Z1276 121),(R Z5176 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2157,Z2157⟩,⟨(R u116 Z2911 116),Z6644,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4552 u63 63) u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R Z1604 u127 127),(R (R Z5276 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2270,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2270,Z2270⟩,⟨(R u126 Z3195 126),Z6856,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4968 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1770,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1770,Z1770⟩,⟨Z2463,(R Z5972 u80 80),Z2463,Z2463⟩,⟨Z3515,Z7016,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u104 104),(R Z5630 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2744,Z6448,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),Z4201,Z7783,(R u71 Z330 71)⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨(R Z2187 u122 122),(R (R Z5728 u109 109) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,(R (R Z4691 u63 63) u127 127),Z625,Z625⟩,⟨(R (R Z1658 u80 80) u94 94),Z5301,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2299,(R (R Z5824 u109 109) u117 117),Z2299,Z2299⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4988,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1816 u67 67),(R Z5527 u93 93),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7078 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3824,(R Z7649 u28 28),(R u12 Z158 12)⟩,⟨Z1177,(R Z5124 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z5650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2816 126),Z6512,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4416 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1450,Z5235,Z1450,Z1450⟩,⟨(R u75 Z2224 75),(R (R Z5751 u63 63) u127 127),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u57 Z3033 57),Z6772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z667,(R Z4910 u84 84),Z667,Z667⟩,⟨(R u65 Z1704 65),Z5434,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5008 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1846,(R Z5557 u93 93),Z1846,Z1846⟩,⟨(R u116 (R u82 Z2602 82) 116),Z6120,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3635,Z7154,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7713 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1212,(R Z5146 u84 84),Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z5676 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6576,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z455 12),Z4477,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1553,Z5256,Z1553,Z1553⟩,⟨Z2248,Z5774,Z2248,Z2248⟩,⟨(R u116 Z3114 116),Z6830,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4930,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R (R Z5472 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2408,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2408,Z2408⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨Z1049,(R Z5030 u109 109),Z1049,Z1049⟩,⟨Z1894,(R Z5578 u93 93),Z1894,Z1894⟩,⟨(R u116 Z2645 116),Z6268,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3675,(R Z7356 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7458 u80 80),(R u65 Z23 65)⟩,⟨(R u82 Z1109 82),(R (R Z5059 u84 84) u93 93),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1950,(R Z5613 u117 117),Z1950,Z1950⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6340 u80 80),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z311 7),Z4116,(R Z7756 u28 28),(R u7 Z311 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2164,Z5708,Z2164,Z2164⟩,⟨(R u57 Z2935 57),Z6672,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4620 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1609,Z5282,Z1609,Z1609⟩,⟨Z2276,(R (R Z5801 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u126 Z3202 126),Z6860,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4975 u93 93) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R (R Z5513 u93 93) u109 109),Z1788,Z1788⟩,⟨(R Z2479 u64 64),(R Z5992 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3525,Z7026,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3782,(R Z7596 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1148 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z5634 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),Z6464,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z334,Z4208,Z7793,Z334⟩,⟨(R u75 Z1377 75),Z5219,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2200,(R Z5734 u117 117),Z2200,Z2200⟩,⟨(R u121 Z2961 121),(R Z6733 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4712 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1669 1),(R (R Z5306 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2310,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2310,Z2310⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4992,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1820,(R Z5536 u93 93),Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z6057,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7113 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3828,(R Z7688 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z1189,(R Z5128 u84 84),Z1189,Z1189⟩,⟨Z2036,Z5658,Z2036,Z2036⟩,⟨Z2826,Z6529,Z2826,Z2826⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4424,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1461,(R Z5239 u109 109),Z1461,Z1461⟩,⟨(R u75 Z2230 75),Z5755,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z3048 121),(R Z6785 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z678,(R Z4914 u84 84),Z678,Z678⟩,⟨Z1723,(R Z5446 u109 109),Z1723,Z1723⟩,⟨(R u62 Z2368 62),(R (R Z5856 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,(R Z6937 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z976,(R Z5013 u109 109),Z976,Z976⟩,⟨(R u116 Z1854 116),(R (R Z5561 u93 93) u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2626,Z6136,Z2626,Z2626⟩,⟨Z3647,(R Z7298 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z268,Z3868,(R Z7734 u28 28),Z268⟩,⟨Z1224,(R Z5151 u84 84),Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2876 u127 127),Z6585,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4491,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1558,Z5261,Z1558,Z1558⟩,⟨(R u12 Z2252 12),Z5780,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3120 u122 122),(R Z6839 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4935,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1752,Z5478,Z1752,Z1752⟩,⟨(R Z2427 u63 63),(R Z5894 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,Z6985,Z3469,Z3469⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5036,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1919 u109 109),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2649 116),Z6284,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3691,(R Z7378 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R (R Z7434 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z1084,Z5045,Z1084,Z1084⟩,⟨Z1924,(R Z5594 u117 117),Z1924,Z1924⟩,⟨(R u116 Z2693 116),(R Z6307 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z288,Z3877,(R Z7741 u28 28),Z288⟩,⟨(R Z1233 u84 84),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5692 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,(R Z6612 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4511 u63 63) u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1578 u63 63),Z5266,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2257 12),(R (R Z5787 u63 63) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u62 Z3181 62),(R Z6845 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z5489,Z1759,Z1759⟩,⟨(R (R Z2451 u109 109) u127 127),Z5926,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7474 u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R u82 Z1121 82),(R Z5071 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1968,Z5618,Z1968,Z1968⟩,⟨Z2729,(R Z6412 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z318 71),(R Z4145 u84 84),Z7769,(R u71 Z318 71)⟩,⟨Z1359,(R Z5190 u84 84),Z1359,Z1359⟩,⟨Z2173,Z5715,Z2173,Z2173⟩,⟨(R u57 Z2942 57),Z6700,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,(R (R (R Z4647 u63 63) u109 109) u127 127),Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),Z5292,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2289,(R (R Z5815 u63 63) u127 127),Z2289,Z2289⟩,⟨(R u126 Z3303 126),(R Z6874 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4980,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1797,(R Z5518 u93 93),Z1797,Z1797⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6012 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3550,(R Z7063 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3803,(R Z7613 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),Z6484,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4252 u63 63) u127 127),(R Z7823 u104 104),(R u7 Z339 7)⟩,⟨Z1389,(R (R Z5227 u93 93) u109 109),Z1389,Z1389⟩,⟨Z2216,Z5741,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6741,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z655,(R (R Z4731 u63 63) u127 127),Z655,Z655⟩,⟨(R u65 Z1692 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2320,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2320,Z2320⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨Z926,(R Z4998 u117 117),Z926,Z926⟩,⟨Z1829,(R Z5545 u93 93),Z1829,Z1829⟩,⟨(R Z2581 u52 52),Z6080,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3616,(R Z7133 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3837,Z7697,Z194⟩,⟨Z1200,(R Z5136 u84 84),Z1200,Z1200⟩,⟨Z2051,(R Z5664 u109 109),Z2051,Z2051⟩,⟨(R Z2847 u63 63),(R Z6548 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4465 u63 63) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1472,Z5244,Z1472,Z1472⟩,⟨Z2236,(R (R Z5764 u109 109) u117 117),Z2236,Z2236⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4922,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨(R u126 Z2393 126),(R (R Z5861 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,(R Z6942 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z1023,Z5019,Z1023,Z1023⟩,⟨(R Z1866 u104 104),(R Z5566 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2633,(R Z6236 u80 80),Z2633,Z2633⟩,⟨Z3661,(R Z7304 u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R (R Z7447 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R Z1099 u18 18),(R Z5051 u117 117),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u116 Z2698 116),(R Z6320 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z293,Z4069,(R Z7745 u28 28),Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2145,(R (R Z5697 u63 63) u127 127),Z2145,Z2145⟩,⟨(R (R Z2904 u52 52) u64 64),Z6632,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),Z4545,(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5273 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u12 Z2261 12),(R (R Z5792 u109 109) u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u62 Z3192 62),Z6852,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4965 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1763,(R Z5495 u117 117),Z1763,Z1763⟩,⟨Z2458,Z5960,Z2458,Z2458⟩,⟨Z3506,Z7003,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z5095 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u104 104),(R (R Z5624 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2738,Z6428,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7777 u104 104),(R u71 Z324 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5209,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R Z2183 u122 122),(R (R Z5724 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2948 57),(R Z6716 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z620,(R Z4680 u117 117),Z620,Z620⟩,⟨(R Z1654 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2293 u76 76),(R (R Z5819 u109 109) u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3315 u127 127),(R Z6886 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z853 65),Z4985,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u67 67),(R Z5523 u93 93),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u57 Z2509 57),Z6029,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7074 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R Z7644 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5120 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R Z5647 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2812 126),Z6500,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4376 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1433 90),(R Z5232 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2221,(R Z5748 u117 117),Z2221,Z2221⟩,⟨(R u57 Z3021 57),Z6766,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z664,(R (R Z4907 u84 84) u93 93),Z664,Z664⟩,⟨(R u65 Z1700 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z5845,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩,⟨⟨Z942,(R Z5004 u109 109),Z942,Z942⟩,⟨(R Z1842 u52 52),(R (R Z5551 u93 93) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u82 Z2590 82) 116),Z6107,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3620,Z7141,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,Z7704,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,(R Z5141 u84 84),Z1206,Z1206⟩,⟨Z2055,Z5670,Z2055,Z2055⟩,⟨(R Z2851 u63 63),(R Z6568 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z440,Z4472,Z440,Z440⟩,⟨(R u62 Z1515 62),Z5252,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2245,(R Z5770 u117 117),Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6814,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z705,Z4926,Z705,Z705⟩,⟨Z1740,Z5468,Z1740,Z1740⟩,⟨Z2402,(R (R Z5867 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z1044,Z5027,Z1044,Z1044⟩,⟨Z1885,(R (R Z5573 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u116 Z2642 116),(R Z6256 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3671,(R Z7338 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z7452 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R u82 Z1103 82),(R (R Z5055 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨(R u116 Z2706 116),(R (R Z6332 u80 80) u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z297,Z4088,(R Z7750 u28 28),Z297⟩,⟨(R u121 Z1277 121),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z5705,Z2159,Z2159⟩,⟨(R u116 Z2917 116),Z6652,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4587 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5277 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2271,Z5796,Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z6857,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z782,(R (R Z4971 u93 93) u109 109),Z782,Z782⟩,⟨Z1773,(R (R Z5507 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2472,Z5980,Z2472,Z2472⟩,⟨Z3517,(R Z7022 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R (R Z7592 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1977,Z1977⟩,⟨Z2772,Z6452,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),Z4203,(R Z7787 u104 104),(R u71 Z331 71)⟩,⟨(R u75 Z1373 75),Z5216,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2188 u122 122),(R Z5730 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2958 121),Z6725,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z626,(R (R Z4692 u63 63) u127 127),Z626,Z626⟩,⟨Z1659,(R (R Z5302 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2304,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2304,Z2304⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u82 Z897 82),Z4989,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1817 u67 67),(R Z5530 u93 93),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z2525 57),(R Z6044 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,(R Z7097 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3825,(R Z7651 u28 28),(R u12 Z161 12)⟩,⟨Z1182,(R Z5125 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R (R Z5651 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2818 126),(R Z6516 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1455,Z5236,Z1455,Z1455⟩,⟨(R u75 Z2225 75),(R (R Z5752 u63 63) u127 127),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u57 Z3034 57),(R Z6774 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z675,(R Z4911 u84 84),Z675,Z675⟩,⟨Z1706,Z5436,Z1706,Z1706⟩,⟨(R u62 Z2364 62),Z5850,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,(R Z6927 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5010,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u116 Z1847 116),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u82 Z2605 82),Z6124,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3642,(R Z7158 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7723 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z5678,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6580,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4484 u109 109),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1554,(R (R Z5257 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u12 Z2249 12),(R Z5775 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u116 Z3115 116),Z6831,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R Z5473 u109 109),Z1749,Z1749⟩,⟨Z2423,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2423,Z2423⟩,⟨Z3454,(R Z6977 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5032 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1895,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1895,Z1895⟩,⟨(R u116 Z2646 116),Z6272,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3677,(R Z7358 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7461 u80 80),(R u65 Z28 65)⟩,⟨Z1112,(R Z5060 u84 84),Z1112,Z1112⟩,⟨Z1955,Z5614,Z1955,Z1955⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6348 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4117 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u7 Z314 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5183 u84 84) u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2166,(R Z5709 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2938 57),(R Z6676 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z4631 u109 109),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1614,Z5283,Z1614,Z1614⟩,⟨Z2279,(R (R Z5806 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u126 Z3207 126),(R Z6864 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4976 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,(R Z5514 u93 93),Z1790,Z1790⟩,⟨(R Z2480 u64 64),Z5996,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z7058 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,Z7601,(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5110 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5635,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),Z6468,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4239 u117 117),(R Z7798 u104 104),(R u7 Z335 7)⟩,⟨(R u75 Z1379 75),Z5220,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2206,Z5736,Z2206,Z2206⟩,⟨(R u121 Z2962 121),Z6736,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4716 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5307 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2313,(R (R Z5832 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4993,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1822,(R (R Z5538 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2547 121),Z6060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7118 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3829,(R Z7689 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1193,(R Z5129 u84 84),Z1193,Z1193⟩,⟨Z2041,(R Z5659 u117 117),Z2041,Z2041⟩,⟨Z2828,Z6532,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),Z4445,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5240,Z1464,Z1464⟩,⟨Z2232,(R Z5757 u117 117),Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z6786 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,(R Z4915 u84 84),Z683,Z683⟩,⟨Z1724,Z5447,Z1724,Z1724⟩,⟨(R u126 Z2386 126),(R Z5857 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z6938 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5014,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u116 Z1858 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2629,Z6148,Z2629,Z2629⟩,⟨Z3649,(R Z7299 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z269,Z3873,(R (R Z7736 u28 28) u104 104),Z269⟩,⟨Z1228,(R (R Z5153 u84 84) u117 117),Z1228,Z1228⟩,⟨(R u121 Z2112 121),(R Z5685 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6588,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨Z1559,Z5262,Z1559,Z1559⟩,⟨Z2253,(R (R Z5782 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3124,(R Z6840 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4936 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R (R Z5480 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2432,Z5902,Z2432,Z2432⟩,⟨Z3470,Z6986,Z3470,Z3470⟩⟩,⟨⟨Z1076,(R Z5038 u117 117),Z1076,Z1076⟩,⟨(R Z1920 u117 117),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2651,Z6292,Z2651,Z2651⟩,⟨Z3692,(R (R Z7413 u28 28) u80 80),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R (R Z7444 u28 28) u80 80),(R u1 Z7 1)⟩,⟨Z1090,(R (R Z5046 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1925,Z5595,Z1925,Z1925⟩,⟨(R u116 Z2694 116),(R Z6308 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z289,Z3878,(R Z7742 u28 28),Z289⟩,⟨(R Z1234 u84 84),(R (R Z5165 u84 84) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2131 u109 109),Z5693,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6616,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u75 Z535 75),(R (R Z4512 u63 63) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R Z1579 u63 63),(R (R Z5267 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2258 12),(R (R Z5788 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3182 62),Z6848,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z761,Z4959,Z761,Z761⟩,⟨Z1760,Z5491,Z1760,Z1760⟩,⟨(R (R Z2453 u109 109) u127 127),Z5930,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3500,(R (R Z6996 u28 28) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R Z7483 u80 80),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨Z2731,Z6416,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z320 71),(R Z4171 u84 84),(R Z7771 u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2175,(R (R Z5716 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2943 57),Z6708,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z606,(R (R (R Z4648 u63 63) u109 109) u127 127),Z606,Z606⟩,⟨Z1637,(R Z5294 u117 117),Z1637,Z1637⟩,⟨(R Z2290 u76 76),(R (R Z5816 u63 63) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3304 126),(R Z6875 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4982,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1799,(R Z5519 u93 93),Z1799,Z1799⟩,⟨(R (R Z2505 u80 80) u104 104),Z6016,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3572,Z7064,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7614,(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5115 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z6492,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),(R Z5229 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2217,(R (R Z5742 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6743 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4732 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z5838,Z2348,Z2348⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨Z938,Z5000,Z938,Z938⟩,⟨Z1831,(R (R Z5547 u93 93) u117 117),Z1831,Z1831⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6084 u104 104),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3617,Z7137,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,Z7698,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1202,Z1202⟩,⟨Z2052,Z5665,Z2052,Z2052⟩,⟨Z2848,(R (R Z6552 u28 28) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4467 u63 63) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u62 Z1504 62),Z5245,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2242,(R Z5766 u109 109),Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),Z6810,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4923 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1735,(R (R Z5463 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u126 Z2394 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3439,(R Z6961 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z1025,(R (R Z5020 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1871,(R (R Z5568 u93 93) u117 117),Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z6244,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z16 1)⟩,⟨Z1100,(R Z5052 u117 117),Z1100,Z1100⟩,⟨Z1937,Z5602,Z1937,Z1937⟩,⟨(R u116 Z2700 116),(R Z6324 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z294,Z4076,(R Z7747 u28 28),Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5172 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2147,(R (R Z5701 u63 63) u127 127),Z2147,Z2147⟩,⟨(R u116 Z2905 116),(R Z6636 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z4548,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5274,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u12 Z2262 12),(R Z5793 u109 109),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 Z3193 62),Z6853,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z774,(R Z4966 u93 93),Z774,Z774⟩,⟨Z1764,(R (R Z5498 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2459,Z5968,Z2459,Z2459⟩,⟨Z3509,(R Z7004 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7589 u28 28),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5096 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u104 104),(R Z5625 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2740,(R Z6432 u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z325 71),Z4195,Z7778,(R u71 Z325 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5210,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R Z2185 u122 122),(R Z5725 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2954 121),Z6720,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z621,Z4684,Z621,Z621⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5299 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2294 u76 76),(R Z5820 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u67 67),(R (R Z5524 u93 93) u109 109),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2512 57),Z6031,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z7075 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R Z7645 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5121 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2813 126),Z6504,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4393 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5233 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u75 Z2222 75),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u57 Z3022 57),(R Z6769 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z665,(R Z4908 u84 84),Z665,Z665⟩,⟨(R u65 Z1701 65),Z5431,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩,⟨⟨Z943,Z5006,Z943,Z943⟩,⟨(R Z1843 u52 52),(R Z5552 u93 93),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u82 Z2596 82),Z6108,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3632,Z7142,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R Z7707 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R Z5142 u84 84),Z1207,Z1207⟩,⟨Z2056,(R (R Z5671 u63 63) u127 127),Z2056,Z2056⟩,⟨Z2857,Z6572,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z444 12),Z4475,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u62 Z1516 62),(R Z5254 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2246 12),Z5772,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u116 Z3105 116),Z6818,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4928,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5470,Z1743,Z1743⟩,⟨Z2403,(R (R Z5868 u63 63) u127 127),Z2403,Z2403⟩,⟨Z3449,Z6974,Z3449,Z3449⟩⟩,⟨⟨Z1046,(R (R Z5028 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1888,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1888,Z1888⟩,⟨(R u116 Z2643 116),Z6260,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3672,Z7340,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7456 u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5056 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1948,(R (R Z5607 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u116 Z2709 116),(R Z6335 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z298,Z4100,(R (R Z7754 u28 28) u104 104),Z298⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5179 u84 84) u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2161,(R (R Z5706 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u116 Z2922 116),(R Z6656 u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4588 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1606,Z5278,Z1606,Z1606⟩,⟨Z2273,(R Z5798 u117 117),Z2273,Z2273⟩,⟨(R u126 Z3198 126),(R Z6858 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z811,(R Z4972 u93 93),Z811,Z811⟩,⟨Z1779,(R (R Z5508 u63 63) u127 127),Z1779,Z1779⟩,⟨(R Z2475 u64 64),Z5984,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R Z7593 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2774 62),(R Z6456 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4204,(R Z7788 u104 104),(R u71 Z332 71)⟩,⟨(R u75 Z1375 75),Z5217,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2189,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2959 121),(R Z6726 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4707 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5303 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2306,(R (R Z5828 u109 109) u117 117),Z2306,Z2306⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4990 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1818,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7098,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z3826,Z7656,Z164⟩,⟨Z1184,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1184,Z1184⟩,⟨(R Z2024 u104 104),(R (R Z5652 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2821 u117 117),Z6519,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z387,(R (R (R Z4420 u63 63) u93 93) u127 127),Z387,Z387⟩,⟨Z1458,Z5237,Z1458,Z1458⟩,⟨Z2226,(R Z5753 u109 109),Z2226,Z2226⟩,⟨(R u121 Z3046 121),(R (R Z6783 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z676,(R Z4912 u84 84),Z676,Z676⟩,⟨Z1712,(R (R Z5442 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u62 Z2365 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z6928,Z3384,Z3384⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5011 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1848,(R (R Z5559 u93 93) u109 109),Z1848,Z1848⟩,⟨Z2613,Z6128,Z2613,Z2613⟩,⟨Z3644,(R Z7295 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z3864,Z7727,Z247⟩,⟨Z1222,(R Z5148 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2091 57),(R (R Z5679 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2874 u117 117),(R Z6581 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u90 Z472 90),Z4485,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1555,Z5259,Z1555,Z1555⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨Z3116,(R Z6834 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z720 7),(R Z4933 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨(R Z2425 u63 63),(R (R Z5872 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,Z6983,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5034 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1897,(R (R Z5582 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u116 Z2647 116),(R Z6276 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3689,Z7364,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3750,(R (R Z7463 u80 80) u104 104),(R u65 Z29 65)⟩,⟨(R u82 Z1114 82),(R Z5067 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1956,Z5615,Z1956,Z1956⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6404,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4119 u63 63) u127 127),(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2167,Z5711,Z2167,Z2167⟩,⟨(R u57 Z2939 57),(R Z6680 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R Z4640 u109 109),(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5284 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2280,(R (R Z5810 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6865,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z830 1),(R Z4977 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,(R Z5515 u93 93),Z1791,Z1791⟩,⟨Z2481,Z6000,Z2481,Z2481⟩,⟨Z3531,Z7059,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7605,(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),Z6472,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,Z7799,(R u7 Z336 7)⟩,⟨(R u75 Z1381 75),(R (R Z5221 u63 63) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2210,(R (R Z5737 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R (R (R Z4719 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5308 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2316,(R (R Z5833 u109 109) u117 117),Z2316,Z2316⟩,⟨Z3335,(R Z6896 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z4994 u109 109),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1823,(R Z5540 u93 93),Z1823,Z1823⟩,⟨(R u121 Z2548 121),(R Z6064 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7119,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3830,(R Z7690 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1195,(R (R Z5130 u84 84) u109 109),Z1195,Z1195⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨Z2829,(R Z6533 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),Z4447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z5241,Z1469,Z1469⟩,⟨(R u75 Z2233 75),Z5759,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z3059 121),(R (R Z6788 u80 80) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,(R (R Z4917 u84 84) u117 117),Z687,Z687⟩,⟨Z1725,(R (R Z5453 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u126 Z2388 126),(R Z5858 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z6939 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5016,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1859,(R (R Z5563 u93 93) u109 109),Z1859,Z1859⟩,⟨Z2630,(R Z6152 u104 104),Z2630,Z2630⟩,⟨Z3651,(R Z7300 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z270,Z3874,(R Z7737 u28 28),Z270⟩,⟨(R Z1229 u84 84),(R Z5155 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z6592,Z2878,Z2878⟩⟩,⟨⟨(R u90 Z485 90),(R Z4500 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1564,Z5263,Z1564,Z1564⟩,⟨Z2254,(R Z5783 u117 117),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4952 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z5482 u109 109),Z1755,Z1755⟩,⟨Z2434,Z5906,Z2434,Z2434⟩,⟨Z3471,(R Z6992 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z1078,Z5040,Z1078,Z1078⟩,⟨(R (R Z1921 u109 109) u117 117),Z5589,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2656,(R Z6300 u80 80),Z2656,Z2656⟩,⟨Z3694,(R Z7419 u80 80),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42016 ok42016)
