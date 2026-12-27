import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s18400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085096) (lf 90117) (lf 90117)) (node (lf 12282388643) (lf 136353804124246) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3162395)) (node (node (lf 7527046280383705464964) (lf 864785692495446060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 14161584323) (lf 7010510420318724866056) (lf 14161584323) (lf 14161584323)) (lf 127558718603460) (lf 3424613)) (node (node (lf 14564139157) (lf 1026930672914726970) (lf 14564139157) (lf 14564139157)) (node (lf 7047159881) (lf 828753601236353050) (lf 7047159881) (lf 7047159881)) (lf 7584194661) (lf 1026920779927552054)) (node (node (lf 127005875298467) (lf 1026930672914874440) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 8560181067388035842110) (lf 14295916739) (lf 14295916739)) (lf 7986667575) (lf 6715389547731715719196))) (node (node (node (lf 1597579) (lf 918844280247222312) (lf 1597579) (lf 1597579)) (node (lf 12953526455) (lf 131956697071716) (lf 12953526455) (lf 12953526455)) (lf 15101305037) (lf 3359031)) (node (node (lf 139277) (lf 11543461932) (lf 139277) (lf 139277)) (node (lf 125907571876035) (lf 1071957875511640072) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266394278) (lf 3473785)) (node (node (lf 10537361549) (lf 7822320312737077985344) (lf 10537361549) (lf 10537361549)) (node (lf 13758980291) (lf 108863999754276) (lf 13758980291) (lf 13758980291)) (lf 1957999) (lf 1080973870792310856)) (node (node (lf 1400875) (lf 8265096220299510841420) (lf 1400875) (lf 1400875)) (lf 990910679573102740) (lf 1121531562716496056) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 1026937269984591912) (lf 13221568645) (lf 13221568645)) (node (lf 4094124061) (lf 7305541231908302716936) (lf 4094124061) (lf 4094124061)) (lf 1008928926440472734) (lf 3162439)) (node (node (lf 12013723795) (lf 900819987072614454) (lf 12013723795) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 7969903241739952013320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454227529) (lf 112159246352395)) (node (node (lf 14966579355) (lf 8855392024062220468288) (lf 14966579355) (lf 14966579355)) (node (lf 1062970472097415308) (lf 999900283486847014) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419363505) (lf 1035945571099918422)) (node (node (lf 1062946280693907596) (lf 126457528238156) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798002144061472918) (lf 17248952513) (lf 105563585773596))) (node (node (node (lf 221195) (lf 15435874344) (lf 221195) (lf 221195)) (node (lf 1441187619047702576) (lf 6272586614173472079880) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15504007363) (lf 3490133)) (node (node (lf 117108525670533) (lf 8412679167994082541622) (lf 117108525670533) (lf 117108525670533)) (node (lf 7896134315035445444742) (lf 972878684514615316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132506789388489) (lf 125353654517800)) (node (node (lf 2617548835) (lf 136352327729216) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 999903583229689918) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586) (lf 1080990363466727526)) (node (node (lf 35737416572945) (lf 9150611997831264501844) (lf 35737416572945) (lf 35737416572945)) (lf 14564384981) (lf 3326217) (lf 117658213859356)))) (node (node (node (node (lf 9518817198302440800260) (lf 112155286781992) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12349489300) (lf 16107044954) (lf 12349489300) (lf 12349489300)) (lf 1810525) (lf 3195173)) (node (node (lf 1187975) (lf 8265042159511796252716) (lf 1187975) (lf 1187975)) (node (lf 15235342531) (lf 7453250292487068925960) (lf 15235342531) (lf 15235342531)) (lf 61029942616103) (lf 3457383)) (node (node (lf 1269787) (lf 954875276826345530) (lf 1269787) (lf 1269787)) (node (lf 119310502125765) (lf 999900282681540634) (lf 119310502125765) (lf 119310502125765)) (lf 7315693613) (lf 117656804573242)) (node (node (lf 126456052375686) (lf 9150593976835685220424) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933972254741) (lf 8560181070686570725444) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975) (lf 7527046286976412385308))) (node (node (node (lf 7158066364012550996100) (lf 1035937872303685672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136902151184567) (lf 630578722877046792) (lf 136902151184567) (lf 136902151184567)) (lf 14832738461) (lf 3391803)) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 117111747322053) (lf 7969849198544423469064) (lf 117111747322053) (lf 117111747322053)) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 990878240020267148) (lf 9150485886046581620800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336231399437) (lf 130854232637476) (lf 42336231399437) (lf 42336231399437)) (lf 16175194319) (lf 1035940073541779532)) (node (node (lf 94569476931722) (lf 116561923440716) (lf 94569476931722) (lf 94569476931722)) (lf 48934106488855) (lf 1007725) (lf 1026906483658801180))) (node (node (node (lf 1122439) (lf 123151745499176) (lf 1122439) (lf 1122439)) (node (lf 1564735) (lf 828743704423596040) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 3457353)) (node (node (lf 10182981046450943836164) (lf 109963377180726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 56630151028807) (lf 8781623031379431981064) (lf 56630151028807) (lf 56630151028807)) (lf 57731139051561) (lf 900805696441352220)) (node (node (lf 15100797085) (lf 117660629778496) (lf 15100797085) (lf 15100797085)) (node (lf 778319) (lf 8560181054193896308774) (lf 778319) (lf 778319)) (lf 9445818464107210014896) (lf 14362435670)) (node (node (lf 3288719399) (lf 8265105231896812109908) (lf 3288719399) (lf 3288719399)) (lf 66526426882133) (lf 3195139) (lf 8855337961075482624028))) (node (node (node (lf 1269899) (lf 819749694074175532) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 7969687068957837836296) (lf 12953575609) (lf 12953575609)) (lf 1876069) (lf 3359067)) (node (node (lf 1252030385236402194) (lf 8412724203990356328502) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 8486466157489704943750) (lf 7010456384819777716246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1117020816129425608) (lf 136348770959400)) (node (node (lf 12013854883) (lf 8412634141893413404744) (lf 12013854883) (lf 12013854883)) (node (lf 5167980561) (lf 972885284000301124) (lf 5167980561) (lf 5167980561)) (lf 1859795) (lf 1117024658312331376)) (node (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (lf 136903762043081) (lf 3260685) (lf 8412724189696705167388)))) (node (node (node (node (lf 1335429) (lf 918839882200645672) (lf 1335429) (lf 1335429)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (lf 6241869853) (lf 3522857)) (node (node (lf 1695883) (lf 8265060173910305767468) (lf 1695883) (lf 1695883)) (node (lf 55531042021443) (lf 8560081958509419560968) (lf 55531042021443) (lf 55531042021443)) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 711654513434574986) (lf 14227767354) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 128106595147913) (lf 101166210138148) (lf 128106595147913) (lf 128106595147913)) (lf 1941709) (lf 1008911878707740736)) (node (node (lf 26940786663433) (lf 9150611991234194735176) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400518164) (lf 8560289158177139441734) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13872496543863466164312) (lf 8486276978811053899804))) (node (node (node (lf 4630585349) (lf 954875276826345512) (lf 4630585349) (lf 4630585349)) (node (lf 2039993) (lf 104461859536932) (lf 2039993) (lf 2039993)) (lf 53332690034767) (lf 3350935)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (node (lf 117111478853765) (lf 7453367386077380771848) (lf 117111478853765) (lf 117111478853765)) (lf 57731273498697) (lf 3441021)) (node (node (lf 4228112407) (lf 8265060184905422045248) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 7010528451209908797478) (lf 112713566560397) (lf 112713566560397)) (lf 7584211049) (lf 1008922873824018516)) (node (node (lf 59926672416811) (lf 13690945612) (lf 59926672416811) (lf 59926672416811)) (lf 122610110881991) (lf 2105581) (lf 7527136358968959959068))) (node (node (node (lf 1122313) (lf 1080987063388209192) (lf 1122313) (lf 1122313)) (node (lf 35738356211759) (lf 6272568599774962565128) (lf 35738356211759) (lf 35738356211759)) (lf 17248821465) (lf 3490125)) (node (node (lf 117108525670547) (lf 8486421108292781178934) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736546106405347394) (lf 882782497342259212) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 66527500509225) (lf 10470121500)) (node (node (lf 1843357) (lf 8855446067257749012544) (lf 1843357) (lf 1843357)) (node (lf 6375989319) (lf 891813893100847152) (lf 6375989319) (lf 6375989319)) (lf 1153054011597586608) (lf 1080987064931844192)) (node (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (lf 53332287332425) (lf 3482023) (lf 8265060165114212745244))) (node (node (node (lf 81000833945388945089052676) (lf 864785690750566444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 17248559289) (lf 101164196855816) (lf 17248559289) (lf 17248559289)) (lf 107598678076773038304280612) (lf 3277151)) (node (node (lf 1237141) (lf 126456051843126) (lf 1237141) (lf 1237141)) (node (lf 5973286983) (lf 855785094336987158) (lf 5973286983) (lf 5973286983)) (lf 16040681643) (lf 11543085067)) (node (node (lf 1017911383730471075) (lf 954873078205808712) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12396644405983100600336) (lf 1044943977549987910) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 991349) (lf 16644137080)) (node (node (lf 131953275011216) (lf 8486511197877514797142) (lf 131953275011216) (lf 131953275011216)) (lf 15101272277) (lf 3293455) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 1026926274868150312) (lf 1335431) (lf 1335431)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820749) (lf 3522861)) (node (node (lf 927828394321723526) (lf 112161729380396) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 55531042086981) (lf 909828288926007304) (lf 55531042086981) (lf 55531042086981)) (lf 131407277777095) (lf 3375481)) (node (node (lf 15944730714125) (lf 15301640250) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 101166881308708) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 963880280480464968)) (node (node (lf 57727649128485) (lf 9150666034429723279432) (lf 57727649128485) (lf 57727649128485)) (lf 990910679573217476) (lf 136904835801273) (lf 7379517370382741323804))) (node (node (node (lf 2483200005) (lf 1080976068271767592) (lf 2483200005) (lf 2483200005)) (node (lf 94905178124558541550665754) (lf 5534653800828964536328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123160269340878) (lf 3473729)) (node (node (lf 5570207763) (lf 12214288438) (lf 5570207763) (lf 5570207763)) (node (lf 125907840311429) (lf 7453376393276635529224) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755017) (lf 3383707)) (node (node (lf 1302679) (lf 112163071557696) (lf 1302679) (lf 1302679)) (node (lf 990904631520952460) (lf 882806693175001126) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192107241) (lf 14228185172)) (node (node (lf 90673421238059478307651596) (lf 123158993305676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 9076798002144061571270) (lf 17249018097) (lf 8265006121918684200988))) (node (node (node (lf 1188989886728896521) (lf 1080989262411497512) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12886466742) (lf 7453160220494521352200) (lf 12886466742) (lf 12886466742)) (lf 1876195) (lf 3375445)) (node (node (lf 1220741) (lf 8265096208204882935862) (lf 1220741) (lf 1220741)) (node (lf 127007083520195) (lf 891813890684928012) (lf 127007083520195) (lf 127007083520195)) (lf 136905372803303) (lf 112159246352424)) (node (node (lf 1843345) (lf 125357211287616) (lf 1843345) (lf 1843345)) (node (lf 14966972619) (lf 882809992917844030) (lf 14966972619) (lf 14966972619)) (lf 1007715) (lf 1035953267949748324)) (node (node (lf 1450033) (lf 8855446078252865290324) (lf 1450033) (lf 1450033)) (lf 12691900407449987498056) (lf 3211529) (lf 954848888949997596))) (node (node (node (lf 112710479093893) (lf 11543199788) (lf 112710479093893) (lf 112710479093893)) (node (lf 5033730115) (lf 1044909887320260616) (lf 5033730115) (lf 5033730115)) (lf 128108474425541) (lf 3490145)) (node (node (lf 1220745) (lf 954868679756480570) (lf 1220745) (lf 1220745)) (node (lf 5973286981) (lf 7305766419586253045782) (lf 5973286981) (lf 5973286981)) (lf 130857723052202) (lf 954863185621057590)) (node (node (lf 30239321546787) (lf 116561655005256) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839167571) (lf 1044957171689521246) (lf 5839167571) (lf 5839167571)) (lf 8121147479) (lf 85767947091996)) (node (node (lf 3959873587) (lf 9150611998930776129622) (lf 3959873587) (lf 3959873587)) (lf 15101272265) (lf 3211543) (lf 1026915279751708712))))) (node (node (node (node (node (lf 155653) (lf 864791188308672552) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 15033172058) (lf 12282388627) (lf 12282388627)) (lf 104576584825608357357961290) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 8486367059599694495788) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15235326147) (lf 7305658325498614562824) (lf 15235326147) (lf 15235326147)) (lf 129757741859012) (lf 3457381)) (node (node (lf 1777801) (lf 1080973869248479290) (lf 1777801) (lf 1777801)) (node (lf 5973286921) (lf 855785094605422618) (lf 5973286921) (lf 5973286921)) (lf 7584194637) (lf 1080963975187660854)) (node (node (lf 100066766635142) (lf 1080973869248626760) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916691) (lf 8191327250706466537534) (lf 14295916691) (lf 14295916691)) (lf 16712130791) (lf 774704901707366428))) (node (node (node (lf 1335443) (lf 954873077803057192) (lf 1335443) (lf 1335443)) (node (lf 1515703) (lf 136354743648356) (lf 1515703) (lf 1515703)) (lf 15101304989) (lf 3408183)) (node (node (lf 3288473609) (lf 8486511174787770613804) (lf 3288473609) (lf 3288473609)) (node (lf 117111747289283) (lf 7231979435594699227144) (lf 117111747289283) (lf 117111747289283)) (lf 8781695141208057757862) (lf 3506553)) (node (node (lf 10537312397) (lf 8265042170506912530496) (lf 10537312397) (lf 10537312397)) (node (lf 927853687049044106) (lf 118759604551716) (lf 927853687049044106) (lf 927853687049044106)) (lf 13503521126143398363182) (lf 1117002667811340360)) (node (node (lf 90067113590792198824411146) (lf 8412670172889455689804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1761367) (lf 1153058409375531192) (lf 864776894657544220))) (node (node (node (lf 10000375941) (lf 1035944469373550632) (lf 10000375941) (lf 10000375941)) (node (lf 4362575917) (lf 7453115184498247565320) (lf 4362575917) (lf 4362575917)) (lf 122609909481630) (lf 3211591)) (node (node (lf 1220629) (lf 8412616117599299239990) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 8191264170624869285896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129454227497) (lf 117656804573195)) (node (node (lf 12819095703) (lf 9150539929242110165056) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 1044936279760633894) (lf 1695823) (lf 1695823)) (lf 132507057856689) (lf 1080981567373705302)) (node (node (lf 129753983303820) (lf 9150666036628746534988) (lf 129753983303820) (lf 129753983303820)) (lf 1777753) (lf 17248821441) (lf 7822320292945868685340))) (node (node (node (lf 352267) (lf 1117024657037197352) (lf 352267) (lf 352267)) (node (lf 175926223028284) (lf 7010456377123196321800) (lf 175926223028284) (lf 175926223028284)) (lf 15504007331) (lf 3359063)) (node (node (lf 14295474325) (lf 9150548930943806783542) (lf 14295474325) (lf 14295474325)) (node (lf 8486430125394151096454) (lf 7305793440084505690132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899593) (lf 126453166161960)) (node (node (lf 2885984291) (lf 7822338331533634011208) (lf 2885984291) (lf 2885984291)) (node (lf 6510207049) (lf 1044939579503476798) (lf 6510207049) (lf 6510207049)) (lf 2023651) (lf 1080990363735162982)) (node (node (lf 62126769446953) (lf 125358553464916) (lf 62126769446953) (lf 62126769446953)) (lf 123709622509769) (lf 3178765) (lf 1008892084881145884)))) (node (node (node (node (lf 1106053) (lf 116553870164008) (lf 1106053) (lf 1106053)) (node (lf 1458324) (lf 16643981402) (lf 1458324) (lf 1458324)) (lf 6510321755) (lf 3309861)) (node (node (lf 1302673) (lf 8412616112101741101100) (lf 1302673) (lf 1302673)) (node (lf 14161633475) (lf 8191120055436793167880) (lf 14161633475) (lf 14161633475)) (lf 57731273252903) (lf 3285391)) (node (node (lf 50031738724379) (lf 963882476215304250) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595147973) (lf 8191210137324945391642) (lf 128106595147973) (lf 128106595147973)) (lf 7315497005) (lf 1105978)) (node (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 8560262135479863541828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943) (lf 7822194192156302082076))) (node (node (node (lf 872488965) (lf 1080973869248479272) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 76974068629516) (lf 16711622839) (lf 16711622839)) (lf 1008927826794610844) (lf 3440955)) (node (node (lf 1187981) (lf 8855464070661142249516) (lf 1187981) (lf 1187981)) (node (lf 125907840344261) (lf 8191210127429340741640) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3375485)) (node (node (lf 2080595991) (lf 109964048269376) (lf 2080595991) (lf 2080595991)) (node (lf 5167947789) (lf 882809985133166628) (lf 5167947789) (lf 5167947789)) (lf 16040911055) (lf 1117004866834595916)) (node (node (lf 1417261) (lf 8265105227498765598796) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 892989) (lf 1116978477548388380))) (node (node (node (lf 1237127) (lf 737320) (lf 1237127) (lf 1237127)) (node (lf 35738356244535) (lf 7231790284410349322248) (lf 35738356244535) (lf 35738356244535)) (lf 15101321433) (lf 3162443)) (node (node (lf 1220755) (lf 7822338321638029361206) (lf 1220755) (lf 1220755)) (node (lf 56630687899719) (lf 8560289124092278980616) (lf 56630687899719) (lf 56630687899719)) (lf 66528037642313) (lf 954848891969896476)) (node (node (lf 1581215) (lf 1008911876090445888) (lf 1581215) (lf 1581215)) (node (lf 909391) (lf 7010555475006696325162) (lf 909391) (lf 909391)) (lf 1085498367919587504) (lf 1106010)) (node (node (lf 4228259887) (lf 8412679184486756958292) (lf 4228259887) (lf 4228259887)) (lf 53332287348809) (lf 3285391) (lf 9150485866255372320796))) (node (node (node (lf 1400971) (lf 7084369473998944649260) (lf 1400971) (lf 1400971)) (node (lf 12953575601) (lf 8191047997842755108872) (lf 12953575601) (lf 12953575601)) (lf 59930162520133) (lf 3391835)) (node (node (lf 1252047977422446610) (lf 8486511180285328752694) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1646665) (lf 8191048005539336503318) (lf 1646665) (lf 1646665)) (lf 1117024664621465800) (lf 1105960)) (node (node (lf 15235080355) (lf 8855355999663247949896) (lf 15235080355) (lf 15235080355)) (node (lf 7584096333) (lf 909835988728627270) (lf 7584096333) (lf 7584096333)) (lf 1859763) (lf 16107233392)) (node (node (lf 132504104607889) (lf 136353669906516) (lf 132504104607889) (lf 132504104607889)) (lf 14564384969) (lf 3162383) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 954868679756480552) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 126458870415456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510321749) (lf 3195179)) (node (node (lf 1302663) (lf 8412634126500250615852) (lf 1302663) (lf 1302663)) (node (lf 46734412161093) (lf 855785093397463048) (lf 46734412161093) (lf 46734412161093)) (lf 108203214755541699262988326) (lf 3359091)) (node (node (lf 85772310036618) (lf 14362001466) (lf 85772310036618) (lf 85772310036618)) (node (lf 128106595131529) (lf 1044926379994693668) (lf 128106595131529) (lf 128106595131529)) (lf 1941677) (lf 12886007872)) (node (node (lf 57727649128487) (lf 125357748158536) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510599237829) (lf 8560289168072744091736) (lf 121510599237829) (lf 121510599237829)) (lf 1693419988264583272) (lf 9150359765465805717532))) (node (node (node (lf 1409392645) (lf 963882476215304232) (lf 1409392645) (lf 1409392645)) (node (lf 16711688377) (lf 855780694075883568) (lf 16711688377) (lf 16711688377)) (lf 53332690034719) (lf 3375425)) (node (node (lf 1450129) (lf 9150666019036560490540) (lf 1450129) (lf 1450129)) (node (lf 125907571875973) (lf 7969876220142187741192) (lf 125907571875973) (lf 125907571875973)) (lf 57731273498665) (lf 3473789)) (node (node (lf 6375596055) (lf 8486421113790339317824) (lf 6375596055) (lf 6375596055)) (node (lf 121509793800333) (lf 828759099599880230) (lf 121509793800333) (lf 121509793800333)) (lf 7584210993) (lf 1035944471588290644)) (node (node (lf 24741897609229) (lf 8412724216084984234060) (lf 24741897609229) (lf 24741897609229)) (lf 135804250415303) (lf 2105565) (lf 7822284264148849655836))) (node (node (node (lf 1188972292932182020) (lf 1117015860944044072) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 35738356211743) (lf 828744803935240200) (lf 35738356211743) (lf 35738356211743)) (lf 1153045214564942040) (lf 3178833)) (node (node (lf 14295408787) (lf 112162400469046) (lf 14295408787) (lf 14295408787)) (node (lf 12027736550504854519879) (lf 828753600296828940) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 132506789404901) (lf 100064886702120)) (node (node (lf 15100780689) (lf 9150593972437638709312) (lf 15100780689) (lf 15100780689)) (node (lf 7449731143) (lf 972878686393663536) (lf 7449731143) (lf 7449731143)) (lf 1007735) (lf 1117015861950873696)) (node (node (lf 4228243495) (lf 1008922871206723668) (lf 4228243495) (lf 4228243495)) (lf 66526963769429) (lf 3514795) (lf 8412634117704157593628))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640153644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17248559281) (lf 891787497707962376) (lf 17248559281) (lf 17248559281)) (lf 107598678058756990325784612) (lf 3318163)) (node (node (lf 10134659209) (lf 131953610063926) (lf 10134659209) (lf 10134659209)) (node (lf 7047028807) (lf 891813891356016662) (lf 7047028807) (lf 7047028807)) (lf 15235375275) (lf 11543863340)) (node (node (lf 55528357437477) (lf 8265096218100487585864) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396716463577138528272) (lf 999917876880851032) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 958565) (lf 774704900767809564)) (node (node (lf 1080969475564863632) (lf 8855446079352376918102) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14564368585) (lf 3178773) (lf 94561892663336)))) (node (node (node (node (lf 1597575) (lf 1035933474257109032) (lf 1597575) (lf 1597575)) (node (lf 9076626847213796245654) (lf 9150621013826612281444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3211569)) (node (node (lf 1187857) (lf 8855392013067104190508) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 972878683709308936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407277777063) (lf 3408249)) (node (node (lf 10478164998020038606868) (lf 15435874362) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99739700883462732043010058) (lf 855780690384781348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676941) (lf 1008916276754251848)) (node (node (lf 57727112224777) (lf 131954818023496) (lf 57727112224777) (lf 57727112224777)) (lf 990910679573217428) (lf 1153058410315186392) (lf 7822239228152575868956))) (node (node (node (lf 4630683653) (lf 1117004865827602472) (lf 4630683653) (lf 4630683653)) (node (lf 94905178115550791936065562) (lf 5682227753418909384712) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1008928926440472734) (lf 3522881)) (node (node (lf 1812127763) (lf 7379562420672666271798) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182341) (lf 7969885227341442498568) (lf 125908377182341) (lf 125908377182341)) (lf 66527500754985) (lf 9060024331)) (node (node (lf 1564831) (lf 7896161332227578953792) (lf 1564831) (lf 1564831)) (node (lf 1062962225558880396) (lf 891813892429758502) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192107185) (lf 14228217940)) (node (node (lf 90673421238059478307602444) (lf 8855464088253328293964) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8191327264458147414166) (lf 17249018081) (lf 8412580074508629049372))) (node (node (node (lf 900799099506311300) (lf 1117018059967332392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886466718) (lf 7969669054559328321544) (lf 12886466718) (lf 12886466718)) (lf 15369789635) (lf 3391829)) (node (node (lf 14295408773) (lf 9150539923744552026166) (lf 14295408773) (lf 14295408773)) (node (lf 118211393167559) (lf 972878683977744396) (lf 118211393167559) (lf 118211393167559)) (lf 132506789404873) (lf 116557292929064)) (node (node (lf 1843393) (lf 126456722931776) (lf 1843393) (lf 1843393)) (node (lf 16040714443) (lf 891817192172601406) (lf 16040714443) (lf 16040714443)) (lf 1007699) (lf 1080989264223535204)) (node (node (lf 35737416605737) (lf 9150593983432754987092) (lf 35737416605737) (lf 35737416605737)) (lf 123709622509781) (lf 3227913) (lf 8265096193911231774748))) (node (node (node (lf 112711552966797) (lf 7379562415175108132908) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033746499) (lf 6272640657369000624136) (lf 5033746499) (lf 5033746499)) (lf 130307766132933) (lf 3514795)) (node (node (lf 1515669) (lf 1026926274868150330) (lf 1515669) (lf 1515669)) (node (lf 7047028805) (lf 7969849206241004863510) (lf 7047028805) (lf 7047028805)) (lf 129757540335786) (lf 963870384875814966)) (node (node (lf 56628540153895) (lf 8265105225299742343240) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 1071978769453793374) (lf 6107603027) (lf 6107603027)) (lf 8121147447) (lf 1008892084880736284)) (node (node (lf 1499315) (lf 125358687682646) (lf 1499315) (lf 1499315)) (lf 16711950553) (lf 3227927) (lf 1035922479140667432))))) (node (node (node (node (node (lf 548869) (lf 1116992771199516712) (lf 548869) (lf 548869)) (node (lf 12416606357) (lf 15301640282) (lf 12416606357) (lf 12416606357)) (lf 104576584825608357357961242) (lf 3391773)) (node (node (lf 9961593105864873607178) (lf 9150449846254446313516) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 13624729795) (lf 7969741112153366380552) (lf 13624729795) (lf 13624729795)) (lf 129757943210180) (lf 3506533)) (node (node (lf 1777849) (lf 1117002666804314170) (lf 1777849) (lf 1777849)) (node (lf 7047028745) (lf 891813891624452122) (lf 7047028745) (lf 7047028745)) (lf 7584194605) (lf 12214919222)) (node (node (lf 126455045701766) (lf 1117002666804461640) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134419) (lf 8560262132181328658494) (lf 14430134419) (lf 14430134419)) (lf 16712130775) (lf 7084324429206577840156))) (node (node (node (lf 1597587) (lf 1008916274136809512) (lf 1597587) (lf 1597587)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3522871)) (node (node (lf 139273) (lf 8855446056262632734764) (lf 139273) (lf 139273)) (node (lf 125907840311491) (lf 7305766411889671651336) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 3539321)) (node (node (lf 14832345229) (lf 8412616123096857378880) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 122058139484196) (lf 1679437) (lf 1679437)) (lf 1648379043718479918) (lf 13422878792)) (node (node (lf 10994466657705893576714) (lf 8486457149184428113996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 52232775721031) (lf 1007707) (lf 900805692213379100))) (node (node (node (lf 13221601413) (lf 14227767336) (lf 13221601413) (lf 13221601413)) (node (lf 4362575901) (lf 7969624018563054534664) (lf 4362575901) (lf 4362575901)) (lf 1843297) (lf 3227975)) (node (node (lf 46731190509587) (lf 8855337975369133785142) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670172895966150788) (lf 8191327221019652587528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66527500738633) (lf 819740903148535836)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 647243) (lf 1071957877524906022) (lf 647243) (lf 647243)) (lf 141303419314353) (lf 1117010364392734806)) (node (node (lf 129754184654988) (lf 131955086458956) (lf 129754184654988) (lf 129754184654988)) (lf 53332287348821) (lf 1157561459784024256) (lf 900805693421453340))) (node (node (node (lf 614411) (lf 16107044904) (lf 614411) (lf 614411)) (node (lf 175926223028272) (lf 7305604282303086018568) (lf 175926223028272) (lf 175926223028272)) (lf 1859779) (lf 3178841)) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (node (lf 8486466154191170060422) (lf 7969885233938512265236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803273) (lf 131950455947304)) (node (node (lf 2886000675) (lf 918844281186779208) (lf 2886000675) (lf 2886000675)) (node (lf 6510190665) (lf 1071961177267748926) (lf 6510190665) (lf 6510190665)) (lf 2023635) (lf 1117019160754192486)) (node (node (lf 91882494582086001678942224) (lf 126458065109076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136904298930391) (lf 3195149) (lf 1026906483659063324)))) (node (node (node (node (lf 1138821) (lf 117653516009512) (lf 1138821) (lf 1138821)) (node (lf 1507476) (lf 8486529217773582450784) (lf 1507476) (lf 1507476)) (lf 6241869909) (lf 3162407)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (node (lf 8338874188302428700867) (lf 828759097586614280) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 1035940071326974010) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 110514274869385) (lf 7969885237237047148570) (lf 110514274869385) (lf 110514274869385)) (lf 1974509) (lf 1138746)) (node (node (lf 22542605918217) (lf 8486529204579442917448) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632852) (lf 8191327255104513048646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871) (lf 7895981168451274506268))) (node (node (node (lf 1409359877) (lf 1117002666804314152) (lf 1409359877) (lf 1409359877)) (node (lf 1581241) (lf 747674512212148236) (lf 1581241) (lf 1581241)) (lf 1826911) (lf 3506491)) (node (node (lf 11879456909) (lf 9150611975841031946284) (lf 11879456909) (lf 11879456909)) (node (lf 112713432342661) (lf 8560145008904202862600) (lf 112713432342661) (lf 112713432342661)) (lf 62129454243941) (lf 3391869)) (node (node (lf 4228112411) (lf 7822338327135587500096) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939107644646129676) (lf 972886377069330468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131957436235982) (lf 13691347020)) (node (node (lf 26941055131685) (lf 117661435084876) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151174) (lf 761917) (lf 10469457948))) (node (node (node (lf 1368199) (lf 1026943867054456872) (lf 1368199) (lf 1368199)) (node (lf 35738356244527) (lf 7305577260705321746440) (lf 35738356244527) (lf 35738356244527)) (lf 17248821471) (lf 3244363)) (node (node (lf 14295408787) (lf 7896125297933001785398) (lf 14295408787) (lf 14295408787)) (node (lf 56630687883331) (lf 828744804203675660) (lf 56630687883331) (lf 56630687883331)) (lf 66528037642281) (lf 963856091224653852)) (node (node (lf 1843359) (lf 12885639232) (lf 1843359) (lf 1843359)) (node (lf 5302214727) (lf 891813892698193962) (lf 5302214727) (lf 5302214727)) (lf 1153054011731837104) (lf 1138778)) (node (node (lf 7449485359) (lf 8855401042256591503444) (lf 7449485359) (lf 7449485359)) (lf 66526963769431) (lf 3318163) (lf 109961632350236))) (node (node (node (lf 1663115) (lf 9150404810258172526636) (lf 1663115) (lf 1663115)) (node (lf 12953526449) (lf 747672307484622856) (lf 12953526449) (lf 12953526449)) (lf 59930430971973) (lf 3440987)) (node (node (lf 14429905047) (lf 123157516910646) (lf 14429905047) (lf 14429905047)) (node (lf 4899528773) (lf 828753600967917590) (lf 4899528773) (lf 4899528773)) (lf 1117024664621449416) (lf 1138728)) (node (node (lf 12013887651) (lf 112163608428616) (lf 12013887651) (lf 12013887651)) (node (lf 7584096329) (lf 972886383511928902) (lf 7584096329) (lf 7584096329)) (lf 1728691) (lf 16107266160)) (node (node (lf 105564995944592) (lf 14362034262) (lf 105564995944592) (lf 105564995944592)) (lf 16711885015) (lf 3244303) (lf 125354795368476)))) (node (node (node (node (lf 1138823) (lf 963875879145439272) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503578646) (lf 9150666047623862812768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321741) (lf 3244331)) (node (node (lf 1695879) (lf 8855355984270085161004) (lf 1695879) (lf 1695879)) (node (lf 55530505183301) (lf 882806691161735176) (lf 55530505183301) (lf 55530505183301)) (lf 128108608643271) (lf 3391859)) (node (node (lf 86871821664394) (lf 737338) (lf 86871821664394) (lf 86871821664394)) (node (lf 972888033719779464) (lf 855777391849848868) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175177957) (lf 918844284475113544)) (node (node (lf 57727112241161) (lf 9150620998433449492552) (lf 57727112241161) (lf 57727112241161)) (lf 119311307415701) (lf 1693419988264583256) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 1008918473160097832) (lf 2483134469) (lf 2483134469)) (node (lf 34638576050203) (lf 104465953628222) (lf 34638576050203) (lf 34638576050203)) (lf 105784551419033653416149022) (lf 3408193)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 125908377247941) (lf 8191237149027105013768) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642343) (lf 3506557)) (node (node (lf 6375858207) (lf 8855355995265201438784) (lf 6375858207) (lf 6375858207)) (node (lf 130305886822541) (lf 8560081975002093977638) (lf 130305886822541) (lf 130305886822541)) (lf 7584161841) (lf 1080980467862077524)) (node (node (lf 26941055082509) (lf 8486511192379956658252) (lf 26941055082509) (lf 26941055082509)) (lf 119311441649815) (lf 1941725) (lf 7896071240443822080028))) (node (node (node (lf 1188989885118226436) (lf 15033172008) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34638576148527) (lf 7010438362724686807048) (lf 34638576148527) (lf 34638576148527)) (lf 6913040483) (lf 3244369)) (node (node (lf 1286293) (lf 7896161326730020814902) (lf 1286293) (lf 1286293)) (node (lf 12027736550504854511682) (lf 7010510422517748121612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136904835916005) (lf 109960223064104)) (node (node (lf 15101075613) (lf 123158187999296) (lf 15101075613) (lf 15101075613)) (node (lf 7449862223) (lf 1044936280431722544) (lf 7449862223) (lf 7449862223)) (lf 974947) (lf 15033491552)) (node (node (lf 7449468967) (lf 14227816532) (lf 7449468967) (lf 7449468967)) (lf 66526426865737) (lf 3547567) (lf 9150503880653881835548))) (node (node (node (lf 95118293082253) (lf 1026915279751823404) (lf 95118293082253) (lf 95118293082253)) (node (lf 1153027620231119024) (lf 909801896485879816) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 107598678076771388835266596) (lf 3408225)) (node (node (lf 1237129) (lf 136351656640566) (lf 1237129) (lf 1237129)) (node (lf 4899528713) (lf 972878684648833046) (lf 4899528713) (lf 4899528713)) (lf 130857723248842) (lf 900819990092513334)) (node (node (lf 88255274378863047984037892) (lf 8412670170690432434248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396716473472877395984) (lf 1044953873154637912) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 958549) (lf 85765799608348)) (node (node (lf 131954281685136) (lf 9150593984532266614870) (lf 131954281685136) (lf 131954281685136)) (lf 16711885013) (lf 3195157) (lf 864785690750451752)))) (node (node (node (node (lf 1204363) (lf 1116998268757737512) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241755165) (lf 3244337)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 112713432342723) (lf 999900281473581064) (lf 112713432342723) (lf 112713432342723)) (lf 135805324288199) (lf 3424633)) (node (node (lf 10478164998020038606860) (lf 16107044922) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12175202411205714526218) (lf 1044931877552914468) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15906676909) (lf 1026930675263766600)) (node (node (lf 57727649128457) (lf 136352864600136) (lf 57727649128457) (lf 57727649128457)) (lf 972894631594852500) (lf 1153058410315186360) (lf 819740900128636956))) (node (node (node (lf 9463472261) (lf 13690830888) (lf 9463472261) (lf 9463472261)) (node (lf 4362575931) (lf 828739306377019400) (lf 4362575931) (lf 4362575931)) (lf 123160269340830) (lf 3547567)) (node (node (lf 10403094675) (lf 8486367065097252634678) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172896167502018) (lf 8191246156226359771144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273269289) (lf 100064618266635)) (node (node (lf 1826975) (lf 8265096213702441074752) (lf 1826975) (lf 1826975)) (node (lf 1062970472097464460) (lf 909828290939273254) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419363561) (lf 117656804606038)) (node (node (lf 97318390292621) (lf 9150611993433217990732) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061571222) (lf 17249018049) (lf 8486367050803601473564))) (node (node (node (lf 1138699) (lf 15301640232) (lf 1138699) (lf 1138699)) (node (lf 105565935550622) (lf 8191029983444245594120) (lf 105565935550622) (lf 105565935550622)) (lf 15369789603) (lf 3424597)) (node (node (lf 1745045) (lf 116560447045686) (lf 1745045) (lf 1745045)) (node (lf 127008023060679) (lf 7969885229540465754124) (lf 127008023060679) (lf 127008023060679)) (lf 136904835915977) (lf 117656804573224)) (node (node (lf 15101075601) (lf 9150666030031676768320) (lf 15101075601) (lf 15101075601)) (node (lf 14966972615) (lf 909831590682116158) (lf 14966972615) (lf 14966972615)) (lf 811091) (lf 1117018061242564708)) (node (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 119311441764553) (lf 3260681) (lf 8412670146501176623132))) (node (node (node (lf 6346382602072256233604) (lf 7822284272944942678060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 13356277955) (lf 6494001586253917896712) (lf 13356277955) (lf 13356277955)) (lf 1062977070778040516) (lf 3375461)) (node (node (lf 1777813) (lf 1116998268757737530) (lf 1777813) (lf 1777813)) (node (lf 4899512329) (lf 8191210135125922136086) (lf 4899512329) (lf 4899512329)) (lf 130857051963562) (lf 963870385144250422)) (node (node (lf 56628540137507) (lf 9150548940839411433544) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107619411) (lf 7969885257028256448574) (lf 6107619411) (lf 6107619411)) (lf 7986798679) (lf 1035913683047612444)) (node (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (lf 16711885001) (lf 3277079) (lf 1080958476085461032))))) (node (node (node (node (node (lf 548883) (lf 12214255656) (lf 548883) (lf 548883)) (node (lf 1507506) (lf 15435874394) (lf 1507506) (lf 1507506)) (lf 104576584816600607743361050) (lf 3490077)) (node (node (lf 1187979) (lf 105564659515436) (lf 1187979) (lf 1187979)) (node (lf 14161600707) (lf 8560036922513145774088) (lf 14161600707) (lf 14161600707)) (lf 1892455) (lf 3539301)) (node (node (lf 972878684649324680) (lf 13422362682) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 99135754527523827993837576) (lf 972878684917268506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7315693645) (lf 116557292929082)) (node (node (lf 1035927981061849222) (lf 13422510152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 7969885260326791331908) (lf 1744981) (lf 1744981)) (lf 16712130743) (lf 7379472334386467536924))) (node (node (node (lf 1597603) (lf 1026930672914726952) (lf 1597603) (lf 1597603)) (node (lf 12953526455) (lf 136355548954736) (lf 12953526455) (lf 12953526455)) (lf 14832803997) (lf 3359035)) (node (node (lf 401425) (lf 9150593961442522431532) (lf 401425) (lf 401425)) (node (lf 125908377182403) (lf 7453340364479616499720) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 121506572181645) (lf 8486403099391829803072) (lf 121506572181645) (lf 121506572181645)) (node (lf 5167996941) (lf 127555697704996) (lf 5167996941) (lf 5167996941)) (lf 16175194343) (lf 1008918475777507404)) (node (node (lf 11611234467) (lf 8855392030659290234956) (lf 11611234467) (lf 11611234467)) (lf 52232775720983) (lf 1007675) (lf 954848888547131420))) (node (node (node (lf 13221666949) (lf 14362001448) (lf 13221666949) (lf 13221666949)) (node (lf 4094009373) (lf 8190984947447971807240) (lf 4094009373) (lf 4094009373)) (lf 6510338137) (lf 3260743)) (node (node (lf 1243008891726479364) (lf 9150485880549023481910) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8412670172896167501956) (lf 8560262102494514708488) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 66527500738601) (lf 85770967138332)) (node (node (lf 1302685) (lf 8265105220901695832128) (lf 1302685) (lf 1302685)) (node (lf 647239) (lf 7969885243834116915238) (lf 647239) (lf 647239)) (lf 1153054011731837160) (lf 14362402902)) (node (node (lf 3288719403) (lf 136353133035596) (lf 3288719403) (lf 3288719403)) (lf 48934106603593) (lf 3162371) (lf 8412616103305648078876))) (node (node (node (lf 1155211) (lf 16643981352) (lf 1155211) (lf 1155211)) (node (lf 175926223011888) (lf 7453178234893030866952) (lf 175926223011888) (lf 175926223011888)) (lf 1859747) (lf 3277145)) (node (node (lf 1237015) (lf 12214550582) (lf 1237015) (lf 1237015)) (node (lf 8486466157489772093574) (lf 828747003898052630) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1080992019110461640) (lf 131950724382760)) (node (node (lf 11476983971) (lf 8265060189303468556360) (lf 11476983971) (lf 11476983971)) (node (lf 7583932489) (lf 891820490707484740) (lf 7583932489) (lf 7583932489)) (lf 2023603) (lf 15436177510)) (node (node (lf 132504104607917) (lf 9150666041026793046100) (lf 132504104607917) (lf 132504104607917)) (lf 15101272279) (lf 3244301) (lf 10469720092)))) (node (node (node (node (lf 1204357) (lf 475176) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9150612004428334268512) (lf 1499191) (lf 1499191)) (lf 6241869901) (lf 3211559)) (node (node (lf 1302667) (lf 7822338316140471222316) (lf 1302667) (lf 1302667)) (node (lf 1613893) (lf 7969786148149640167432) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 3457393)) (node (node (lf 85232590957989897410068490) (lf 13690830906) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128107668906183) (lf 792724797103849508) (lf 128107668906183) (lf 128107668906183)) (lf 1941733) (lf 963875882702389312)) (node (node (lf 57727112241189) (lf 8855464086054305038408) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726246480931749908) (lf 8560262136579375169606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2039929) (lf 8412490002516081475612))) (node (node (node (lf 2483101701) (lf 13422362664) (lf 2483101701) (lf 2483101701)) (node (lf 16711688377) (lf 792710508485935116) (lf 16711688377) (lf 16711688377)) (lf 53332690034775) (lf 3522875)) (node (node (lf 1187977) (lf 125355869110316) (lf 1187977) (lf 1187977)) (node (lf 125908377215173) (lf 7305793433487435923464) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755045) (lf 3416479)) (node (node (lf 6375596059) (lf 7896125303430559924288) (lf 6375596059) (lf 6375596059)) (node (lf 121509793849541) (lf 828755801064947750) (lf 121509793849541) (lf 121509793849541)) (lf 1974385) (lf 963886877550231636)) (node (node (lf 26941055131661) (lf 1026932871938129996) (lf 26941055131661) (lf 26941055131661)) (lf 119311441748167) (lf 14020074998952721350716) (lf 7379562406379015110684))) (node (node (node (lf 1630343) (lf 1035951066443415592) (lf 1630343) (lf 1630343)) (node (lf 35738356244511) (lf 7969660047360073564168) (lf 35738356244511) (lf 35738356244511)) (lf 15101305049) (lf 3391821)) (node (node (lf 10537312403) (lf 8265060179407863906358) (lf 10537312403) (lf 10537312403)) (node (lf 12027664488512367419458) (lf 855760899175383052) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 62129453998121) (lf 10470088732)) (node (node (lf 1581213) (lf 8486511185782886891584) (lf 1581213) (lf 1581213)) (node (lf 6375989323) (lf 855785096081817648) (lf 6375989323) (lf 6375989323)) (lf 1153054011731804336) (lf 1035951068658057312)) (node (node (lf 3154468903) (lf 9150548947436481200212) (lf 3154468903) (lf 3154468903)) (lf 66526426882121) (lf 3449251) (lf 7822338307344378200092))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 141300197695665) (lf 792708304429416456) (lf 141300197695665) (lf 141300197695665)) (lf 107598678076773038304280644) (lf 3490139)) (node (node (lf 7896026205551422750854) (lf 125356540198966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259987013) (lf 828759098526138390) (lf 57729259987013) (lf 57729259987013)) (lf 16040878251) (lf 900814492534374444)) (node (node (lf 15235113123) (lf 7896161336625625464904) (lf 15235113123) (lf 15235113123)) (node (lf 6510157841) (lf 999907981276201030) (lf 6510157841) (lf 6510157841)) (lf 135255098540210) (lf 16644104312)) (node (node (lf 131954281685164) (lf 8412724221582542372950) (lf 131954281685164) (lf 131954281685164)) (lf 136904298930389) (lf 3260687) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 1008911876090232872) (lf 1204359) (lf 1204359)) (node (lf 11437512780695877238806) (lf 131956428636256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510321693) (lf 3457325)) (node (node (lf 1695903) (lf 9150503889449974857772) (lf 1695903) (lf 1695903)) (node (lf 55531042054213) (lf 891813890416492552) (lf 55531042054213) (lf 55531042054213)) (lf 135805726957799) (lf 3252619)) (node (node (lf 1286173) (lf 15033172026) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258696) (lf 891806189405683748) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175177933) (lf 954873081225707592)) (node (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 121510330671253) (lf 1693419988130267224) (lf 819740897981153308))) (node (node (node (lf 4630618117) (lf 1026932871938015272) (lf 4630618117) (lf 4630618117)) (node (lf 94905178124558541550665770) (lf 104465953677374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12913148743045081579550) (lf 3440961)) (node (node (lf 1812111379) (lf 900819985864540214) (lf 1812111379) (lf 1812111379)) (node (lf 117111747289221) (lf 8560172030501967134728) (lf 117111747289221) (lf 117111747289221)) (lf 62129454243881) (lf 3539325)) (node (node (lf 1302683) (lf 9150503900445091135552) (lf 1302683) (lf 1302683)) (node (lf 1062970472097464516) (lf 855785095410728998) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13577312605488510992432) (lf 1117009264881107028)) (node (node (lf 90673421238059478307651620) (lf 9150593979034708475980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122609976533143) (lf 17181802716) (lf 864776896402423836))) (node (node (node (lf 9740205152083120300036) (lf 1035953265466703912) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 105565935550622) (lf 7305586267904576503816) (lf 105565935550622) (lf 105565935550622)) (lf 15504023779) (lf 3342673)) (node (node (lf 14295474325) (lf 954863182601158710) (lf 14295474325) (lf 14295474325)) (node (lf 118210990497987) (lf 7010555458514021908492) (lf 118210990497987) (lf 118210990497987)) (lf 128108608659657) (lf 109960491499560)) (node (node (lf 1581201) (lf 8486529200181396406336) (lf 1581201) (lf 1581201)) (node (lf 13893198023) (lf 7969885249331675054128) (lf 13893198023) (lf 13893198023)) (lf 974931) (lf 15033524320)) (node (node (lf 7449600047) (lf 8412724220483030745172) (lf 7449600047) (lf 7449600047)) (lf 66526963769417) (lf 3178761) (lf 112160655638556))) (node (node (node (lf 95118293049477) (lf 1116987273641410604) (lf 95118293049477) (lf 95118293049477)) (node (lf 4765294659) (lf 999873890375467016) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304034852) (lf 3440993)) (node (node (lf 1515671) (lf 900825483422728250) (lf 1515671) (lf 1515671)) (node (lf 57729259986953) (lf 999900282413105174) (lf 57729259986953) (lf 57729259986953)) (lf 130857723248810) (lf 900819990360948790)) (node (node (lf 10773348921001831055364) (lf 9150539933640156676168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 1071975470918910040) (lf 1728595) (lf 1728595)) (lf 8121147495) (lf 864776894657396764)) (node (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (lf 136904298930377) (lf 3162391) (lf 918828887084204072)))) (node (node (node (node (lf 1335435) (lf 12885426216) (lf 1335435) (lf 1335435)) (node (lf 9076653868811560468630) (lf 9150666049822886068324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3309873)) (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (node (lf 117111478853827) (lf 1044936277747367944) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266394310) (lf 3449251)) (node (node (lf 10537361557) (lf 16643981370) (lf 10537361557) (lf 10537361557)) (node (lf 13893214411) (lf 104465953177636) (lf 13893214411) (lf 13893214411)) (lf 15906480301) (lf 1035937874518523976)) (node (node (lf 10920940892388331929636) (lf 7896161338824648720460) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 990909030104334484) (lf 1153058410315055288) (lf 8412535038512355262492))) (node (node (node (lf 10000343173) (lf 963886874261880872) (lf 10000343173) (lf 10000343173)) (node (lf 4094124077) (lf 7010393326728413020168) (lf 4094124077) (lf 4094124077)) (lf 123160269275294) (lf 3227973)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (node (lf 7822338331541218279556) (lf 8560181037701221892104) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642341) (lf 109960223064075)) (node (node (lf 10671579287) (lf 8486457142587358347328) (lf 10671579287) (lf 10671579287)) (node (lf 8707854107422429315212) (lf 972878685722574886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192074417) (lf 1008923973335646294)) (node (node (lf 129754184655018) (lf 125358016593996) (lf 129754184655018) (lf 129754184655018)) (lf 9076770979996205891734) (lf 17248952545) (lf 9150449837458353291292))) (node (node (node (lf 106507) (lf 1117019159478976552) (lf 106507) (lf 106507)) (node (lf 12819284126) (lf 6125012661583527231496) (lf 12819284126) (lf 12819284126)) (lf 1892579) (lf 3473749)) (node (node (lf 10537312389) (lf 8265105215404137693238) (lf 10537312389) (lf 10537312389)) (node (lf 127008023044291) (lf 891813891221798932) (lf 127008023044291) (lf 127008023044291)) (lf 136905372803301) (lf 123154362794024)) (node (node (lf 1008911880251736208) (lf 131954281152576) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 16040714439) (lf 972881985465417790) (lf 16040714439) (lf 16040714439)) (lf 679987) (lf 15301959780)) (node (node (lf 62126769446957) (lf 8486529211176512684116) (lf 62126769446957) (lf 62126769446957)) (lf 136903762043093) (lf 3293449) (lf 116558702215196))) (node (node (node (lf 7526974222789667537028) (lf 7896071249239915102252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 13624713411) (lf 828753600028393480) (lf 13624713411) (lf 13624713411)) (lf 129757943210210) (lf 3391845)) (node (node (lf 14563844233) (lf 12885426234) (lf 14563844233) (lf 14563844233)) (node (lf 48933166948361) (lf 7969885235038023893014) (lf 48933166948361) (lf 48933166948361)) (lf 1941613) (lf 1008906381149601846)) (node (node (lf 10847144907794660253730) (lf 117661166649416) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14430150867) (lf 8191246185913173721150) (lf 14430150867) (lf 14430150867)) (lf 7986798647) (lf 10469310492)) (node (node (lf 1466515) (lf 9150666042126304673878) (lf 1466515) (lf 1466515)) (lf 9150593986187843240136) (lf 3293463) (lf 1116987273641295912))))))
set_option maxRecDepth 524288 in
private def p18400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144427d4be997d2098209cc04b0271316628b85b698af14b462ac45f09f518961ee837f0c49314e13b82ce98a314a404c4c4f8a26070a626c3610a59312e22c84fa9893143427d4c478a5e139a619c32b00e130be212839a983f2ff43554c01804e0b022f9c0eb0bee17ca5e8c5f10a4b19cc2924bcb86be09f41714b9f8a021aa2309c1c70c26018a35bc5010cf51ad628885b68d5f083c12e46ad84fa0b0a354c5af0c76098a140c42102bd087614182810add086610c856704391a9e02f8c00893b013c24e469f814a30ca30fc34f0c3d1a462558bd08d1b02cc0fa468b80be30ba307c1cf0c1d11d61818bca8807169420144738ae611ca0d2c57308e90436030810c80e7017c039406380c60692087c061021d0c76032831c8637019418d407180be01c21c8c57507210e3e2ba838e871b15d41c645938ae2164a11bc5a7046d101e2d28406880b169420246898b4a2e7a11dc5a7047508e62d382388b2f15c42cb438b8aea0e2a23bc57308ed11be2b9846e88e315cc23846818d3e1a0233dc6af0d59193e357864e8c0b1abc302464b8d4e307a2e3c6a70b8d18f6353864a8c7718f431d462f8c7a18ba30cc63d0c31184631e86108cf319ec33c46618cf61982328c67b0ca1181e33d86068d071a4434446498d22192232bc6910d0518c631886568ce719cc346460b8ce6182a338c68b0ce1199e345866680131aa400446098d5218222d7c6b70b5d1ace35a85ae8d5b1ab42d746ab8d5616ba358c6b30b5d172635885ae8013172400445c78b8e00225fdc0bb17f5304e2d28c128cc716e4331432380da0c8a041c067010502060338080830701340c14187809a061a0c2c04d030906260268188835301ac0d44ba780d62e9a171c04f05c503be02580ee80ff019c03f407d80ce01f202dc04900b50446034811085cb013c17242e7809e0b9a170c04f05c12f6e2c18bda97770a145dd4c4588ca00a2349c0a30d25310e2c2859a9883170c5d14c3f889e11442db42e9809e0ba2616c13d088518062d982748bd71a9c3004085810a30b42f541398272026261ec2dd077d2ffe1798bfe8bdf17bc0424c01980201ca61dc2350e1930e610880e8986f0eac0754c3583d202622fdc0850bf603aa002c055000a0b3a619c2fd06e130c604681f4985f00ac0394c2d8d4e194c1b94c2b81560262614c5db00ad309e0178054886f100421b4c25817603aa611c5db0ca930861528482983f17ac042469581c60e7a2b0c6af0d2a1582029c18d005e014a30ec5db0c391a5e01880548c7f1a5c31f4c1d8a7e10f260dc53f03e930066008084983330341334c17815a07b260ac5db0bcd304e205837d085e1012608c42f1421068e03181a2981f090c0ed82668c531abc3144c0d8d3a18da605c593181316bc34d86af0d59044e03480bd023e044a2e9c5d30cc12f565ea84488d7308b4103466b8d5e19aa319c1e304c1189e31386b90c651a7634f869c8be317c4042465b8d5e196a603c0d5041130162578ba48bb71a5c2ed469383221a4a5fec6b90c4d186e04b825e8c27184c30d81e48d2700b402945e58d52179233ec4710ac21a4c33e460f80c605945fe81a50c1e300e3548612980317ac35385e28bdb17b40424bff810a0b442f686458d2e19125fec16502fd187e13d83ab05a9186e354861a8b97172c04245fb8bf61a5c2f645cb8b9617ba2e6c5cd0c3d17de35385f68bfb04ec12f45cb8b9617f40744bfb825603a2306c6a70c19180e35486028c831a9c3204bf9811607b22fac6a90be91a4e35c86928d1f08942ce45d18ba21a3a08ac069022918961548425073117562ea862482d705a40b5856e97ef13742cd45d38ba61a8a319c63304c52fd62bb84b90b21046e085811a97bb2f7431345cf8d3a173c31b8260875b15f416583ac97e707ec1044bf1844a167a5edc5b917b52fbe2d6826297db03b41df465d889215d41bc86770cba0e325f5c37f17c12fa631986218d7218825f3c14504b92f96118820897c70dfc1f08be1884e035c1cd4bdf845a037410445958ae21652337c58507da16f4117859e8cbb1a7c32e462d8cde19ec31646698d7219a25eec6b90d312f6e26c859a97b302cc0f6466389ca166a32cc6590d72198a5ebc1eb013114e629c85b687df0fbc2dd859a97ab1a7434f867697a715d41e3837907150f0614283c097a32f2c1798aba979f16ec2d14bcd8116023421f4bcb86020bc455f4bc9809e0b8c2c482e080070014001834705e20ea41678bc781d6191c5e2c68b0bf912761718495892a12742b74bc3827a10fa5e0c091012a00a25dfc57308ee2ef62d786810d3e1ac25ddc04f06ae0b825dcc5630ad20ef25dbc13d08752ed62de85a29767160c2d04bb18112024c0af4baf809202c402d431380920c4c02d443d816609b40fa43c180da0d5c19143bb878215941dd4439887a025c21c4bad8b5e098435686af0c692eae21485b6975316bc33486b90d552e9e0b381a8974b15c42c984710d3619fe357867e836f06dc30bc5af0c2e1a443594ba38a3e2e8621085b6973f102c20249f38b7608ac4ecc3fb0b3d27364e689d9079227ca4e6c3cd07a627325cec57109a20f5c2cb4b9b8ae215ec2ca49419282090c44d4b9987020e0c0144b978b4e07e4125823d046d2e5620585a5085e0df4201419f82f6067a2c8c5710b21) (ReplayFast.packedGroup 6 0x2bdc17a80b50d7e015438c871f0bae0b342e3817d1a3e1bd25c8c095012611025bcc6d907da0254049804d08822d02571c6d9012a024c02483ed1a19292e0278a4b05ea0bf45714a4b809e012452682ed14951c0e1b6870296cf0bd417e8b6696e7341c37286de95df122c5bc42298b0e08a45774acb809e01245658b91060a2af2565c2f505e62b2a3a0c51d0b6d1cce0278049158a0bd45c646d99a1e1b62372c4e309be1b541b686e48dbb0de41c546d98db208c45b946d9809e012c02487330dbe343c1dd86dd078a0f2c36d86d5062e0c5427282a90dca0dac36c47339a4208bc2de859f0b06159c6648d1f17be34743a08d15078a1cca690c04b009208c408380d51761347e2c38225043534760268d0f1681346e0f182669a0f135426f8d071a2a0db4381817b0ec13466027804d00920bc41818a829a2f345c1e283d10e31345e38d83c70e7d341e26a84e31a0d187630e81e48e671ccc0bd86f89a2b1bfc0bd874e9a27025404985850881344622f84a48e831d0437d817b0db9343e04a8093087d34362208a9c96f72dbc2468b7a9a17013c5b74a9183162a42684ca7103162a3258cc191031a2c62683c6f502f61c7a682c51d1a073274103421b809a012c0fd821a9a03013c0248a97031a2c82614c04f00922a5c0c88b50800b177432382f5000913ce27884f3093d19361b88c290ca918fe31f864c85c72f041714cff86be0b8a67ec33119f709fc1914cf9816609ac0af844b020d05ae0b58182821f100408745f1826617c22a7c0ab024201f22a5c54b0b62153a67bc0a900b533d663c859699e71a6c33f846e99df141c6774cf184462fca677c295098a11ba570c45715c1034e0ff80d30415070628f807b0381336e15082b300513366022808298ab01b40358c54989f10ec033806b189d2bbe2de859c8e1b2bbc5998211169d1bce2b883d7082e06ca21dc70d08761bcc11685c307f6167c27ec09100da01ac2b1858309f92c2621085c30d692b8626b847c887710ec379c6f30ee12b6e56d847e88ef05cc23b443b887608b457087488877053c21d47578b06167221dc3a3045a0244047806908761d5c66d8b088eaf1d5c217874c999b007c0c14c7f87ca3322379c6f302b61d5a5dcc55d041a030c1c74adb8ad6081a39dc66107151bf628a85b68de71bcc0a786d08def10a419e46f38dee1cec66c874d0de6105c11f85710b4e1bf428486ab0cd2304c3a48445199e0244047806d00d60dfc21f83e1077a2ee42c484fd89f613f4286852c8dfb01b40358c4b0ebd1bde20b86f3047e15c42d3822d07a633b437b857b0b2a1a6c33d85090ebd1bde1e984170ae2019c0348ccd0e0219ec63f869b018616542cb8adb0af2131437e83eb0ded33b6036806b189533ae22b847e8cef19dc2244ce980ce01ac28e81c299bb019c03581e719b9339e2da81c0987b019c034842701c604a2615c58918790f6e20f83db19152b5e56b86e1095e1b8a56bc4bb098e1d620d9cc2b0b9106b60d981ad15ad2c6e56781af1635339603680670679338e2b88c0919c313342c94c7f882615c41e986b30b92198463f4cdf86f60e3266ec51903811ac6358865708dd336e3688cd982161d3266bc08703e9085610a85d50b2533562b5820a99a7131c25f86e68c4718a43114cd18a061aca667c0f101ee08322eac5d50d49307e0858c1f04713336036806b0a12333260ac02b00aa30543454ccd98961c02665c5d3071933262c2859e998f17443584cc599360e2a583c67f0cf615642384ae18b0a0fb42de859e95b72b84583811915b5330e0228080998321044188295104503b6076837f07320ef41df835d18c532fe0b6816f0add318e13e8c62997b06745a14cbb81b2083265cc13b013132de0598cb5827a0262659c35f05cd32b60258cac996315c45cd8243181132be12181df175932b602783ba88c300ac1938070821b04ac05d810c86e7308c1b941a38a2213da0b1c1630366068a0e3c4610b1615ba09fc1c702c606b403140bf827e02fc07742c786ae0b1a655c3db07c60afa654c45508e1329e1bc83c5071919f622a867c980f08c46034ca5883e16da651c5b90b3902f605e8110994314342db42c7850a0b8a15ec5b90b6d004e15e8013058d327e022833104fe0afa63ac4df18e932762b58482993719843594c998b7616da64bc40b0891325632d867f08de15741c54c9389c211f2648c22d0419323e1bf839c991b0abc1d04c8b86fe0e6a644c2b50905321e2df85b6990b116427a46078c0e1aca641c6610d461652640c5c10b6d19de33a86770cb631fe34e838d0aae165263ec0e1073d31ee22e845b005131c620b8c70961710345854c79981a098a0a9c1530292026263bc0e3041531d622c847e98e730242c84c7180c2017c637c245023930ae34e859496170dec2034aeb80ce30aa574c27d06120b8209ac04500fd04b6096812b18dd04b60968ae902662c2a096c131025a04d45754c6f825e04b457e4c6d88be13d2635c09f065200dc3534c69807a01fa5e7c51f067d0c4e5da8bcf02bd01060588041062530e60988c3898cf028401b832b00e5312e2878c4a828b05142204c4588ce3112144c06702510a1e14482870add09ce13985b684df09bc2db4c6583f6081a631c30b05c5318601582fd0656015462fcc1500e131762a285b698b7)) (q (ReplayFast.packedGroup 6 0x5de00b8019009e02940268b3b178a177436040c58096013c579804d167608645ad81d304221af42e540538032013c0258af3005a12ac1e1804d167610b406280530ea605dc0bf82490422086437f417f809e2d445ad826b0e220994606859682ef005c0278019085a014c02686bf167500b62a7804b0032012406181068033005c0278389020a1c8408282eb0d86153c00b802d009e006c00580a30e7a02d400c85f30dbe06440e486930bae17642ef860d0bea18242e686d502c205fc24381e5058611a40bb41e584e202240058387056a032408b807d0356311c0f242718112006c005807f057e045c1384019814600b4175804f0dbe064434985d90bca182436a801906062b7200cc1610036002c00c81b5064a05d423482c08033013c00c80730e0606ac0d781a9162d1cf6027804b06062bfa361c6c3002d0e261c4826d05d6013c21e86cd0db30bf41828b888d9b022400d800b0cba07cc28f851d058117ce02786c88713013c2f98389183a04141758095009e006c00586cd058211e419184f48d9b0c0c17e8b868be709b4140826f009e0e2608286c88503024c0448429050109c61c380c88233013c0268c291675044621382be802f013c024854f152e293c02780491496012402782eb0126022400d800b0786005c1c383d107120f5455782bf02220464210815f04661d4a08cc6e50b6e09c45d8844d0b7632b43a2411185d6005c1c3801b0016013c0248389155e0afc37283d507a210a41e185b7022210b465681511a2d04460278049157a113436c8752802f01240278093002e046452085f314ca048408845f38092013c0258a570186046452083c3016a0254044800b025603ac2fc86030be601fc03e851f0d9a29cc543872f0e7a0e840858cfd1572043c2db8abd089a2eda543c51f009e012c1dd85b704e211345d84a73809e012419982f9155d1b3636680810d9517ce024804f0096295c05a812b01d617e42fa8117019200e453941198092013c0258a57016a2a1c532812b0be60462543c093002e0452527c049009e012c52b83a3149e2aec1d38a8715790466019811901912a1e04a809308851c7e00d800b083e1c7a527c049009e041454b4a4d8ad20e7a525c10515751d861768ab6887b150c21e4703836a01ca137c26f18ba1c0a2a7c761020a153a524c42f0e8d1d863b080490a9e0bd407e8a488ec3153c02780fd15bd1d462bc85948a9f1c7407d854e8e9f0eac3a3454f809e153c17a830315c9153e02780490a9e293238ec04f0e3a0bd41818b6c8e870bd4178804f00921a4456340ed8b1a03b2390c30316ad1c7e21082be8e3b013c0248a9705e22a6a38bc5190b6d1c0e04481f48deb103466f46e58036002c161851b057d1b7e027804d1a322d1a36ac30316591b261818305171d1afe0c886de8a9f0bc452744a795222a1a251c4ed09d6115c2414363894e158c2514081884a322a029c2eb009e0134024801b00160dbc2cc854f152e2cec1818b6716da020456f8395058611a46808b21005e014c0b086be8103153c027859900922a5c1818b6d16ce2dbc0258af3009a2cec1b1836506de0db417580c50126030c01680b50d92175c2ec85df0bee17942fa85cd18722d6c36a8ad9010233e40908117160a0324095838701d60e8c1ff40818096013c579804d167602240058b51185207240f281ab010201f41988b6b00ca192c095812116091b56024804f152e00b4061809300960064038868b022e06ac0d48cf9169a06bc5a846c98092013c54b804d16761b060298b208a9f153c34a81050606025404984410e65153e34a82fd060616641b2836f05d6013c00d800b01f61b242a782c30d811b2604a83e117861cca361c2fd0606013c360c105170d153e1818469074604142a746bf8bb218240bb46bb8d76192a2a7c04f009a012c0058aff168e2b94596802d016a05840c680530bae17642fb85e50c1203ac61c817502562df40d58b0d04d2153c5d88add022e01c234ac5990092013c6878abc8cbb006c00585170a2a0b0232cc25d1551171e21386948b330bd42cc80491a1e041454e459985e2343c39944778092017c03286c1147a0cc454c42918bf60f84361417983aa0724550853f1519031636c80c5052216640bc847707ea0bac044804f009a012400d800b0b8e2a5c59d8b670586137c37281f51851171e1758089009a012400d800b05ea0bb453f8a950586137c37281f51a1111de1758599009e012400d800b07ea0fb439f85c709b2137c23b45c78dbe1c44044804f00921d440fa81e3151a0bd45a844778e9e0b0c1658b67152d0eb638186fe859b013c0248a9705e62a7a148c17915961b6404a809307da11020bcc72507fa1b62062c22f0db20fd42de86d9018a16742c18d13159605e4685804d15de2d020bcc3fd0e3d053e2848476818b031407e86d8818b1b641fe80c50db20f0c00d800b029e292c16184d509be0fb4148836d02f21cd2148c04f0e7e1d3c1658ade82f31d443b0874308260de41d68659194d053e06286d907861c6c38b83ed0826197438c40c595c600b40a786d907fa029425583c3009e006c0058b79059a136426a82c316ce1afc38d871700aa1b2436a87210e3a104c2ec80c50a02112468f86750dea32540bc829100110b3636c8ae3005a2de402583ed07fa02940278b9116de) (ReplayFast.packedGroup 6 0x25da51ec57b0aee23c2507c571036527e607189f883e302b40f849f9884e0e7c4f7c56d0415274e1cf89b38ad2120a144c069051125f62bc857b11bd25be21380d707e60e822e6c51b0b99101e08484068fd30ff45d947e38cf618d413343df86fe0f7a03ec04300f917ee284801686fb0df420143df87be17ea3edc58b08c615ba3ecc043015a01f23bcc40b0ef11ee63db840b0f711f462b88c728f9f2f542ca474f8b1215ba3a1c3f307351cfe39f8415082e1f4a39fc9b3083a1fa239ec73d137210743f5473d882a105c3eb473b83b62eb2399c9d5081e26a20bcc51902f11cc6398840b08221f6a398c9d3082e1f62393c5090cf51a1639d86848e47106c391472588ba120a391c40d08261f8a390c40d083226c238fc29919291c76206841314051c462dc84e50b451c0e0ec85210a9512e627283fd0b45123e16584b9079e16543508683091d1bfe22a857718091b961f68c428dbf15d466246d589b6151a35dc5770d751b361e483d313dd0cb6037832c8ca301bc359865106591b26241847f09c20afa361c6c30d921f3c20a87da8d93105c20e89a08d871064209841b0fa11b060ec81be8d7f115c269847e8d7b0d6c2a646bb895e164a357c507002d1a9e50783c513f1127e2c4849e8d2b2ef4238469389a212e442b46918b1212a2068c06d17320e641cd827f01a200a2345c09704b9197621282b718f9196612584c08c9b0004392460d80021c8a304cc190b290ee62c483b88bf716141dc45f397522c2a019c0330d4d173e2b48563077117361558ae08b970f240d945998cf61a6c2cb41e5879a0f5c4b741d583aa07922a7cc950d3502160538084899f0a5c5e944cb8556120a156c2ad0681130663c8b9a88f70ae42414137826e02620bcc1e702f111de28085ae88eb1a6c2c8445187a20f4c1e2897c889f04dc0af444b814a193200bc4af002d00160528004835b06b458d40ed87c203b208dc241023500d601a8702821f04bc087443d814230ca1ffc5170aa10eb60508c608727104c65343898a2a31d21b7c09d0d150da62878c84866b16ec63f42cd81aa33c201ec03d19ed0a461ae83b115d109ce34e859284e30fac1dd426f896605cc2848ca884db1164287847e84d3175c02a42658fc209044894227883e0e6a0bfc4c102fd087e17a86d883ab075434841f3816207d20f2c1d508ea2b1a0eac2f50d91074e0bf8991099a209a0bfc4cf0996216a0a0c299052e2082054c0a918d102f60a080bc8237104408d41798b8215320bbc5b9046216720a1c51108ca0c8427a411982860972074c04500f90326283846e802f15dc22a8cf30b2500260048731079a1cba004c3d307921cfa000c0170002002417a804b00920bc452d40c5884a0e7a032c40d06f60e2a01cc69b081a0dec01c400180020026082800880a7173c2cb40398cb60e2a000c01705ea005c1788009002e153c17580490e860bb41a38ab302f2031438f80c900a600e405a804901d2172c2fc805f00ca00042fa8a4515820cc413840538092029c547843d04dd00e61758049002e0bb455980c50e3e153c0618095012604cc39980530071032602480170012153c05a8347019201345428093041e084432c40c5812601242a780c3001202d400b8743068e0bb455980c5155203243578009002e1d0c02482ed1566153c05a8347019205dc049808902be04640bc85cb02661a520bcc04d00922a140e481d5151e3074564417780920dbc1b480a1014e1c9c5228a8f05020cd413740c58092024c04480c902be04640268a850492074c1088131018a172c1b78369014e1c9c547828104dd046602f8061148a048453440c9809a0124542826d04d22a3c55481c9014e084409885cb044e1af2062c2eb009a012c2da86e50cba0e6c1d685650ada087a029c6e51916110a01cc017009216dc2268cad0e9e2b12004c54f0092014c004803914e100260f2832502fe012402982eb0a9e012c52980b50e3a005c1a382ed152a031409983ab02ee2a3408c85f90bea1794166804d14fe022406486e514e20584004827b15320cbc1988273147a028403985fb035605e40f940c98092012c52980b5009a29fc0498089070e032408b83f102be09ac1f082191526084437d41e58092014c175854f0096294c05a871d002e0d1c1768a95018a04cc1d58177151a04642fc85f5059a006c00582bf05820e1c1c9847b04e629c401c80c9022e0fc45d8417f823217e42fa80530092005c1768a950a9e012c52980b505d6017c0008477147a0c9413841778092012c529804d14fe006c00581c9014e17ec1488477064a0afa062c0530092005c062871c8233014c02480170e3a153c0258a53016a0064062ca9d08961662029c2f5002d00b60258106803304cc61b4017809e005c00c8b67002e013c00c802d060a2dc2016c04f0032005c0268b3b014a00b42eb86c0805b006400b854f0096013c57980b505d600b4052805308962dbc0998349018a1144227811916a209ac36685b68233013c0268b3b0322072435d4053802e0064027854f00962bcc052804d1676014c5b78133069205dc5a8811903921a4c35d85d682ef006400b854f0096013c57980b505d600b4052805316de04cc1a480c5009a2cec044826b0d9a05dc07580e90746083c0bf83930b6e15140fa417f8036002c1618b7307fd))) (q (q (ReplayFast.packedGroup 6 0x59e0b3818286af28344ef83d314350a161ab828505d12ed6618852c96d7143c5b54bb3895e124a30ec0dd0419028e051861d00ad2ea62178c969727174c3a843e58b760f92532c58514c92e4656e8029019608225c7c22519452e3606e83f30739085e1098217026203aa5c4c35906452dce2b6856707792b8e21283409573117c250462d848219ea110c22118c91016316840480a3014455c8ae296df0d3413d82ce82df06a40b784f496d7116427b4b0d882a19ea583c58d0e8d2bbe5b2848d16b52b160858c128e87109c06b8742958307e410947cf88260f4c3e74abd86f2332c2c84abb83f2092c10945498a3217040f385488ea70e8c0048737078a1d4a002c34700090f962c283e493e7143455e49cf80f62b02398c7230e61214e28f847a813f146c6444035813e00d2393c51d15c10cee2c389f286730cec2da83388d2f0bf434b471b8ae61c9a35fcadd180d1af62b98b068c57103c2e443e587ca166a269c1e3175912d620c89ce87e3011c15f422787e2089a23ccc790b25112625a8aba867f105c22442c589ee2e9c25441ed80ce01b419f411197262e3417b8ac48073044401c81ed0a2a071421486bc83db044428a8039038a1af4088803903da14540e181a1038a1afc5c384270846214c255853f08f20da418c82c7058a134c67d8a41041a0d640fd80f70e362dac3158aee95c3117423f49d396de258238dc10501ee0eea38ccb37031a2a4a306c45d15c107b628a8b66838f07ec0e3403980720f0c0f68515161a038c6458acb13a61834000871b079a1c62586c15112f600e601c8515159500e632689d300712c162d285a71229274e28a81ed01c60a244e98aff85762bfa1cfc2a707020e7a55ec52709ed00e601c860d14321dc40f68111157a14541a082a505722c32429c853171d2b8628a8b7289a714542418047058900e6582803909a6149c2a5403988b2145423f8b8703da14542db8459095614f42cb84f70d36068422c8483051e00e41668ae08d9301b45c442c58a2a0b143644b8f88fe12142b58a41057d2de61b18aa117752c160f686bd88b2145458241ed8852109c2d98b8703da116428a8b790d7a120a21ec23d10f107b622c8515090611fc29f836904fe0c8c04681ec806f00dc21e4b8984fe00a235ec27f0d7a0c8a5c3c22d12852de628a8459168e2dce00880270d91049e0f381c4822304445b9812719212dce28a8c8080eb116403a4973848625ca083c0d5020d2dbe48f824b11e92dae1e183bb03c916662b8859896cf11642414b5788b6120a5aac42906420cda577caef00710446088856b1495044628a811109052d46285883c90a7116c23f483b905a214c1b2883a969b08fc12188fe8407162c101856e962f09f456e411180ce01143268111162e06ac0558cc2963307f45254a69900e203c125881e8e3b14545a3466d8cda29c458c8b108ddf29a438e412585e60c1454b411182221454092804500ce1bbc5964b47835213ea596c47f0ad6116c22e820b1637033c0144111824a01140338111193e0cc4661808915fd2c5e1528b0d94962b760fe81ff005106ce2b88a3d0365080e1008202822311e4092851506d213ec29e8bab0352009c02281108cdb19b456e407580ea13da101c20300512c1662e847e95ff0a9c06b8adf81a6082c0fe8028824b0114092851508b20da427b8c9f04fe069c67e80d3178119b60cb818b14fd18ae31588ed122e2864260c24b047a1302315caff0c5619b456f8b9512fe0d944d64aff8d3a165c55e4af781c60832088c1110b6d2b96270847e94931d54524874a95c72d540c88b42824b144c22c812508fd2b2e2118c86828f04a40a38114824b2b2c289853d0a7e16dc09281c492f72b94571897a95df24ac49c82931289250e06a820c88a31144494894307a2254a228c45107aa0f4c4914ae5933a27ac1e88a1895c70f541e9898a95c318a432d8adf00ca23745cb891095bf239c5cb8914807325844ad892b128a253401c8bf495971164289847f15961354296808d03ea0714091823104192b765998b1915191bde03d86f695b323744888b9712892b2e56585130d1a0712565c51302a2171409285b69593108c64c4ab995722ccc0ca8a8c958310a45e7407588b2144c23f8513037e14fc03a4abd938e0d944ce40c181820efa55dc5030fa101d60e181bf00ea07d255cc193033a29fa399c50319c50b1613f848280371c84399400b8016006c024804f058a0c52550c58909411bbe00086ee953309f41724a95898a131c25f882a9523162c2504a8f82e6219a52dca5b03750fde2c185bb07ee2fda543c3d313c52a164ac8243115d29ce1e689ca92cf0f244fb4815898e2052427c3dd1915184625784c7109d17be14c829712cd067e3438611033d10d62f7867108691c7638e89dc94d3104c20589d48cc716141f4866294cb0fa42d04a5b8c321a1a31cc63904c112460bd84908c73174431c4a4f83c621ea525c0d5041529160ee85369483037c105423387fa08cc5da49f5845616824edc2b30901273e1498bd293931454649449f85ba127a2e5c5790b95262628a86be8d130dec344497b93ba0f5c4bc445188a224f24b9c1db04c111461eb892083cb25cc22881e5139d25ce4b9897b131125ce4e489db079e25ca4bdc3c907aa25ea4c4c989078e27d24e7c9cf0796) (ReplayFast.packedGroup 6 0x14ee2a0853b0b6d126e24d81888eb70aac24247598eb21e1411e87828eb3090c11f87a28e9f091c12088768527013c58b414182820a4c41b42e1850e0b82149ccc102820a4c413414182823302316c5a70c591d26270826c8e2b092c49547018b92156423746f798f6182a303c2410c0e046a03fc0ab0087010c03f42e5850e0b92323c5b50c8e1bb664e820a8dd316fc65046e789f6070c1ad8cfc8dc7009c0d4447194b611c2370c5a70482283a36cc5170b7e2e82279c50d183a27cc1e084f28daf170428c81e70aa116862718c370b411b562c084c707922af2369cadd0415031615b80c48d1f15645d2445788ae135c4ed43418a22149c00f85b3068118e61118c648a6f18e429b467188361f121acc06d06b232d2141c50d06d20a0c27a465187c2322a323c2a705760e5c56f40cf83fe033c1054643848e142c328461f85523032305c51d0905180e26d85488bdb0f242efc379053210641c545a384861c6a072c0e5041513f628f86f6895b0c7c245c51118d905d613e82e080af0bd402b4161831a0584017805702ea182c2ef40b186b602c2221c513038910de318837085db0bb46294139816604e21fbc533010902c602480b10131015e052805687df1424283889887bf256c48d824b11e10e4e4778959049624621a6c3b3075e15ba194c88710de092c43c42f7973623ba177c45517650ba645a88a907a62272169c09d1829066e2c181998a4e2ae20cac007059d063e0c78b271686063454f418f833206540c78a7083332c440cd8a7e832f06240b389f28223065c0cc811105a6065c0cc811114dd0b8e46e89110496251216ac91311ca092c4a44199832e06640cd818f14f90b4e0c98a6c85a324ac122823d0f490ad62d389068513161c347427785e60bd43b0425f865e2f4a12dc37f0e9d08d62b88bac812303541444015812233b400a409199da0242119c06d00d63122112c37907920e320c2c51b030907b65cd8bdd172d005603589f3002907462df8ca4830b109415a81ec802b2b5c00a4091802a024437084cd0eb50246669801480430f8406e8080803f145c36a40158ee200540488021003a003400f84ab030a0b8c174819d846229920c2c015012200842558583033a0b841f68184833b0ff42c184ab030b08c42d04163872615d464d41318a263152096c51f175502862808ced0eb9023e2828cae80bb12ac17b86d8802b0174050801500a307ec1128206802b08c400a808f0122021c5fa812d0956014427e859c80a312ac04385b903ea0144376412d895608a46274111832a06740cd8b0e81430284374410f882e09042d387e2814301ac67680a10eb90176676805d021e1dc4043800d095604442dc805b07fa08c42d141118122023c00a808717ea04b42558d11022104b62c18110821f0174255810f0b0e021c006805b07fa27d2088c6e70ecd043e3ae806b0dd2028625984c30eca27cc3b4405d8142017408787590eca04443b184c30dc504462c384ab171d043e05084ab0ebe12cc25686e90b0e2e3c3b640a180ba0614050801f030e023c035806914f6297c12f8c3b15010286245876680bb0174047825f0442096a02ec487030a01b4033805d00d601a43b88ccf04660444096810f1472294452e8a5903a20d4413d80a117fd04462558091011e10fc1f28442821f333c119848700ce01ac034810f148e29ac545823503a204443218c0302c629da088c06d158609ec1a68021001a12ac16a82d107520bac1778111156a0fd4161410f890e01b4010800d00d601a41a883ab021e299c544823503a204c416a82d304ee0bac55882c307be1d22098c06d00d62a240338a430c86300c0b18a74821f121c03380690c3e190c3018131065228ec11a80bb021d04c630f86470ce20eac1a8813100d601a421b8a608653121c30f864506a204c402e81d1014217b2119c48700da01a45538a63065229541198aaa865301b45538067147e160c010800d09561b4c1fb83ef05860bcc551833906521c52369c091011e10fa119c12b01760eac5e3861e830b06143b884ab0b0608c42ce85b118a906162558767188630e43738701096612c4047801d003e061436b8a830cc608ac07786d314ae0844552823304b91c0661c801f0dc20614541817b044a1c02373cc47096612b43734c478eb612dc3704c438eba12cc3744c3980d601b404884ab09fa16742d885b918ae13e261bc567040d300628d847c857b146415e4a4d884a0ad4526809e92971f9c20b8a028f731ee420b841112952fb60e180ad00fd1d1666e843a8d2f029434b44798af611e2004c0090e891a46550869105ba13b2248c57f09211b0611e824b172e09840d086c0966b092c58ec5a7047a2eb20b4c18302d2081a1d8c3b117752c4e64a84749583004460040838086020a53cc1fd040d18fe28e8cea8b1b147423f44a786c232da18ec17b1581065e0cb84a714f1065e0cb8191031a2c720cbcb13032e2cd214dc37f0b1a2fb213cc279063a18fc14d4c33808e0e62614c57b19c127ce22f89f2890b146c2424c1d8a4e31b260cc09d00ad304e2bf817b1575303621283a0980f0a540644c058aea106c33d4bf78992287a5facccd01312f7e01082c097a70d6467d428385060b025e7ccbf03512f0e0158054977b003c5de4bc183f208e25dec0250581277e22b84d508fd)) (q (ReplayFast.packedGroup 6 0xb407d80930112057c10d8085016e000438287130d96091439a802d0db6078c13386370d3a30a41188736810b02dc11280851761089605b8093011203740af821b93de089a10cc3f304232f842b68c76816f000406a820b0ada1d0c39c400b80f6147c0e24001816e1c14000876f005a013c02580490af604140a8875508260f4c3e78595085a1a6c138865b062a0a3c36e874680031c1400580010d9e0124027821107861c4c2bd824504ce18dc34e82190b25084638982450af61822000c0010dd61c4c0f1876a801702dc3b74001816e1dbc382822500160002042c6d90421000600080930112021426d872902be0a0437440018af614bc38986cf048a0002042c04f00920c5a005c2250e0a1b3c264852f0afe086c00580018e2600041e183f917361d5434d86a50f9e181431d826304ce31c4129825106920212005c38701260224124800a899302dc112872b01260224124c6d902bd08961c38325176208461fc800a820f141c523400b809e012418b84e10015035e1e48b93018f106c42d40b7846200b205ac23d14d500b605a8713020e02dc06b802d17621d5439787610d4a18ec16686f9018e1c1a016c0b70c9a024c04483eb005a03540af40d78c9a024c04483f3005a035c0af40b7816a1ce432683f9016d041e05a864d020e1cdc090c3f3016f037401640b5820e1dbc05a87550e260e1c326804d00960fe401680c301aa048411283c90ea202dc57a8b3f0d36084432d870d0d89089632683f9005a0354025804f044a0924138874684931c4c216870a844b035410dc713048a08f4363421989560c5a090c04b0c9a02d43aa83f9005a030c389804d0432086c1248b07016f0f243a8869b0d4a196c31d8bef044902d605a8445059a2ec205ac3d30e26193405a80b709921bec2ca86a50c761c24063c23d0496098a05bc3d30826013c02583eb04e200b421680c30ced02d61bc841307a61d4434d865b071a1b7401d83a3088a024c044804b10d2217c34b85d90bea057c08b83ad018e02d405b8acd02422b9a434c4c90f9d217e027804b0092294c1d58a968e1b106c11241079a3e041a189c85f1641041e326810709ca02240fa871301260134025825d0ed61c1437581e30e19041e32680930112012c02483fd020e0c4a42fc48d165109e613c8b0a90b70f2436e47938c922bea264c5790af61bea25ec23f04821e4a258c4b1097a286c2648994897b12f42598990896320b442d84b110bd12962b585670ada05ac252402d809200b213bcbcf09f5087e10f8277157d218e06e8c908f2f21a41238796860f1154264830690b3161c51f45d5884e0e8218ec24b063a175453841e5864e0dba09bc03f00b501a6034813683a707945ba417f82fe2a540e9898f09a221620bfc17f13322fdc431417f82fe074c261882c9167076c4af481d83b6078c45947ff8ae615d44f046578af22972324c64907560e9c5be464996fe0ea45c1428b874a2bca0e3c28b038d077e43187ff03be2072239c34b0a660dd2229c13d08a50c1e32b86490d0611cc183818d0925073e2d3891e82cb273450a89ff078a279a031c165039e018a551c309058d2a2e2898467034e13da544c4e314c92a0e2b88c0a94cf0e9c2b148ad94ce1eb2300c60102ae32e21fbc42f12fd0d361238872867b0d2c1fb40e988be0d32056c5bf0842154419e80ad01d111c6121850903b605cc23844a1874a0e9c57c43378ace15ac25040e9867a03a419b4897912e26f428588ac912f14242838896950314fc5b54a7d86b633ea0b8c1a702e10b8617084a88c3f0fcc30f4a7b8ae61404316465184962fa4609462394d6188c60946078b4e181a313c24b0c4e29aa00fc527003d0a6e1bf865107c20a6c066827d073129de1e986f48b93131428385c894eb00345ef4a718aee12ec2c9474b89ae33aa191c35b06451c2e38587050e721b3c3a5824b069d29be3ef83d50f9910d62818501137d10160d089f2869f106c085837b080a2f02030c06108020d3c21a4a6794ce1f02536c4170d5129ae1258bc094cf092c3d04a63969e14cc5b24a618c522f0252fc567077d29762bd88e48b03109462c40db8b0223d2066c0cd01b600a238fc5070e3d0bbe2bb82ee94b7105c6374a59832232f23f4c3f30fd10bb61a382ec83e3145457241bd837a07c2058c06d0161066e26c819a94af02745e14a558056306214dc3e10535049e28c812680ff048c03f4a518a1a3072224c5770891172e2ba85ca8fb714345a3448f8af2123a068c42701a1080610087da8d271314349456382563092172c5630ad60b92117c5bd045d291e20a829907a62c4a340c0dd0ca117262b885c90fa21a042aa8cee94870fcc646454f8a9e165a51fc3f517e128ee2648581059611540bd849294731aac5fe8bc093b715fc18e41eb8b8207ac28a84e10aa123c62bb84af0a121f4241bcbd50ea11fbe3e885910ab233ca3f4c0db05620e7238fc4190e3d1f8e22a84908f8b07e460f44d3848a134a3d2c4bd02f62d223d1c4dd0fd1185e504810b0fdd06ee123806f083a185c0dd47858ae615d44ba478388b200e415589c88ec716e43b1422f845e1db610385670b3d1da60858bc08ecf143c5b345618b4e07e42b0476584561d8e1f68cc88ec30f343a845df878a177a3afc99d13160f344bf475d83f615ba2a0c5c11941) (q (ReplayFast.packedGroup 6 0x33a4362434d8f4e09041a647a78f4e08fc3c5478184821e023e4c7c910fa08fc47c47c9848608f4439462b987a18aa3e3c23d121d1f1611e891885c3159417047c38b1215ac3e186488f771eec4bf83c912f11f0e16f84a88f770f3c1ea89d08f3b1eb420889148f37252c20584110fd508ee5ee823a8f331e6420d840d0f391e6646b84110f3503160fe80cd018a192239ac6571505064e0c98b52848f1cd43ba82470fe506e614781b88f231e443d4824710e91e4611f82410f1d1e163c287a9048a23ea3c2c23d04821eea39bc4270e6d03ee10380fb04151df600a84ab0e73129416c8648818303042b745d38e7210742e9470d8efa1c3446c477d87a60f3446a47778532035a3aac5790af623820b5c56d0ace05ac19b470d8792237a383c70d07a6259a366c7550e0d0ade36682b68ee715ac0fe81ff0bea272239bc0e3109d1c1e38387dc897712ec25784c710351c264f183d31421184639b877704861dca212c4250f22090c3de4425848a091c44143578e12163c1ab84248c03091c43c44258c2210922eac6010156175466186008edf0ac414f86488ed723b41e988dc8ebf024c105443d969a10f444347598eb21f7c20c87d68eb3106c20e89a88eab106c20c87d28ea703643244747848e1df230bc41f0d010bce30b891c80bb017417982fb155d1ce63f2840f0fa5174e20889ae8ab715ec2ca85d3020e156c1c54737848e09143fa4735848208fc3b943ff8b7e0ffa246c5c104ea052c246472f8a3a0712385c45b0e151cae5a888008e5324b4285887c8e3f0f4c1e489aa8e2b14a467d47138b4e2442386c9dd079a2742385c45d01991c16046809702bd15462838b0c8a6f005425585190a6e15421abc3d30e0a0d5a384c4af098e18441e988428977255c25d88188df31d6437c8241048e21c2383c41d13451c1625d8840884b109442646db8d26217425d8a1c8d2712bc27cc4c710c1109625d8a0c84371a4c10d86930db6209a0b7c16f09f10e8623a8202856f29cc4eb40ad8a2e02b2151c425056e0e6c1cc82a301990ade212838108ea033415b83a08df309143ac45478b7e145c2a346e998660e6a0aec15d0131110620584408847108c32cc4c7097e219218fc5a7063d06ee28581ba88d7030c67844239442133442e4413848a3012203c28f13f107064ce808991920704044890710c61f344c9857b0ae225e420d815b12f61654370869b0cb6261c124c37b04910b1623585608383022446482d1120e24ac3e686270216261a044c1c110c602240e082c5119215ec15a8907132625e44bd898b0826165434d831f111a170441784c7019204b44b6431f847e1c6a162c155038323240e08907125605442608be30ebd07064648089120e24ac11e81c112f619620e0c4230dd102264ce817f0112218c37b88c9038211e449542718b8a2eaa128c16716f107060448907047a218c4954089933a05fc12880890382056c4bd41c1919215ec3c281c113250946128890704821f32128cb870111070615a899b12f2261c2c88501081a30220dcc429058902260bf831f0dee0b44382827105a21bdc3c282b503721a6c04486290cf6070428082511206260c3b487c884e309c437c87c284a3231445b8799080e29ea0e0c6f70f0a25d44c789251202230c4c0825103f20702382c785056a25dc4c88999118e24144c287cb04e214043e2431f863e1bee0a8897a863f1bdc12c817f09da2e140828b628373164c2bd88c881131a7434d8785056a06e433d831f12e202244b146f9883610444b846f78dd622ec375871511ed1bae483824b11910c5e18b8c6c893b15cc3584287850e12720cfc19f04dd1b7e20b8a8288830f3422046db89762632369c509141d1b3e2da81c48d97037467846c981ba2fca203c799082223020dcc1b9080e25a2300c42707360e0c0a342e18ad215b4170447180de11c2000c0010c010a6e000829a819b000406646c780021b4a362c0010ded0d6600083588c8f000432346bf80023142101c00104051a1600086be8cef00045c844a78002129a338c0011659193600086c88c93000456e462b80022bfa304c00115bd034600080d08beb000466d457f800232da29bc001186913260008aea82a700040a9448d80022f5a04cc001013100a6000802888eb00045cc4441885e20da203c5070a0225aa18fc40d0832259218bcbbb0951041e36f8557141d032620c8299020e15542ab868501910c5638f8474858b01ec4e781290632101a140c45f058909c6206867084a30ad44c089251116230c206824b011d09262b0846b00c908962bd8a82838308f434d86a50c5218ec11c823704c2042c0d081d903821f1a10dc4c7095e20a20dcc5030a0e263a0c0ccd90ecd04860008c44816f078c29b4095834206e2049c00101be2c6a034c00100f6002c0f48429025201a418f84fc809f16fc2a3400983022a42000c0090c9a00041fe822e809b147456d400980121baa025cb6d167e12345bb40498ada297a004c64d04360484000822d001202dc0258095012601342208a49168206345924009809602dc004809501260124082844114922a72004c0b7009600240248001045a2a6a004c7530011012e027804b04e202dc687421b845a000205bc15b000100b628985b6800300b411180010c9902262d2862a810b192457e4001816e) (ReplayFast.packedGroup 6 0x1e261228a6c8f0f117c18b44b5896a25cc3d744b58f161e243c684b50f0d1dd640e895d103a1dd23d8c0cb01b200a2265c4cb09d51ebe3d787b30f6a12d43d844858b9a11ec1528484902320444d3850b113520462828503111d1e5e3cb88188c4f08f431347979022205c0648812842b15ec0fc82148f031e5c11f87808eeb07744424739847a09143ba463f89ae18fa22bc45709ae1ce23fec1730569000611680008fef29e40c346a78d4e27823f7c1a103d91f6612584d28edf1dbc5c647d38d36042c53047bf99da0aec3b347ab8a1e061c1a78ae08f3b1e743fe850b10711e9616587a48963042c258479d8a0a140c3fb405780ae1efc12088fc8c93082c21481ff04d601e40a346078822181a23dc51b0ad611ec324474f938e10743f846e3834e1202153c5a714d9015e122823d0f5500be0178056819b0a9c06643ef87de1b8a3a2c5550569100e424841b109d0df6201837d06f6272a24fc52708be127a37ec3df0652123447846e3937e142c45742a98a2e0aa457146c391fe07e445f4695915a0b8c16a80d713a5188e1638bcb09e912364568411129a1e7412588e688cb123423245438a161f4a0b7c2c702de009c2a142bb8576188a251c5530fdd0ae615c84a28bbf0a742888b54891b08fc12188fc88cb21dc11e8884851b15b414642df85be123450f414b88ca1b8c0a545b7922e255412588ec8a8711943ed44ed8b4a239a25ecaad05ea2e02246c5010a0e270a240cbed037d112611288ee87eb274c1ea82e28737286450089c70bbe27aa19cc4bf01910cbe1fa839b0b66167a16fc5030a0226f2161caa905ea2df2135c6490dc609aa15ac5730d2905be67f82c702dd09d619785b684d715ac0a58648837b27a41e98a16831f3044502414b8642316a092c5a71231013602685050a061404449404d809a22ac28589ba809b141c2848894807f1454241400d9116003201ec03d041a071401f8bae801b2e1c0ad814b0cde08840064013897a1d3c3d5400d801a17041168275045a083400681e70fb2013409282c70876004c116820710520ce2026c00d045a052c2c481e7040e15b45e789f2801b0494009822d001a063c10684eb009a08b4103856b105230040e080fd0585063e009800d009a08b40c7820c809b01ac033843b19ce0132006c22d041a004c4318125001a063c0de400d801a019c036843b067233a435641bd858e08b4103856b10520ce40de8c5a831f04940a582df045a1d4c1034125845a052c10682070ada159c135404d8876147c67240138442052c33784490026218c275822d040e063c627856b091a013424082b510e60a4c0924449845a08340a5822d040e112443180d909da0b7c1f886491a0a10ea276c14b045a1624103856d04d51126009822d09da12340c7c207031e07f40c142b58d860ad4411882d104a0f4c224448d8e8a0702135c0fd00bb03c41df4013829619bc110822d02960174009835d041a03c407e8b73040d0176410822d03ce10ec246826b1041004e41088630b8210ac37e8c810382004c2a1805c905321cc14948218442170411682758bfa09d2180c20b0ad6163217dc27d17910b0e161830105f511264168829104220ac123844884b7117c12d42c385f60be41818ab6804b009416147458e8a0d941b688388e8b21441b3883482972e1c0a542fb916e0bec17e8ac68297218c0a542518a4e294412889f28cef149c140449b90ea23021a7c16709362daa0e9c8bb14fd055e1a78986829708b40e985c11942088435c8c9103fa03643a2867702ae056c0a586bf028610aa0e9c22d192221c4461826d02fe074a461c8711922036435c81fd03fe13b42758ced0ece19341b4852b02ae052c04c48c196da0bd454d48bb85ea2cea45bcb8b060a2aca448c1370419222e116888a83a7056c07e81d2911703e410643f78aea181a10fc98707ee262a02ec05d043d21ce023820c824b0494439487586060bc454b4873953e0bd45b8428d8ad60a32438c22f045a03f410648498fbe10444ea477b8ef61044424486992620a6449e485f879e1b82347c5930d361a7433f868e90b716a454142498cb60922429c5a704490e3e33f865b08de15741c7484f881a1f9a37ac0d5106d06e637a8065018606e2421c245047a1eb2420c06b00ce070a41bc51f041620dc2b58c208d8b030c06c80cb0d8a0e4241bcce904161b1c2b58852873f1bd41cf8064904f1f0412088fe8f6f107420787b68fff1b0448747f3925a0d9449040d381ba034a3f2c9e3079227ea3eec6c112211f3e12586328f9b26841e6899e80ab029402a47a7807a01040e2475b99d2341410382a105661922376ccd50c151b1614786c4873f0a3c06186ec81a71e9c67480d304160e7c15d8648855f03741f982af14860e742da89b289470a9432444858a36128c242470b99d2033c105856b03fa17d4305467189c21d6a315c649040d188e15386488aef138401c419183222d3a0c2c36d112103965208670813f027c0c2870b1499034e06986c50c1615ac07240c58ada0312044c58f011112c611e862281930f4c064421b843612c2239c0a708e50c762bb831c81b715e406d45a98aa616a2231c62b13f1002623180088e0315c43ff46e78dce13da347c5730e01190e20e8642867b073419e45a98b521a3a03ac51300e91e9e67486468d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x2794422831d11b90586006812703d619c402140cd80a6081c10580630ece165c34d86290cb6027c06682a5044609b422c820b19d20d3c0b887b0819b011c28e8759090218e436281a115b1027e3b380470a3a33a404f86e3019900f60298ce9007a182c2b5845b08ba055e3d8820a807b014c01e80d7801a08b43ad40cb8eb224444d487df108a27a42d382410e6500f6029863904da116406b84d7069e034c28e8ce90356163c234825902ae058c065804703f20814149803d15262cdc58f887502c1058e0ab80530b1a035c26b858f0a3a33a41a780cb090a081401e825900a6034c28e80630b2e1a6c0c3865b0eb21b5436282e28197032c023858d19d205c43d8864d043a125c1b4415780a6034c2c680d709ae33c40b18837041633a40d8815683f30fd437b41578eb21eec53783c30ada15c414983b9160a10b40fc83d50dee23241688157120d07e64d48945108a27a4171850309a5058e031805319e220dc069851d02c606c6022868d0e5d061e352863b0d3618a4403880f0d82207a0b1c5970d36196c314828f0902068456c806502971a9431d869b0c52239c48a86c11299035e029858d0a3a33a42c784cb09d60acc15086c70902069c3d840538b1e014c06a8ced04162c6405c856d0ace07fc3b3826d0a1e19242fa80d704ee13ac2ca852b19f5035e0f88038817315ac22d845d0ebd014e31c8052812b2514607889c811f21141e4884680a733b42c780130a36014c00682ab045a340a02ec3d500c9014e031858f19da004c04f8767051e0aac02988dd11920f542cb869b0cb60194473405380c6163c6768013013e1d9c1558053051e01740a5847b08b215ec2c9869b0d421a64352865b0d06188431d808f012a02e41ea888d12561bac4b94095915a025205cc09f011e0e8c20d838b07220ddc2ae855f017215bc2c484cb0a5e035c109817b12b625cc45840d787be1bdc0bd84910926085c0eb82c90a4a17fa047c2e3011d014e37c881f10021dfc403880f108a20bc20d857b0b4e092c1ea87d100a606c40f6405d8cae164c34d86a50cb618ec2c786950f7601740478729012b1e544b987c0811f22744b9894480bb211c3bf80d71089004e009805d011e02540b1806f07de02540c081f9030d01be03786010f5907e64318758830f061c2d38a830aaa15ec15a817310dd061e45c88790af605cc42d418187de1e442e980d99232214c4774095801a091c1f7885d0efe20f4403880f083a15ec2d38a8309561b6c25f849f10c9023e0478163012a10243408758812b1be404a85a701b1058e25586db09a2131c2668089093e288206cc3ef150615542bd88d3117e1e84477847110dd02561f786f9123223fc45c87ad121e21e426384710af61564541408f87de1be42b88801103e21743bf883d100e203c20e857b0496169c541808f09561b6c2628865093e0222031c4ab04d9017600983a301b2018c00686b919220fac2b6856703fa1ec416b805c80df08fc120879480c71d642b886f903021d9c136828f09560d3c0b185a7030e018c46988bf0f4221bc03781db0c86142c18c85af1896186404a40638b4e15ec0fc859315061a6c34c86a50c52188431d8265042a08dc11c82130ac617e4601806312e6089a132c3290496089e2858938830f201c395822482c712ac37c880f11fe22e43d6890f10f2076c285806f044a28ac5168a2f031a010451440d9802603743238680818f143433b408383522a02009c0c7039e004c07d81ff03fa15ac2b687f1138e22d43a7806f02c6288c3d98573030e27ac14c82271922056c04180d907362b4432686610fb63344513422784b2274c5678cd91655061e5118573138e22d428587f1039e004c43180dd13a625841138a6d1431058e06389c7116a142c3a78a01002603ec0fe856b035a27ac2ba8187039e32440ad80c302c628620c3c7f1138e22d4037850b10ce1d3c47a81cf04b2274c4b084d3144e14544c48483030e289466c817b15a906b63df80fa818f0c5c64880d9001a031c07d81ad0efa1b6a0d6c3171922030c0d680c70eb20d342d3826507de1cd218bc0c7035a0fbc32b83170eb21c6426387e512321b843f64719908a21743bf883d0eee211a25ac4ab04a205fa196c50d0a4e136c02743178eb2096437c86570f1a1ebc54141ad818e03ec2b6886301ba1be411381ad0382195c1f7873d062e13442c98a830d3615642d3867f1232301c48743178efe211c42f880e835b15b43b740c781f607fc0fe80c7001a17d43b340c781f61efc32b81ff03fa15ac2b3856d0df209640c0876704da143c14785f509560d3c13b83190e32262418b81ef09e2164c34a869b0d4a196c31d87590f760cb43ce8811096a1dd406381ad113d1c6618c828f0df2195c3ac87bb0b221a6c34c86a50cb6188431d832d0f761a5439584b50e321ca606389131292130447247198e5227944888c1311b91b5638c8b1e83672a0c1ab81b2869b203c48c891111721b544894265869a1e043c882470daa0992409c52713e629440b383c106c51ed63bf841110951ece5118a8f11691ebe2d38a31101e24640b988788f1b0e4c16a82e30d2a172c14c864f8b4e243a2cac1a916d50cb62ca869b0c9e2a0c2d387ad10f20cb4487477596962c540c58b308dcf069c37341df8eea077a265c51b099611fa3c5c3e1191d) (ReplayFast.packedGroup 6 0x92c40782670e0604ba058c5b710aa276c48b40338f361a9431d86a30cf21a6c30288ed11ce201c3d088b907ae046c085833f19ea099c08e8431086609340f08032815b256c40f88bf129a28ec02e89490042058a04ac58f0026007c04a80ad0a4e27cc196812709b6059c2a58337182e081c12c820b06820aa4080828f0e0e1a545c240ad803e1be40568a3d0b261a9431d86a10d061a6c33f852f003e1e6c0a580b102de22c440086f102f604bc177847904ce0d4c12981d703c22f42058c95b103e09bc44340ad8db2004a04ac01f002602544f980ad01621be40d081b10f36164c34d862902962e5c43c816f8a12168c0df86bc829713b438d886e8163007c37c801f0f72253444381b10b4a0602056c5270a2216fc5ec854c812b28f42c9869b0cfe196c3508683015a052c352863b02de02540f388b0812b1e6c32d801f002605e444688a11002017451d80b1012905e633f85a304de02e20b7ca3d0b261a6c33f865b0d421a0c0bc814b947a007c009814b02de07e40ec416f910221ec44187f500ba28ec43e80b18042227a056c4690b1e13a4009801f0a22151c1ff80ad0df2022412c816f160a2fe405881d5097a0f0c37e41f98c2209bc21241e7981e21820ecc509103e05cc13785a9124e1ef4379894e82f321bc51e85930d4a18ec6078806829722f4435826f1005050616a89130ed21f82037c455091d007e234806f084601bc0098b09001a131c25784ab08d2170436b801f0b021cc405c8a3d06ae05040a586d280df004c006806f0aae15ec32b86250f3223740ad876b0b2e1a6c32d81790719032e35c8753192101be431815b00de16ac2d685930d36196c2b980cb03ce18b448a81d91221079e32d87df0fce076653b817981863242037c5930d36056c0378179160a07620bcc5730a0227a40de88f31412092448e406f80de000666e81e702f200042a0406f82b601bc0d8c5550aa615ec43788ed0f421e044038509082e1ff2037c86300de06c20ecca830e461f7c36f89dc8363056c39881b0837f05cc05c41b18b261a6c2c78573160a2a0c38d889d05d221bc43c8249114106062848a82829b1dec20b8778800314a4000414b8e8e05020a3c843104d044650980c913c90366293860280bb0a5c02e401380a606c44df86390362014c06c801300fe04442b889590fda07f450840d980fe014c0d88784802718e40d880530ba6014c0d8812500a606c4088801313f603642e584230a1a07444f141118c72140c00981f9022206c4029891911de27ec50883cd098104460d884ff00a6246442e88ef14420c740e88a1d0fca1fbc4f9401383f2051c31c81b100a6052c00981110c2e1cfa0a5c05303621b34009811180fe014c0d885130f0a0e4c092823503b2110c0df80a902ce1124255811110b9004e2c7814b002a004a0a5c053036206020a3c14d0d9605342c78053028e12ac36d845f029612d20a6c639029a16ac0fc81b100fe014c1c982630c6e1a744778709173507fe1c9847911dd053631c850309fe06c4029814703fe288425585bf009e0534294853683ff00542c78012828f16ac0fc81b100fe014c0a388ef0af6164c1c989190fa628120fec393054e24620a3c4ff0362014c3cf81470af6164c34d86a50c5218ec36087a883f301fc02981b112b1018e2b886350c6e018c33d41b18c7206c20f5c45f040506c60d88843036201fc41341b183f207ac0d884c711a615ec2c9869b0d4a18a431d872d11a6163c00981fd121d07e60f5807f127107ae0fc841d03d606c4263858f0f4215ec2c9869b0d4a18a431d86d100261eb40fec5130d8107e628381b1098e061c147829903f22c1411241f991ba22e42d38a830cae03743c541eb80fe1edc0d8850703d615ec263807f1506169c47f41eb80fe22fa0d8c83d036212fc02984ab10ca204c36d41b1836210743bf41b18a0e201c05c8224830f15c434785550aa61ac20bec17d0c2505861eb850702c105c6085823a82c3172414a84a2828f150c3c7412f89661f8a093c4db093d0186097806081c3141c28089c480ff0384029807f09561b6c21185270a9101fe5c3886300fd032e3f5862d122d01fe03f812702b61cf411080531922030c065814711a626e44e287d7121e15ec1e984350dc1051e283814701920a640de876b10aa0e3c34d8c28824f056c39e822100a623bc3f68a211422278c2bd843507a61b8448c407f81c2049c03f8c908197032c2bd88dc82b316a43a28a8281c30884070414b85ba129412d414781920c542bd88ec82831fe425787fa81cf05cc0a040e18876163c64880d50025035e22c850f09f61c545b540cd819a0f341eb897e819b03344c540cf884e003c0708146819b0f3c4fb40b98b4e203a04fcb1f166e062c5a74075829a056435f40638aa609ca029c05301ae00f4166805319d200f405c860b019e118c58c85f500c6163c37d4063807a014c03a81a108c6147403185970d3618a432d80cd15b100f6029851d19d2018c01e8989013e15b42b3856b03f61dcc30582bb0c46052c2c7800d03f20f0c0b187bb07aa0efc464890701ce08520a5c03d1312027c0fd8a3d00c6164434d865b00a633a42b5860b05761dcc006851d02c603361cf814a813f014c01e820b02c226243a4809f0c7203340b183d51192265c4178907063a24aa0b1c911128a)) (q (ReplayFast.packedGroup 6 0x87a059c005167203cc57683a705f225fa002c0fd000a2cfc0818b3b05e225fc043c3a9043500161d18103167604fc53f8005178a00bc0598086827f011c017805a82070374074c103008e03a2081c04719da1ab2074c27d0c5502ce08f800d089d028e01781368137158c045c1131601021e58080f10ac62bb2039c34b06922d142538b40805f00bc046808b099202cc5698b3300e606ac0d78b2f02da06a2039c0870bce022c04684c915a602bc53f802b0136319c0f280731672085459e4087811602342648ad3015e084c53f402f842e028c043808d005e15fc59980af14fe040c0da82d281570d1459e40a3864a00bc1938b3d06562f4c59c402f811a022c5a083490156111c59f80af099202cc53f8ad3166600bc59d80a301d20c3c09f816b05ce0b8424a413f861e0ecc1d7828681d3040c04d8b43040a14d41b940a3815600bc59d808b011a2d042648ad3088e2cfc193832b167a2ce457480e9154500be045808d1682132456980af14fe00ac0598b330206072c59e802f06d604fc5a281cd040219b40514201836a2cca017c08b011a132456980b3166606d4045808d09922b4c0578a7f01660dbc2f385db005d072e0598b33011602342648ad3015e29fc1a4810304f60c9c0da81e50bce178c322863d16de10bc18d40ab968202ac56980af0166072c1018b3c8397080409fc0b3166602bc53f810309e22cbc09f81cb0c29086e0788aec84032d14100821a842b0c9467d42138206072a100c10308e619542ed80af040100be53f866d005e2c42102ca5914a9080e53f802b0692040c193866d089506d60da8b108207040c59f83030409040e0818b43060a08120fec325064e0f0459e4103840602340818499015e07f2081c203011a040c1098b3918c62ba424383b515da085410dc0b31665085610a821781562b4a10acb450a6607345a0834b0136017c2f886730a45084e17e8205815e29fa081c20305222ce417e810314fd080e05781d2827f04fc5884035806a2c42100ca5714fd07f653f81d305fa318c59c41f984622d3a0f5c5b90ead067e0ee8173033d079e2c1859a83c30c0c22541d994662c720ebcb6116b60e945af416385d600340fd825913a60b0c18181628397176c52b4085810a1e4a0e3c563074610e20dfc00d04b1044606e8111065d06c62dd89d883331414522419584620cd20c2c2310d91052e2c1814a82ef13640bb41118ada2f92020c515090601042a640d184861cea04ac2d90949024629e85388013034404880090302025422f858b0eb902562c5845f0466149c1bf81110129002622f82330a4e29444f9850d064200240888ba7032a136c0c241958cba07aa088c45f15160652004ca510642117c2938233022200240cac0770741034606889f30a4e063e0b3833714950346234800b01a106162b2837f0f0d034622f8a510a4e27cc0b384db01a2041457b40d1884e0f0425485650dd20e6456080d08287050c2ca418189b613cc2c5881282f3063c4fd40c786f2031a0b8c63f001905be0b9880482d71264659408197c6020409a40198bee19041d58351032a0062042c4a10109058e1788aa4804b003c012415788421ad20a6c14d06ca0d9c452414d830a22520a5c4d50b39040628e872481db04040764147834206da0a1c4ef09e21c720a0c505198e2912097c2e5153211f208ec4db0129046e2b985508223162c4f98ba7033104061bf82010535033e61782c1073903364e3829913d5031e2b9867c818b1c7c3e6409594a22eec06340938a2625bc3a182b10ad21b9c23a407780ee033a048c1c714a101a614b82951259002e00f8091012a10a427e806d0642002c29d8a8b012601a205ac21b08be0942048c01f0852024406a864880f310a403c82ac812b0254058c151003d02b61358a4a812b023c288801f0b1e09c2047cb87003d018e28b85c11755017608889c0806714243fe401f88d200cc211801f028e00cc2b98b0500ba018c2bd85930d361a94314863b012a1404047867a812b247417980b480c7007c0a38b0500ba00cc47988070f42239c28081e30822018c133405d8066007c45f857b00b9023e3da848d0c6501764af881f0f822534280841119c500ce019858f0026007c23484ab002a131c349852708be151c25a80b9029a049c2a5805d182e0aa44008807103e023c2848cb080bb149c0a18a8b016100ce009801f0a220c94234809503561b640568c550a4e29444f9814315160c640d080b10112051c08080cd07ae165c34d80330c52196c33581ed122a01745ca89110282031412d40cd8b1e23b448b81ed019a00844bd4101828e207c3e0894d12aa23fc3618171173902c626d816b02ad02b600f8147147a164c34d801f0026025436c80ad02020474352863b0d32188400f80b102361a9431d826305d61a9431d86a10d061a6c302801f00260c944568253049631c44078267067a04ba058c0b114250476352863b0d3619ac32d8605035623b447387a104c6099c22081cb11ca189445c82e30ed6042c12786891616019452d843118d50406009801f0ae6256c3e0894d12aa115445f866b147a23fc562856112920dec3128162815b163c00f8013012a1b6451e85930d4a18ec35086830d36196c0d5832508d213a404480ad0066040408dc3df04c50406352863b04c61a9431d86a10d06) (ReplayFast.packedGroup 6 0x8644c5408180ce101c2fd406981c60fcc2ea4067809e06ac21e8069035618e400f800b010202e4033852713e6059c5258567023a0cda034c6390dde14240d584690b1e007c05d850d015201a4040845f0a4e27cc62a8a4b096a059c3e180df0c92061c073815880d3023c2c7824308a21bbc28481ab08d2002c040845f038212d4034854f0f9102ee0478067001602e41218955011e24e425f80c9128902e625f86ef0a1205640b9885506d620f2054c1270103023c37785090016020405486ff09f20562054c08f0016020451e86ef0a1211a40b980b90365020628484690486020425786ff02e61e5a040c469129e24fc49984bb0191019e04786ef0a1206ac43284c702e6002c0ac8243128225440648934803b03741f083db17c602d41bf8c8f00ce00743828080803b2f8c1ed870501ee323c05a837f0d96007453a80f5027202ec067827d09360702040c3bb05f60ef2033c13d07b62f345f1815e803b03745f180a900ce02d4365837f07b60f843c58081003a2b040228bcd005209f41dc81c109d2075205ec0b5001902ee1f0837f0d9e1ba2040c0810f1502d61bf80bb1719009e013851308ce069c05a40bb8d020a7c1bf87e90b6a0e5c4208608816b13dc19184fa8067115425980328167036c50040ab870a030200ec01d177901c6038865e804b1b2c00f4023905e266c0ee8a4e803b008c00e82a3004902962b986b681470f542a7409d8a5612b204dc5a70fb1026620683f681170fb45af408784621db2042c0b502fd020e166800a80fb09640fc402f8cb619ac01740378fee00da03ac197033501ce118811080e30a5c183405b8432004a027c221011d011e271819c808313540f3403d89be15da007c5bf02ae003c2df8ced0a2a01d42a6401180a62672007c07100b6116428a85bf1596013c26f84e10a7e00345dd804100e60044007803d0ece011c04187410416097c67d81fb012e186c07789d3187e058c042897e80e7013c270800d0a2a01c422c85bf090609fc15f841f0e822f62027c07108b2145423e8a7d009d01c61b4853f04d9017e0c88a9280b70f9c31c84591312145424181f10c46003402d8053144a11fc56581d101f6035c30681430f4e058c4c28929120a1f2c46384b11059016e26f83e480b3063418940558ae61acc24e86611771010e0538266806f05ec00140358b0e27d2017c37b037100ae3fb8002803308c4001401589b207aa001c0030419001e1848bba8007086c0038b39002a000c01780191682113404d80f914fe00d40158ad2803300645808037167e299c5e285dd01e6001c34b8b38805701f45d180428033001c59c8019168203e453f83490055006600a80bc800f015459d8037167e005401782f1000e19542ed8059167a00645698a5701e500661988042800f015459d805b006e2cfc1788347002a000c22280f914fe029400c800706e22b4c59e832514ae1774333801307b20e945c48b4080b700dc59f82f1068e09fc59e80590caa03cc003c003088a029400c800706e1016601b8b3f05e219140438b6e80ab016402a8a7e80b3016456981fd006b00dc59f830314ae178431885d90bca0274001844506e20d1459e806d006a01cc5994059806e2cfc02a8a7f014a0c0c081801880ab011c017830d00b5006600a802f008600dc59f8003088a02941818018806f015401b805916720e540744059806e015407f8a7f00560d241a28b4107622cf202ac00301fe29fc2228b3b006e074c1a380a500562ce41ca8055064a016202ac02b1672029400a8003088a00bc09a83f115a609fc52b8b3d0bc20c9c21b403787f2000a015c0150006111404d869718461a7a00ac01502462b4a00cc325066202ac1b8401581f2006459c8047022e000c08f814902aa2c0410d80bb025629fc04e805f088a00545a1802b0bee00dc0758347068a0e8c59d8b3d06162eea015ca7f005602742f185d708c201c452b8b3d064a0bac18181d304fe2cfc6558bba806f04ac2fb85eb0c962fec0868255041e095c59b401580560274182801514ae0c9419385e1167a18c467d8a7d06862d1429883748033006459f80ff022e0eb453f4019843600641d183a9074e2cec5a0835d1859006608b80190bd200da00ccbc50ac602ca00aca57013a317a001c019168200bc0788aed00060d141ac8b3c800700645a080fd167e000c1d183a9167600161ae8bb68007001459d80030256022a003c32715a5001600c8b41027a028c59c8005005e0c2c1ae8b43002a0262001c0fd167e00141758003000e175c07c805514fd001e32085f7059e001c075405982060dc200cc0fd167e028c59c800501e22bb408980f3074e0bac00c805916760c2c5a141138bee299c0454059814a0d2422385d70ca6199402c8375099a0f6200cc0a50266000c00c8268820719542ed8c271621028e04580a3168203f459f80f115da299c5e285dd0d2e03ce07c8a7e814703e40788aed14fe1a5c2eb85f70226071c580400581fa001204dc02f064a010c1958ad2800b0374002897b167d001604d84390136001459c802f074633242de80a314fe1a5c2eb86410bee0bb459d83b715da04f42b1815f0167047c580409b8b1e00bc5a080b3013604dc53f409b96822cfc2238b3f0746001459c82ff07b203c43328aed0bee026a059cb3f000a2ce40598a7f05fe))) (q (q (ReplayFast.packedGroup 6 0x288a022c727060211fc22d87b0807f011401f80670a3a1cbc3b381e91836151413a8368808b00fc3b38333066202441b4403f89c200fc06980690a7a15143978045193e0a0a034c00f09be138401c80d308561c5a01fc03f08b6040467487b10dd9019e00684e10dad01465438a1100ce22a2027ccbb0c5501063458144805b052c2d889de804b16e425c401b811a054a00cc0171416014442588e7002e282c00c898704621e8c043401780a6281400b804f1299005e0298a050b1e00644c3801713aa086401240198036281400c82eb001a253400b89d5005a1b2c473402d8036281400c8a0b041e00260588008803700640298a0a803300642c18177005a0fec00d402d8032160c0168231036100b600c8bdb003728241b68a028033006401682eb09ce006c02088e680372814114894d003606144ea402d80322814503884b005a16e402088e706761d9442c86ef13da27542be82cb00e2133a020c84b140e05ec10780928033281c42582eb003228242dc851509be0a24372818911ce27b409787a48033212c503836d14060cec473817b0f560062016c02d14160f541eb83cf13aa280c30b89ec805b0f0c117894d005a281400d89d5006b08c430e402d805a27541e883c7140606544f6402d90960f0c117894d006a239c01689ed0796280c2dd800f02a2010450487e7140e078c1228651122900d61e1874d0676161c11580351406167c1e883cb0b66275407689ec8037212c03a8017811e006c50580811362141c14c80a900d2005c4f68987024e281a03ac01b00a2239c03a8a0702f6024e118802a811f0e1c201808382a21bba00dc387011e282c04984030106006a049c08f1416024c04089b0812728240478a0b097e140414c80a3030d023e504808f0a22024c3f38ac914060db404d8986814708f448a409b8a221d342ef80790d09024e504884b03c614042b9841b122a026c473833b021e280a047ca091096078c39085010ae601444738b351229021e01b8a0680ef08b40154073941a21340bd88e880ab090402a406f847e050202ec0bd0039010e2dd83fb010d00b62c28072805315cc23b400b8a361e0c138400988d2163c021806f03820d9423480430b1e023c004805d003e002c00e8c3d0052171c0e084c500de141c14780170a2625f448b85930d361a94314863b005a253c36088ea805b163c047800900ba007c213809300590026037850700ce007c02e8043001601dc4448295002e228c004814c80ef01bc033804306ca2232037c0670016226402184690b1e070400f805d00ee007c2c7804300ba023c0058469003a30f401485c701460f5c5608bbd0a26193409084f509f614840d080a500de24e405d890d03da234205dc05d003e109c016808f0b1e024a052c92f121607b4466402987060e0401380770051028e047805d098a002c234858f003a25f42c986a10d0626ac46780a3147620d2051c08f003e0174005858f084e00b44da80938012171202ec00b00ba26e4005805d13ba010c2f786ef08d2141c0448069898a028a02ec04300ba01a406484c7098a20ba034c043001625b402e8297098a0f4c2cb869b00d21a9431d86ef0a9e18a427f800b00ce22643ff88d280bb01a4021800b00ce01744b188cb0126242418e883081270f5c00588cb17361a9431d86990c421a6c314857b134a024c4d380b91211024e4f987ef1211017604984c500b9024e02184690111017603486ef00ba0582034c0430016023c03487f30016023c49c84690192131404440698086023c2c784510dde002c498886913ba248c28384c50a9d010e05280690086002c0478939011e02a44a24069801601a400f4043811e010c052800b003e019c43f892f0e1e024c4a3893b102a0322052c01f014a002c034c0bb00d2007a05dcc3d012502e611e8b9715761f3c30740a58086002c05284c70172031441987510d36196c00584c70dde15c432780bb047a19ec23686dd106102ee00584c7101102e625f84c7095e1bbc2b88507017202a44ee87610d3602ec389867a817708f440540b9907e141c377858f0ae20a6405c880d047a16bc083862f0e1a0f4c0b28b97080a27c205cc5a7122502a62bc85ed0792320a052c04300ba1bbc00585710cae164c34d865b014a031405485a70b32234c4d489ad0dba0de416240a98016243a052c507030e2a0c14c871280bb002c11e80c10f8d010e02180a5015202e402e8127017623b446e833911e502ee2348423017608f4060c9110192245a05dc469084615ec377850701761c4c54140bb8dde141c14c8187097e06f42ad40b980ce1aec357869b0d4a0a64314863b113a237428987dc80bb02a400584690db60172054c737003d029600f8be30086023c4aa8945019212bc25f895b024e257a021c08f001624e400f87370016019c37780a9147a234c4e086bb0d361a6435286210c76243c31485a7047a092c55d8c13172e0294021817d04c102a6093800b01c202a409386ef00161964582822511a502a600587c680cf019c040c6390015019e033802500ce020405480b91382105405d869b063e246a05dc76117c627f205cc067001202a40338509035611a421180b9051e02ec34d867f08de053c2ac883d023601fc21e40bb8b2e164c1e18beb059a195a05cc9f900cd02a604080671372284c0048a1706ce) (ReplayFast.packedGroup 6 0x7bc0ec400f811e008a005c04d00660b3401980190016003c3808009003611ac30340338032002c00787010012026c019807900ae009c03d801a8067002c007870102a2016c37780090136028c11e86a8801f1464022400b80161b64377805b014a0024009802300d215d40ed800f13e600640d085a5036e2624033400f80d2004c377805b0016029405c800f0176028c019400f804615d400980090f06003c00d863500e20062007cc0f00d1002e00580690026006c02880230aea016c0ed800901460134087802f001e019c0dd400b80d2014400980230832002c05d805b0146036c03e400b810e145401c803d0ee60392004c0090016142c009400b80160142004c00b0012014401f8052808b021c022403f8a0e02ec01f826c801701d40058001011a0222005c00b01761424009400b80ea002c338800d0111002e37a800b00c6034a005c00900ca002a03ac00900a5019600780528013140c02884ff0122140405d807500ca002203ac52f01a5002641b80090f61019622c8101034e027202ec027006f08b400340218aea008a00ec075006a1b2c006809b014600d40d680bb00ea00342b98be30042185c03c8057003a017405b80370b5e01b431d806512e601fa04ec1c3066213ea00ec1ad006a02a400e809c80eb0abc1bf83dd00ea333c6154075806a02d406b8035017602e422a8075016a02741bf886301ba0a3c5c640dd834a1a1c31d80690026303c02d40db859a026a06cc40d0be5035e033801281a7004c282805280f7042c03d401d80020072008c2f50021034617e8010819f0c1400840cd86da0042064c303002103161e5801081830f4400840bd896e067a03dc5a7147101e600d8411003101b61b28010806f01ec03c878900d9001e00380368177001c511408d800e0232044c0070111019e00380668167001c05940b9800e289205bc007107502c6003816e815b001c0664057800e015a054c00705bd029600384648147001c0e740a1800e077a04ec007112d026e00389d28123001c0504087800e1dc2042c00711c501fe003895280f7001c49b4079800e26da036c0070fa901ae00388da80d3001c4334065800e229a02dc00712c1014e0038a2680a3001c4e3404d800e247a01dc007140100be0038a18804f001c47a4023800e27aa00fc00710d9006e00387f0802f001c4f34013800e22d2004c51b054a2d5a003c053012200240038a1d14e21a64310891900260b34477817b13b600ac1168392802718e40298007012200244778a1d00da005a003c01b0026054402980070036002431c8085003e049c02682dd00fe004c092821914961bbc2528a850956112200fc01b00a6002431c808500b6014c004801b0c72163c01186ef0eaa0214009801f13e6149c26d818e803f006c03f800700a600240268125150a283a00dc00700a6002431c80850122163c03a801f004e008c17b869b0d4219ac2e8802f09161484528801a805f1bbc18c801902f20df2013c0530c7200240ad8151010d007e02980090c72021404e851108be01ac003802708420f8c034801f00f202b2013c00700a6002431c808500ea009c0048050804f1444003858900a6002431c808505ba0a04290812701220bdc35085d10037108c04d400780a6002431c808505d60244003801b00ea3104013891911de28444f18c290d3619ac01d8019005e1a2408587ec807719ac32d83d3064a002400c8431005e019453b87ed0076042c13c402780a6002431c8085000e0364510401b80fe001e0038053001218e40428181004e060c03d8393003600243aa85130356117c24384f507820d8c25585930d4a18ec34c86210d3618a40048a211232256405c88ee80f7014c00486390726117c2c786910037148405140078c7209640298009072602142c78075003e04b403d801b0b8a27cc2938a5109b6049c1a0816706c605e4003802308722e0a00dc07b0262144c196801b03ea0712051c0910012288448c8959084610d411e80b6813722bc0cc8a2081230024029885c801318e4004402f88160f4c017401f803e021a01bc20f006e2892046c07b0852258406a82cd025223d40848627123d02263f8801912c2247c08586270c7223d2042c00d12b21f14006858f010a07fa043c01711dd0216255808481030d9c0084077852e0042034c5c300d101d606e861e802f083c00f8959041e007c00b885d063a246200bc20f003e01d425580770026108c22f820f13e6149c2a38a11002e11044fd8167154101de107801f143901d62bd820f003e164c352863b00ea1e141c9826080eb15ec107801f0b261a6c314885d143a078c51089f303422e5c48c406d82f601da011c2b70d4d004603a8011004616ec11883fb0b3e160c4cb40238c72003449580810022160c0bb806d0046264c2b9882f1192266c0f18501166a241a011c0810046277c00840299a3618ec014406d80da1bba040c075132d01f62b9850901a101d62438639105e23240bd863901260042011c82f004600442da82bd1336003403a81e3125501d6011851d001a18e437b89930ae6147c27f807512da241c58e840f003101d6006892a80471434011406d806a0042011c00d03de008c31c800d00221bdc03e40118022267431c8088808b00fc022406b80d601b462d40718b4a104433d406988a60572033c86702e6)) (q (ReplayFast.packedGroup 5 0x8bc020800515dd009e005802113ee002400f802396c2111c5af402187fa000200fc001045e04ec12e401b8006012c5bd83a70515005e0088b5a8027001c0688a92801f21c40004009800221c431c8001001200b40008013001e00241c48a6907be005c66b81ef176a013c682809304fa016200bca6900261fdc3364013800200d41718009071229a400585b7000e1d6c54484e300260ff40f782d50fee0f14001819316e9004e000814b0b621d2a007c009001e34143ad820719d20ae4009400f800200241c48a6903de0ca40078a8c8027000400483890025002600080350011004e00585b700da03344e2400987260024171807700260b5400585b7018a1bbc36e865b0cea00640628ba8802700040048393001616dc00e82e3018201dc00983ed16d221cc356801116d9004e0008009003a0b8c00585b70182001c1f68a9a801300041c98a690016002426e84e507be004c16a801d0dde00ac0bd88b9117e23cc2d3823d0051004e000800b0b6e00d417183c507fa002426e84e514d22c8c049818b0d1a2d4a004c00114ca0b5400585b7001200d41fe82e3078a2dd2004c00100121e8c1ef400f83ba22ca005c0430001001e00380af112100261c984b314d1001e1188001800e000457b81050421001e0448863000301a40008009096e02e400584c30176001c019801680130024011857500d2001c009800f00360002004c00100160034004801f0b9a01440ad836b005d007e019802700d200dc00540098066009c03480070026000405d8009017a02e2004c00701ae008c2ba80690002004c0ee800f0012028c026823f08be051c00380d7017614840078009034602b45df401b814601bc0264017801a10ec22b86b8800f01a400582210002002c00b81710176130c003802300a202b420c8023001600241168b870146013402a801a802f017400540078042001c004804d0036008c0518241002e00e400c401780160134003801b0482028c03c80090632056c01786ab0cd20064043802300160134006800901322b14061803b045a013c16b8209053a0a32003cb8700150006029801700d2002c0068001044210ec1038773017607dc051803d0166001c01f80ca800f002405c8007096601ac042801f0162031a01fc4db012900f6005800d07d60004110843b19221ae406582d701e20122019c2210015005e116800b8016014c0118017003600cc02d403982160362019c2450012028c20986350c72026c3198068802f0b34026805b0072020c12c809b00160024028803301aa002401e85750e02005c3858080807b08f42d386a88073096404d800b0012003c04680338142) (q (ReplayFast.packedGroup 4 0x17c6188175002d004e0df800900250046000801510ca00240038a93001a0324067801116be2d8c5ad816b15d230c4531401b800206fc004800700362a4a00cc001001206fc0038a9300322d6c00e801b8192022a00cc1bf0012001c0088a92800b00242438005000e06fc549801b0032007654c80d116b1006e00281bf090e0624001800900362d945778489058e2d8c00e836909cd00763b1800080370004243801906be1d8c29640198012001c00b8a92800b000424381890006002400580050cde198c00c8be7027a313457782db087d006600080050cde09640008487000a00641f48a65008e00740c480030012002c5b28b5f15de2d8416d831118c60d545498b590062111c4ee807305321b540f040198002198c1f4866f0b0a0e8c0c4800300122ed429680970d160b6c1ad8b5f16ba2d845a785cf088e029c0e480ab00c2045458140058002121c0048023004208bc38880050a5a1a2c1b0835f03ad001601080230016006c0028001090e008c010801b050a08bc004801f017e04645818b5d16c2100400c401f80460084004801f16be2bc41d38b608037000411784870312000c004800b15de0464020801a80470004243802707fa0004004800b045e1c4429689f70d160d8401140278002009c1fe8001090e062400180090016) (ReplayFast.packedGroup 2 0x41188c650bfa000400180050012002c51a8a37000e06240068035001e0ff44a186ef0b42004404f81f30da90046432881b0e722e7c42b400d80020094001400780021e8c001c1690002006c00c8015037e00240038a93001a000c0098b590022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18400 : (runProg 6 (evenMask 217) (s18400,get4 s18400 0) p18400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1276 121),(R (R Z5816 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3441⟩,⟨⟨Z296,(R Z5239 u109 109),Z296,Z296⟩,⟨(R u65 Z1694 65),Z6809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2610 u82 82) u122 122),Z3778⟩,⟨⟨(R u76 Z588 76),(R Z5526 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u40 Z1835 40),(R Z7322 u28 28),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u62 Z2783 62),Z4348⟩,⟨⟨Z958,(R Z5681 u109 109),Z958,Z958⟩,⟨(R u121 Z2117 121),Z7780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3034 57),Z4922⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5127 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1421 90),(R (R Z5861 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2388 126),Z3572⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1741,(R Z6847 u28 28),Z1741,Z1741⟩,Z2661,Z3862⟩,⟨⟨(R u80 Z680 80),Z5588,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u117 Z1903 117),(R (R Z7524 u28 28) u82 82),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2825,Z4502⟩,⟨⟨Z1023,Z5710,Z1023,Z1023⟩,(R Z2188 u122 122),(R Z3121 u122 122),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5151 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1510 62),Z6724,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2452 u127 127),Z3642⟩,⟨⟨(R u65 Z427 65),(R Z5446 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1761,Z6870,Z1761,Z1761⟩,Z2678,Z3931⟩,⟨⟨(R u71 Z746 71),Z5614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1976 u104 104),(R Z7594 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2913,Z4602⟩,⟨⟨(R Z1126 u94 94),(R (R Z5746 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2240,(R u126 Z3305 126),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6767,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2547 121),Z3713⟩,⟨⟨Z484,Z5475,Z484,Z484⟩,⟨Z1813,(R Z7133 u28 28),Z1813,Z1813⟩,Z2704,(R Z4168 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5652 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),(R Z7738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2948 57),Z4698⟩,⟨⟨Z1199,Z5777,Z1199,Z1199⟩,(R u76 Z2272 76),Z3359,(R (R Z5028 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5104 u84 84) u93 93),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2348,Z3489⟩,⟨⟨(R u71 Z319 71),Z5251,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1701 65),Z6823,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2620,Z3789⟩,⟨⟨Z599,(R Z5532 u93 93),Z599,Z599⟩,⟨Z1846,(R Z7359 u28 28),Z1846,Z1846⟩,(R u62 Z2790 62),(R Z4386 u93 93)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5691,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2151,Z7801,Z2151,Z2151⟩,(R u121 Z3058 121),Z4926⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5133 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1427,Z5955,Z1427,Z1427⟩,(R u126 Z2394 126),Z3591⟩,⟨⟨(R u71 Z361 71),(R (R Z5297 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1749,Z6852,Z1749,Z1749⟩,Z2665,Z3868⟩,⟨⟨(R Z703 u94 94),Z5596,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1931,(R (R Z7530 u28 28) u82 82),Z1931,Z1931⟩,(R u117 Z2854 117),Z4534⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z5716 u63 63) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,Z2198,(R u62 Z3181 62),(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5165 u84 84) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1553,(R Z6738 u28 28),Z1553,Z1553⟩,(R (R Z2477 u16 16) u64 64),Z3656⟩,⟨⟨(R Z462 u12 12),(R (R Z5453 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1771,Z6880,Z1771,Z1771⟩,Z2682,Z4074⟩,⟨⟨(R u80 Z788 80),(R (R Z5624 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7616,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z2926,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),Z5754,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2245,Z3319,Z4999⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u80 Z1638 80),Z6775,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2560,Z3733⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5488,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1817,Z7179,Z1817,Z1817⟩,(R Z2716 u84 84),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5657,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z2043 40),(R Z7744 u28 28),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u121 Z2961 121),Z4724⟩,⟨⟨Z1224,(R (R Z5787 u63 63) u127 127),Z1224,Z1224⟩,Z2276,Z3376,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5116 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,(R (R Z5842 u63 63) u127 127),Z1358,Z1358⟩,(R u62 Z2358 62),Z3515⟩,⟨⟨(R u71 Z326 71),Z5261,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1720,Z6837,Z1720,Z1720⟩,Z2635,Z3830⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1854,(R (R Z7491 u28 28) u82 82),Z1854,Z1854⟩,(R u126 (R u117 Z2806 117) 126),Z4442⟩,⟨⟨Z976,Z5696,Z976,Z976⟩,⟨Z2162,Z7830,Z2162,Z2162⟩,(R Z3092 u64 64),Z4932⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5138 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6367 u82 82),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2403,Z3613⟩,⟨⟨(R u71 Z366 71),(R (R Z5306 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1753,Z6857,Z1753,Z1753⟩,Z2669,Z3876⟩,⟨⟨(R u7 Z722 7),Z5601,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,Z7569,Z1957,Z1957⟩,(R u40 Z2884 40),Z4562⟩,⟨⟨Z1080,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1080,Z1080⟩,Z2220,(R u126 Z3201 126),Z4980⟩⟩,⟨⟨⟨Z141,(R Z5175 u84 84),Z141,Z141⟩,⟨Z1558,Z6752,Z1558,Z1558⟩,(R u80 Z2499 80),Z3677⟩,⟨⟨Z473,Z5459,Z473,Z473⟩,⟨(R Z1788 u3 3),(R Z6951 u82 82),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2686,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5635,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u7 Z1995 7),(R Z7690 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2930 u104 104),Z4662⟩,⟨⟨(R u7 Z1143 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2253,Z3335,Z5005⟩⟩,⟨⟨⟨Z269,(R Z5222 u93 93),Z269,Z269⟩,⟨(R u80 Z1651 80),(R (R Z6796 u28 28) u82 82),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2582,Z3754⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5502 u63 63) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u40 Z1823 40),(R Z7248 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u117 Z2761 117),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z859 u82 82),(R Z5664 u109 109),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u40 Z2052 40),(R Z7752 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z5797,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u76 Z2281 76),Z3388,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5121 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,(R (R Z5852 u63 63) u127 127),Z1388,Z1388⟩,(R u62 Z2365 62),Z3534⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5267 u63 63) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1729,(R Z6842 u28 28),Z1729,Z1729⟩,Z2645,Z3858⟩,⟨⟨Z657,(R (R (R Z5576 u63 63) u93 93) u127 127),Z657,Z657⟩,⟨Z1871,(R (R Z7512 u28 28) u82 82),Z1871,Z1871⟩,(R u126 Z2813 126),Z4478⟩,⟨⟨Z983,Z5705,Z983,Z983⟩,(R Z2183 u122 122),Z3117,Z4954⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5145 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1470,Z6714,Z1470,Z1470⟩,(R (R Z2448 u109 109) u127 127),Z3617⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1757,Z6863,Z1757,Z1757⟩,Z2674,Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5607 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1972 u104 104),(R Z7589 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2905,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z1100,(R (R Z5737 u63 63) u127 127),Z1100,Z1100⟩,Z2236,(R u126 Z3301 126),Z4984⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R Z5180 u84 84),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6758,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u121 (R u117 Z2538 117) 121),Z3707⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5466,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1794,(R Z6994 u28 28),Z1794,Z1794⟩,Z2697,(R Z4146 u84 84)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5642 u63 63) u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u71 Z2018 71),(R Z7733 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2942 57),Z4676⟩,⟨⟨Z1182,Z5771,Z1182,Z1182⟩,(R Z2267 u12 12),Z3352,(R Z5013 u109 109)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5234 u63 63) u93 93) u127 127),Z291,Z291⟩,⟨(R u1 Z1666 1),(R Z6804 u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2589,Z3762⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5511 u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u40 Z1829 40),Z7258,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R u117 Z2769 117) u125 125),Z4330⟩,⟨⟨Z919,(R (R Z5671 u63 63) u127 127),Z919,Z919⟩,⟨(R u57 Z2086 57),(R Z7766 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R u57 Z1248 57),Z5805,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u76 Z2286 76),Z3424,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5089 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2316,Z3443⟩,⟨⟨Z298,Z5242,Z298,Z298⟩,⟨(R u65 Z1695 65),Z6811,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2611 u82 82) u122 122),Z3780⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5529 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u40 Z1836 40),(R Z7353 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u62 Z2786 62),Z4358⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5684 u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z7791,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5128 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5862 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u126 Z2390 126),Z3574⟩,⟨⟨(R u7 Z340 7),Z5293,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1743,Z6848,Z1743,Z1743⟩,Z2662,Z3863⟩,⟨⟨(R u80 Z689 80),Z5591,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1919 u109 109),(R (R Z7527 u28 28) u82 82),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2848 u53 53),Z4506⟩,⟨⟨Z1044,Z5711,Z1044,Z1044⟩,Z2189,(R Z3123 u122 122),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5152 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1515 62),Z6725,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2453 u109 109) u127 127),Z3644⟩,⟨⟨Z440,Z5448,Z440,Z440⟩,⟨Z1762,Z6871,Z1762,Z1762⟩,Z2679,Z3939⟩,⟨⟨(R u71 Z748 71),Z5615,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,(R Z7595 u28 28),Z1977,Z1977⟩,Z2917,Z4610⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5750,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2242,(R u126 Z3306 126),Z4992⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5190 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6770,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u121 Z2548 121),Z3716⟩,⟨⟨(R u90 Z485 90),Z5479,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1814,Z7145,Z1814,Z1814⟩,Z2706,(R Z4172 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5653,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z2035 40),(R Z7739 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2955 121),Z4700⟩,⟨⟨Z1200,(R (R Z5778 u63 63) u127 127),Z1200,Z1200⟩,Z2273,Z3372,(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5105 u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,(R u62 Z2351 62),Z3495⟩,⟨⟨(R u71 Z320 71),Z5252,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1703 65),Z6826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2623,Z3823⟩,⟨⟨Z609,(R Z5533 u93 93),Z609,Z609⟩,⟨Z1847,Z7367,Z1847,Z1847⟩,(R u62 Z2792 62),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨Z971,(R (R Z5692 u63 63) u127 127),Z971,Z971⟩,⟨Z2157,Z7813,Z2157,Z2157⟩,(R u121 Z3059 121),Z4927⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5135 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z1430 76),(R Z6047 u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2396 u109 109),Z3593⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5300,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1750,Z6853,Z1750,Z1750⟩,Z2666,Z3873⟩,⟨⟨(R u7 Z716 7),(R (R Z5597 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1937 40),(R Z7531 u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u117 Z2863 117),Z4546⟩,⟨⟨Z1076,Z5718,Z1076,Z1076⟩,Z2207,(R u62 Z3192 62),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1554,Z6740,Z1554,Z1554⟩,(R u80 Z2487 80),Z3661⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5454,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1773,Z6881,Z1773,Z1773⟩,Z2683,Z4082⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5625 u109 109),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7634,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R Z2927 u104 104),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1137 7),Z5755,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2247,Z3324,Z5000⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5209,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u80 Z1640 80),Z6776,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2566,Z3735⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5489,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1818,Z7185,Z1818,Z1818⟩,(R Z2717 u84 84),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5660,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2044 40),(R Z7748 u28 28),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u121 Z2962 121),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z1228,(R (R Z5788 u63 63) u127 127),Z1228,Z1228⟩,(R u76 Z2277 76),Z3382,(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5117 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1363 u28 28),(R (R Z5846 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2360 62),Z3519⟩,⟨⟨(R u71 Z327 71),Z5262,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1723,(R Z6839 u28 28),Z1723,Z1723⟩,Z2637,Z3833⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1860,(R Z7499 u82 82),Z1860,Z1860⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z977,(R (R Z5697 u63 63) u127 127),Z977,Z977⟩,⟨Z2173,Z7849,Z2173,Z2173⟩,(R (R Z3093 u28 28) u64 64),Z4935⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5139 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z1439 76),Z6497,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2405,Z3614⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5310,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1754,Z6859,Z1754,Z1754⟩,Z2670,Z3877⟩,⟨⟨(R u7 Z723 7),Z5603,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1968,(R Z7578 u28 28),Z1968,Z1968⟩,(R u40 Z2888 40),Z4570⟩,⟨⟨Z1082,Z5732,Z1082,Z1082⟩,Z2223,(R u126 Z3202 126),Z4981⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z5176 u84 84),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1559,(R Z6754 u28 28),Z1559,Z1559⟩,(R Z2501 u104 104),Z3689⟩,⟨⟨(R u90 Z476 90),(R (R Z5463 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1790 u3 3),(R Z6961 u28 28),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2693,(R Z4132 u84 84)⟩,⟨⟨(R u80 Z799 80),Z5636,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1996 7),(R Z7693 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2938 57),Z4666⟩,⟨⟨(R u7 Z1146 7),(R Z5761 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2254,Z3337,Z5006⟩⟩,⟨⟨⟨Z270,(R Z5225 u93 93),Z270,Z270⟩,⟨(R u80 Z1652 80),(R Z6799 u82 82),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2584,Z3756⟩,⟨⟨(R u76 Z574 76),(R (R Z5507 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u40 Z1824 40),(R Z7250 u28 28),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u117 Z2764 117),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z877,Z5665,Z877,Z877⟩,⟨(R u40 Z2053 40),(R Z7763 u28 28),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4904 u84 84)⟩,⟨⟨(R Z1232 u87 87),Z5799,(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R u76 Z2283 76),Z3412,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5122 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1391,Z5855,Z1391,Z1391⟩,(R u62 Z2367 62),Z3546⟩,⟨⟨Z334,Z5274,Z334,Z334⟩,⟨Z1735,(R Z6844 u28 28),Z1735,Z1735⟩,Z2646,Z3859⟩,⟨⟨(R Z675 u16 16),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1893,(R Z7513 u82 82),Z1893,Z1893⟩,(R u126 Z2815 126),Z4486⟩,⟨⟨Z986,(R (R Z5706 u63 63) u127 127),Z986,Z986⟩,(R Z2185 u122 122),(R Z3118 u122 122),Z4956⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5146 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1472,Z6715,Z1472,Z1472⟩,(R Z2449 u109 109),Z3619⟩,⟨⟨(R u1 Z398 1),Z5431,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1758,Z6865,Z1758,Z1758⟩,Z2675,(R Z3903 u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5608,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1973 u104 104),(R Z7590 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2908,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z1102,Z5740,Z1102,Z1102⟩,Z2237,(R u126 Z3302 126),Z4985⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5181 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6760,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u121 Z2541 121),Z3708⟩,⟨⟨(R u76 Z481 76),Z5471,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1796,(R Z6997 u28 28),Z1796,Z1796⟩,Z2698,(R Z4150 u84 84)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5646 u63 63) u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u71 Z2019 71),(R Z7734 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2943 57),Z4684⟩,⟨⟨Z1193,Z5772,Z1193,Z1193⟩,Z2269,Z3353,Z5014⟩⟩,⟨⟨⟨Z293,Z5235,Z293,Z293⟩,⟨(R u1 Z1672 1),Z6806,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2598,Z3763⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5515 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u40 Z1830 40),Z7261,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R u117 Z2770 117) u125 125),Z4334⟩,⟨⟨Z926,Z5673,Z926,Z926⟩,⟨(R u57 Z2089 57),(R Z7767 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57),(R Z4914 u84 84)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5806 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u76 Z2287 76),Z3425,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5100 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z1317 90),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2318,Z3452⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z5245,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u65 Z1698 65),Z6814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2612 u82 82) u122 122),Z3782⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5530 u93 93),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u40 Z1837 40),(R Z7355 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u62 Z2787 62),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5685 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),Z7792,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121),Z4924⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1424 90),(R (R Z5868 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u126 Z2391 126),Z3579⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5295,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1744,Z6849,Z1744,Z1744⟩,Z2663,Z3864⟩,⟨⟨(R u80 Z693 80),Z5592,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1924,(R (R Z7528 u28 28) u82 82),Z1924,Z1924⟩,(R (R Z2849 u53 53) u63 63),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z1046 u53 53),Z5712,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2194,(R u62 (R u57 Z3130 57) 62),(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1516 62),Z6727,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2454,Z3645⟩,⟨⟨Z447,Z5451,Z447,Z447⟩,⟨Z1763,Z6878,Z1763,Z1763⟩,Z2680,Z4062⟩,⟨⟨(R u71 Z751 71),(R (R Z5616 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7596 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z2922,Z4614⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5751 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2243,(R Z3315 u127 127),(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6772,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u121 (R u117 Z2550 117) 121),Z3725⟩,⟨⟨(R u90 Z486 90),(R (R Z5480 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1815,Z7154,Z1815,Z1815⟩,Z2709,(R Z4178 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5655 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z2041 40),(R Z7740 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z2956 121),Z4704⟩,⟨⟨Z1205,(R (R Z5782 u63 63) u127 127),Z1205,Z1205⟩,Z2274,Z3373,(R Z5030 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5106 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5838,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,(R u62 Z2354 62),Z3498⟩,⟨⟨(R u71 Z322 71),(R (R Z5257 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1706,(R Z6829 u28 28),Z1706,Z1706⟩,Z2632,Z3824⟩,⟨⟨Z620,(R Z5537 u93 93),Z620,Z620⟩,⟨Z1848,Z7379,Z1848,Z1848⟩,(R u126 (R u117 Z2800 117) 126),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨Z973,Z5693,Z973,Z973⟩,⟨Z2159,Z7827,Z2159,Z2159⟩,(R u121 Z3060 121),Z4928⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5136 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6051,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2401,Z3595⟩,⟨⟨(R u71 Z363 71),Z5301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1751,Z6854,Z1751,Z1751⟩,Z2667,Z3874⟩,⟨⟨(R u7 Z719 7),Z5598,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1949,(R Z7548 u82 82),Z1949,Z1949⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z1077,(R (R Z5724 u63 63) u127 127),Z1077,Z1077⟩,Z2210,(R u62 Z3193 62),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5172 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1555,Z6741,Z1555,Z1555⟩,(R u80 Z2490 80),Z3665⟩,⟨⟨(R u76 Z470 76),Z5455,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1779,(R Z6907 u28 28),Z1779,Z1779⟩,Z2684,Z4086⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u7 Z1990 7),(R Z7645 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2928 u104 104),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z5758,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2248,Z3326,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5220,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u80 Z1649 80),(R Z6793 u82 82),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2572,Z3737⟩,⟨⟨(R u76 Z529 76),(R (R Z5493 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u40 Z1819 40),(R Z7217 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2718 u84 84),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5662 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z2047 40),(R Z7750 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z2963 121),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u76 Z2278 76),Z3385,(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5118 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1364 u28 28),Z5850,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2362 62),Z3521⟩,⟨⟨(R u71 Z329 71),Z5265,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1724,(R Z6840 u28 28),Z1724,Z1724⟩,Z2642,Z3835⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1866 u104 104),(R Z7503 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 Z2809 126),Z4472⟩,⟨⟨Z980,Z5700,Z980,Z980⟩,Z2177,(R (R Z3094 u28 28) u64 64),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5141 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1461,(R Z6533 u28 28),Z1461,Z1461⟩,Z2423,Z3615⟩,⟨⟨(R u1 Z389 1),(R (R Z5312 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1755,Z6860,Z1755,Z1755⟩,Z2671,Z3878⟩,⟨⟨(R u7 Z725 7),Z5605,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1969,Z7586,Z1969,Z1969⟩,(R u40 Z2897 40),Z4578⟩,⟨⟨Z1088,Z5733,Z1088,Z1088⟩,Z2224,(R u126 Z3207 126),Z4982⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1564,Z6755,Z1564,Z1564⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5464,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1791 u3 3),Z6962,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2694,(R Z4142 u84 84)⟩,⟨⟨(R u80 Z800 80),(R (R Z5637 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1997 7),(R Z7695 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2256,Z3339,Z5010⟩⟩,⟨⟨⟨Z287,(R Z5229 u93 93),Z287,Z287⟩,⟨(R Z1654 u94 94),(R Z6800 u82 82),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2585,Z3759⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5508 u63 63) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u40 Z1825 40),(R Z7253 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R u117 Z2766 117) u125 125),Z4322⟩,⟨⟨Z887,Z5666,Z887,Z887⟩,⟨(R u40 Z2055 40),(R Z7764 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z5800,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R u76 Z2284 76),Z3413,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5125 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1392,(R (R Z5856 u63 63) u127 127),Z1392,Z1392⟩,(R u62 Z2368 62),Z3547⟩,⟨⟨(R u7 Z335 7),(R (R Z5276 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1739,(R Z6845 u28 28),Z1739,Z1739⟩,Z2647,Z3860⟩,⟨⟨(R Z676 u16 16),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R Z1894 u53 53),(R Z7520 u82 82),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z2816 126),Z4490⟩,⟨⟨Z989,(R (R Z5707 u63 63) u127 127),Z989,Z989⟩,(R Z2186 u122 122),(R Z3119 u122 122),(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 Z1504 62),(R Z6721 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2450 u109 109) u127 127),Z3620⟩,⟨⟨(R u65 Z418 65),Z5438,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1759,Z6866,Z1759,Z1759⟩,Z2676,Z3915⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5610,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1974 u104 104),(R Z7591 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2909,(R Z4590 u109 109)⟩,⟨⟨Z1105,Z5741,Z1105,Z1105⟩,Z2238,(R u126 Z3303 126),Z4986⟩⟩,⟨⟨⟨Z194,(R (R (R Z5182 u63 63) u84 84) u127 127),Z194,Z194⟩,⟨(R (R Z1604 u87 87) u127 127),Z6761,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u121 Z2542 121),Z3710⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5472 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1799,Z7018,Z1799,Z1799⟩,Z2700,(R Z4154 u84 84)⟩,⟨⟨(R u80 Z804 80),Z5650,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u71 Z2021 71),(R Z7735 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57),Z4688⟩,⟨⟨Z1195,(R (R Z5773 u63 63) u127 127),Z1195,Z1195⟩,Z2270,Z3355,Z5015⟩⟩,⟨⟨⟨Z294,Z5237,Z294,Z294⟩,⟨(R u65 Z1689 65),Z6807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2607 u122 122),Z3775⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5519 u93 93),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u40 Z1831 40),Z7262,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R u117 Z2771 117) u125 125),Z4336⟩,⟨⟨Z932,Z5678,Z932,Z932⟩,⟨(R u57 Z2095 57),Z7778,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57),(R Z4916 u84 84)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5810 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u76 Z2288 76),Z3427,(R Z5070 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,Z2320,Z3456⟩,⟨⟨(R u71 Z318 71),(R (R Z5246 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1700 65),Z6816,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2613,Z3783⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1842,(R Z7358 u28 28),Z1842,Z1842⟩,(R u62 Z2789 62),(R Z4382 u93 93)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,Z7799,Z2136,Z2136⟩,(R u121 Z3048 121),Z4925⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5132 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z1426 76),(R (R Z5872 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u126 Z2393 126),Z3589⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5296,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1746,Z6850,Z1746,Z1746⟩,Z2664,Z3866⟩,⟨⟨Z696,Z5593,Z696,Z696⟩,⟨(R u40 Z1928 40),(R (R Z7529 u28 28) u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u117 Z2852 117),Z4526⟩,⟨⟨(R u117 Z1056 117),Z5714,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2196,(R u62 (R u57 Z3131 57) 62),(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1520 62),Z6728,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u40 Z2459 40),Z3647⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5452,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1764,Z6879,Z1764,Z1764⟩,Z2681,(R Z4066 u93 93)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5618,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7614,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R Z2925 u104 104),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2244,Z3317,Z4996⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6773,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u121 (R u117 Z2551 117) 121),Z3729⟩,⟨⟨Z493,(R (R (R Z5487 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨Z1816,(R Z7178 u28 28),Z1816,Z1816⟩,(R Z2715 u84 84),(R Z4180 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5656,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z2042 40),(R Z7741 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z2957 121),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1223,Z5786,Z1223,Z1223⟩,(R u76 Z2275 76),Z3375,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,(R u62 Z2356 62),Z3500⟩,⟨⟨(R u71 Z324 71),Z5258,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,Z2634,Z3829⟩,⟨⟨Z625,(R (R (R Z5541 u63 63) u93 93) u127 127),Z625,Z625⟩,⟨Z1852,(R Z7490 u82 82),Z1852,Z1852⟩,(R u126 (R u117 Z2803 117) 126),Z4436⟩,⟨⟨Z974,Z5695,Z974,Z974⟩,⟨Z2161,Z7828,Z2161,Z2161⟩,Z3071,Z4931⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1433 90),Z6059,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2402,Z3596⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5302 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1752,Z6856,Z1752,Z1752⟩,Z2668,Z3875⟩,⟨⟨(R u7 Z720 7),Z5599,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1955,(R Z7568 u28 28),Z1955,Z1955⟩,Z2878,Z4554⟩,⟨⟨Z1079,(R Z5726 u109 109),Z1079,Z1079⟩,Z2217,(R (R u62 Z3194 62) u64 64),Z4979⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5173 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1556,Z6744,Z1556,Z1556⟩,(R u80 Z2493 80),Z3672⟩,⟨⟨(R u90 Z472 90),Z5457,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1787 u3 3),(R Z6950 u82 82),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2685,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5633,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u7 Z1992 7),(R Z7688 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2929 u104 104),Z4654⟩,⟨⟨(R u7 Z1141 7),Z5759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2250,Z3333,Z5002⟩⟩,⟨⟨⟨Z267,(R (R Z5221 u63 63) u127 127),Z267,Z267⟩,⟨Z1650,(R Z6795 u82 82),Z1650,Z1650⟩,Z2581,Z3739⟩,⟨⟨Z545,(R (R Z5498 u63 63) u127 127),Z545,Z545⟩,⟨Z1821,(R Z7238 u28 28),Z1821,Z1821⟩,(R u117 Z2758 117),Z4206⟩,⟨⟨(R u65 Z856 65),Z5663,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z2048 40),(R Z7751 u28 28),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),Z5796,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2280,Z3386,(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5120 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1365 u28 28),(R (R Z5851 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 Z2364 62),Z3531⟩,⟨⟨(R u71 Z331 71),Z5266,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1726,(R Z6841 u28 28),Z1726,Z1726⟩,Z2644,Z3854⟩,⟨⟨Z652,(R (R (R Z5571 u63 63) u93 93) u127 127),Z652,Z652⟩,⟨(R Z1869 u104 104),(R Z7505 u82 82),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 Z2812 126),Z4474⟩,⟨⟨Z982,(R (R Z5701 u63 63) u127 127),Z982,Z982⟩,Z2180,(R (R Z3097 u28 28) u64 64),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5142 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1469,(R Z6535 u28 28),Z1469,Z1469⟩,(R Z2427 u63 63),Z3616⟩,⟨⟨(R u1 Z392 1),(R Z5419 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1756,Z6861,Z1756,Z1756⟩,Z2673,Z3879⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5606,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1971 u104 104),(R Z7588 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2900 u64 64),Z4582⟩,⟨⟨Z1098,Z5736,Z1098,Z1098⟩,Z2233,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5178 u84 84),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6757,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u121 Z2535 121),Z3696⟩,⟨⟨(R u76 Z479 76),(R Z5465 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1793,Z6983,Z1793,Z1793⟩,Z2695,(R Z4144 u84 84)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5638,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u71 Z2016 71),Z7714,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z5768,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2259,Z3351,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5233 u93 93),Z290,Z290⟩,⟨(R u1 Z1663 1),(R Z6803 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2586,Z3760⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5509 u93 93),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1828,(R Z7254 u28 28),Z1828,Z1828⟩,(R (R u117 Z2767 117) u125 125),Z4324⟩,⟨⟨(R Z888 u26 26),Z5670,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2083,(R Z7765 u28 28),Z2083,Z2083⟩,(R u57 Z3020 57),(R Z4908 u84 84)⟩,⟨⟨Z1235,(R (R Z5801 u63 63) u127 127),Z1235,Z1235⟩,Z2285,Z3422,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1393,Z5860,Z1393,Z1393⟩,(R u126 Z2386 126),Z3550⟩,⟨⟨(R u7 Z337 7),(R (R Z5284 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1740,(R Z6846 u28 28),Z1740,Z1740⟩,Z2660,Z3861⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u117 Z1900 117),(R (R Z7522 u28 28) u82 82),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z2818 126),Z4494⟩,⟨⟨(R Z992 u28 28),Z5708,(R Z992 u28 28),(R Z992 u28 28)⟩,(R Z2187 u122 122),(R Z3120 u122 122),Z4960⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5148 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 Z1509 62),Z6722,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2451 u109 109) u127 127),Z3635⟩,⟨⟨(R u65 Z424 65),(R (R Z5442 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1760,Z6867,Z1760,Z1760⟩,Z2677,Z3927⟩,⟨⟨(R u71 Z742 71),Z5612,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1975,(R Z7593 u28 28),Z1975,Z1975⟩,Z2911,Z4594⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5742 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2239,(R u126 Z3304 126),Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5185 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6766,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u121 (R u117 Z2544 117) 121),Z3712⟩,⟨⟨(R u90 Z483 90),Z5474,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1805,(R Z7130 u28 28),Z1805,Z1805⟩,Z2703,(R Z4162 u84 84)⟩,⟨⟨(R u80 Z808 80),(R (R Z5651 u63 63) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u71 Z2022 71),(R Z7737 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z1197,Z5774,Z1197,Z1197⟩,Z2271,Z3357,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z295,Z5238,Z295,Z295⟩,⟨(R u65 Z1692 65),(R Z6808 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2608 u82 82) u122 122),Z3776⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1833,Z7274,Z1833,Z1833⟩,Z2772,Z4342⟩,⟨⟨(R Z940 u3 3),(R (R Z5679 u63 63) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2112 121),Z7779,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3033 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5814,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2289,Z3428,(R Z5071 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18400 ok18400)
